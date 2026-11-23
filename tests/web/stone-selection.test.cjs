"use strict";
const {test} = require("node:test");
const assert = require("node:assert/strict");
const {harness, scene, track, paintCalls} = require("./reliability-harness.cjs");

function editor(marks, {events = false} = {}) {
  const state = {layout: {placements: [{
    mid: [64, 0], ports: [{x: 0, y: 0}, {x: 128, y: 0}], stone_marks: marks,
  }]}};
  return harness({state, events, overrides: {
    worldToScreen: (x, y) => [x, y], placementAt: () => 0,
    placementsAt: () => [{placement: 0, d: 0, z: 0}], redraw() {},
  }});
}

for (const at of [null, 0, 1]) {
  test(`Remove sends the selected ${at === null ? "midpoint" : "face " + at} marker and removal intent`, async () => {
    const e = editor([null, 0, 1].map(position => ({id: "stone_lights", at: position})));
    await e.run(`const marker = stoneMarkPositions().find(m => m.at_port === ${at}); removeAt(marker.x, marker.y)`);
    assert.equal(e.calls.length, 1);
    assert.equal(e.calls[0].path, "/api/stone");
    assert.equal(e.calls[0].body.placement, 0);
    assert.equal(e.calls[0].body.id, "stone_lights");
    assert.equal(e.calls[0].body.at_port, at);
    assert.equal(e.calls[0].body.remove, true);
    assert.deepEqual(e.notices, []);
  });
}

test("Remove and a right click take the stone mark nearest the pointer, not the first in reach", async () => {
  // Zoomed out, the marks of two stones on one piece stand closer together than a
  // mark's reach: the one under the pointer is the stone meant.
  const e = editor([{id: "stone_stop", at: null}, {id: "stone_horn", at: null}], {events: true});
  e.run("view.scale = 0.3");
  const [stop, horn] = e.run("stoneMarkPositions()");
  assert.ok(Math.hypot(stop.x - horn.x, stop.y - horn.y) < Math.max(16, stop.r + 4));
  await e.run(`selectTool({remove: true}); activateAt(${horn.x}, ${horn.y})`);
  const rightClick = mark => e.el("canvas").fire("contextmenu",
    {pointerType: "mouse", clientX: mark.x, clientY: mark.y, preventDefault() {}});
  await rightClick(stop);
  await rightClick(horn);
  assert.deepEqual(e.calls.map(c => [c.path, c.body.id, c.body.remove]), [
    ["/api/stone", "stone_horn", true], ["/api/stone", "stone_stop", true], ["/api/stone", "stone_horn", true]]);
});

for (const flag of ["apiBusy", "jobLoop"]) {
  test(`Remove ignores clicks while ${flag}`, async () => {
    const e = editor([{id: "stone_lights", at: 0}]);
    e.run(`${flag} = true`);
    await e.run("const marker = stoneMarkPositions()[0]; removeAt(marker.x, marker.y)");
    assert.equal(e.calls.length, 0);
  });
}

test("the stone tool clips a stone at the connector face clicked, otherwise mid-piece", async () => {
  const e = editor([]);
  e.run(`Object.assign(S.layout.placements[0], {stone_ok: true, ports: [{port: 0, x: 0, y: 0}, {port: 1, x: 128, y: 0}]});
    armedStone = "stone_stop"`);
  for (const [x, y] of [[3, 2], [125, -4], [64, 10]]) await e.run(`activateAt(${x}, ${y})`);
  assert.deepEqual(e.calls.map(c => [c.path, c.body.placement, c.body.id, c.body.at_port]), [
    ["/api/stone", 0, "stone_stop", 0], ["/api/stone", 0, "stone_stop", 1], ["/api/stone", 0, "stone_stop", null]]);
});

test("Remove away from markers still removes the selected piece", async () => {
  // A stone clipped at the piece's first face sits 52 px from a click mid-piece, beyond
  // a mark's reach: the click means the piece.
  const e = editor([{id: "stone_lights", at: 0}]);
  await e.run("removeAt(64, 0)");
  assert.equal(e.calls[0].path, "/api/remove");
  assert.equal(e.calls[0].body.placement, 0);
});

test("an armed stone or the Remove tool explains itself on a closed layout too", () => {
  const closed = scene([track([[0, 0, 0], [100, 0, 0]])]);
  closed.layout.exactly_closed = true;
  closed.stones.catalog = {stone_direction: {name: "Direction stone"}};
  const h = harness({state: closed});
  h.run('selectTool({stone: "stone_direction"}); refreshStatus()');
  assert.match(h.notices.at(-1).text, /Direction stone armed/);
  h.run("selectTool({remove: true}); refreshStatus()");
  assert.match(h.notices.at(-1).text, /Remove tool/);
  // A closed layout has no end to attach an armed piece to.
  h.run('selectTool({piece: {piece: "straight", pieceName: "Straight", label: "ahead"}}); refreshStatus()');
  assert.match(h.notices.at(-1).text, /Connectors closed/);
});

test("an armed piece says which ends it joins, and a joint warning waits behind the tools", () => {
  const ramp = track([[0, 0, 0], [320, 0, 57.6]], "Bridge ramp");
  ramp.ports = [{port: 0, open: true, sealed: false, x: 0, y: 0, deg: 180, name: "low"},
    {port: 1, open: true, sealed: false, x: 320, y: 0, deg: 0, name: "high", kind: "ramp_top"}];
  const h = harness({state: scene([ramp])});
  h.run('selectTool({piece: {piece: "span", pieceName: "Bridge arch", label: "climb", takes: ["ramp_top"]}})');
  h.run("refreshStatus()");
  assert.match(h.notices.at(-1).text, /Click a red arrow to attach/);
  h.context.S.layout.placements[0].ports[1].open = false;  // the ramp's top is taken
  h.run("refreshStatus()");
  assert.match(h.notices.at(-1).text, /No open end takes it: it joins only a ramp's top\./);
  h.context.S.layout.joint_issues = [{a: [0, 1], b: [1, 0], gap_mm: 0, height_mm: 0,
    heading_error_deg: 0, problems: ["mismatched bridge joint"]}];
  h.run("refreshStatus()");
  assert.match(h.notices.at(-1).text, /Bridge arch — climb armed/);
  h.run("selectTool(); refreshStatus()");
  assert.match(h.notices.at(-1).text, /Joint #1 ↔ #2: mismatched bridge joint\.$/);
});

// A level crossing (#1) with a straight (#2) after it, and the palette offering both.
// The crossing's road plate overhangs its rail ends, so a second crossing cannot sit
// against it; ordinary track can.
function crossingScene() {
  const crossing = track([[0, 0, 0], [128, 0, 0]], "Level crossing plate");
  crossing.plate = true;
  crossing.ports = [{port: 0, open: true, sealed: false, x: 0, y: 0, deg: 180, name: "a"},
    {port: 1, open: false, sealed: false, x: 128, y: 0, deg: 0, name: "b"}];
  const straight = track([[128, 0, 0], [256, 0, 0]], "Straight rail");
  straight.ports = [{port: 0, open: false, sealed: false, x: 128, y: 0, deg: 180, name: "a"},
    {port: 1, open: true, sealed: false, x: 256, y: 0, deg: 0, name: "b"}];
  const state = scene([crossing, straight]);
  state.palette = [
    {id: "level_crossing", name: "Level crossing plate", plate: true,
      variants: [{entry: 0, exit: 1, label: "ahead"}]},
    {id: "straight", name: "Straight rail", variants: [{entry: 0, exit: 1, label: "ahead"}]}];
  state.inventory.unlimited = true;
  return state;
}

// The colour of each dot painted, by its place on screen: the foot of an open end's
// arrow, or a joint. With `every`, each place lists the colours of all its dots in the
// order painted, as where two ends meet at one dot.
function dotColours(h, {every = false} = {}) {
  const dots = {};
  for (const [, fill, , x, y] of paintCalls(h).filter(([name]) => name === "arc"))
    dots[`${x},${y}`] = every ? [...(dots[`${x},${y}`] ?? []), fill] : fill;
  return dots;
}

test("a road plate armed from the palette greys another plate's open end, not ordinary track's", () => {
  const h = harness({state: crossingScene(), events: true,
    overrides: {devicePixelRatio: 1, worldToScreen: (x, y) => [x, y]}});
  h.run("renderPalette()");
  const [crossing, straight] = h.run("paletteRows").map(row => row.buttons[0].button);
  crossing.click();
  assert.equal(h.run("armed.plate"), true);
  // Grey at the crossing's end, which a second plate cannot meet; red at the straight's.
  let dots = dotColours(h);
  assert.deepEqual([dots["0,0"], dots["256,0"]], ["#a7adb3", "#d0342c"]);
  // With ordinary track armed instead, both ends are red: track meets a plate.
  straight.click();
  assert.equal(h.run("armed.piece"), "straight");
  dots = dotColours(h);
  assert.deepEqual([dots["0,0"], dots["256,0"]], ["#d0342c", "#d0342c"]);
});

test("an armed road plate says two plates cannot meet when every open end of its kind is a plate's", () => {
  const h = harness({state: crossingScene()});
  const arm = piece => {
    h.run(`selectTool({piece: ${JSON.stringify(piece)}}); refreshStatus()`);
    return h.notices.at(-1).text;
  };
  const crossing = {piece: "level_crossing", pieceName: "Level crossing plate", label: "ahead",
    plate: true};
  const placements = h.context.S.layout.placements;
  assert.match(arm(crossing), /Click a red arrow to attach/);  // at the straight's end
  placements[1].ports[1].open = false;  // the straight's end is taken
  assert.match(arm(crossing),
    /^Level crossing plate — ahead armed\. No open end takes it: two road plates cannot meet\.$/);
  // A straight joins the crossing's end; a bridge arch joins only a ramp's top.
  assert.match(arm({piece: "straight", pieceName: "Straight rail", label: "ahead"}),
    /Click a red arrow to attach/);
  assert.match(arm({piece: "span", pieceName: "Bridge arch", label: "climb", takes: ["ramp_top"]}),
    /No open end takes it: it joins only a ramp's top\./);
  // With a bridge ramp's top open as well, the only end of the plate's kind is still
  // the crossing's.
  const ramp = track([[512, 0, 0], [832, 0, 57.6]], "Bridge ramp");
  ramp.ports = [{port: 0, open: false, sealed: false, x: 512, y: 0, deg: 180, name: "low"},
    {port: 1, open: true, sealed: false, x: 832, y: 0, deg: 0, name: "high", kind: "ramp_top"}];
  placements.push(ramp);
  assert.match(arm(crossing), /No open end takes it: two road plates cannot meet\./);
  // With only the ramp's top open, no end is of a kind the plate joins at all.
  placements[0].ports[0].open = false;
  assert.match(arm(crossing), /No open end takes it: it joins only ordinary track\./);
});

// A level crossing plate's end meets a bridge ramp's foot unjoined, as where a loop comes
// round to its start. The plate's far end and the ramp's top are open, meeting nothing.
function meetingScene() {
  const crossing = track([[0, 0, 0], [128, 0, 0]], "Level crossing plate");
  crossing.plate = true;
  crossing.ports = [{port: 0, open: true, sealed: false, x: 0, y: 0, deg: 180, name: "a"},
    {port: 1, open: true, sealed: false, x: 128, y: 0, deg: 0, name: "b"}];
  const ramp = track([[128, 0, 0], [448, 0, 57.6]], "Bridge ramp");
  ramp.ports = [{port: 0, open: true, sealed: false, x: 128, y: 0, deg: 180, name: "low"},
    {port: 1, open: true, sealed: false, x: 448, y: 0, deg: 0, name: "high", kind: "ramp_top"}];
  const state = scene([crossing, ramp]);
  state.open_ends = [[0, 0], [0, 1], [1, 0], [1, 1]];
  state.matable = [[[0, 1], [1, 0]]];
  return state;
}

test("ends that meet keep red arrows though the armed piece cannot take their kind", () => {
  // A click there joins the two ends, armed piece or not. The plate's far end, ordinary
  // track meeting nothing, greys under an armed bridge arch though the plate's other end
  // meets the ramp; the ramp's top takes the arch.
  const h = harness({state: meetingScene(), events: true,
    overrides: {devicePixelRatio: 1, worldToScreen: (x, y) => [x, y]}});
  h.run('selectTool({piece: {piece: "span", pieceName: "Bridge arch", label: "climb", takes: ["ramp_top"]}})');
  const dots = dotColours(h, {every: true});
  // The meeting ends share the dot at (128, 0), and each is painted red there.
  assert.deepEqual([dots["0,0"], dots["128,0"], dots["448,0"]],
    [["#a7adb3"], ["#d0342c", "#d0342c"], ["#d0342c"]]);
});

test("an armed piece's status counts ends that meet as joins, not as places to attach", () => {
  // A click on an end that meets its mate joins the two, so the status names only the
  // other open ends as places to attach, and says what a click on a meeting end does.
  const h = harness({state: meetingScene()});
  const arm = piece => {
    h.run(`selectTool({piece: ${JSON.stringify(piece)}}); refreshStatus()`);
    return h.notices.at(-1).text;
  };
  const straight = {piece: "straight", pieceName: "Straight rail", label: "ahead"};
  const arch = {piece: "span", pieceName: "Bridge arch", label: "climb", takes: ["ramp_top"]};
  const crossing = {piece: "level_crossing", pieceName: "Level crossing plate", label: "ahead",
    plate: true};
  const [plate, ramp] = h.context.S.layout.placements.map(pl => pl.ports);
  const joins = " Ends that meet join on a click.";
  // The arch joins the ramp's top, a straight the plate's far end, which a second plate
  // cannot meet. The ramp's foot, ordinary track, meets its mate.
  assert.equal(arm(arch), "Bridge arch — climb armed. Click a red arrow to attach." + joins);
  assert.equal(arm(straight), "Straight rail — ahead armed. Click a red arrow to attach." + joins);
  assert.equal(arm(crossing),
    "Level crossing plate — ahead armed. No open end takes it: two road plates cannot meet." + joins);
  // With the plate's far end taken, only the meeting ends are ordinary track.
  plate[0].open = false;
  assert.equal(arm(straight),
    "Straight rail — ahead armed. No open end takes it: it joins only ordinary track." + joins);
  // With the ramp's top taken too, the meeting ends are all that is open.
  ramp[1].open = false;
  for (const piece of [straight, arch]) {
    assert.equal(arm(piece),
      `${piece.pieceName} — ${piece.label} armed. Every open end meets another: click one to join them.`);
  }
  // On a loop closed with a forced joint no end is open, so none meets another.
  plate[1].open = ramp[0].open = false;
  h.context.S.matable = [];
  assert.equal(arm(straight), "Straight rail — ahead armed. No open end takes it: it joins only ordinary track.");
});

// Stones at two heights. A straight at height z through the origin, along x or y.
function level(z, vertical = false) {
  const line = vertical ? [[0, -64, z], [0, 64, z]] : [[-64, 0, z], [64, 0, z]];
  return {...track(line, `Straight at ${z}`), stone_ok: true, mid: [0, 0],
    ports: line.map(([x, y], port) => ({x, y, port}))};
}
// A ground straight and one 153.6 mm above it crossing at their midpoints, in either
// order, with a Stop stone on the ground one and a Direction stone on the raised one.
function stacked(reverse = false, stones = false) {
  const bottom = level(0), top = level(153.6, true);
  if (stones) {
    bottom.stone_marks = [{id: "stone_stop", at: null}];
    top.stone_marks = [{id: "stone_direction", at: null}];
  }
  const placements = reverse ? [top, bottom] : [bottom, top];
  const state = scene(placements); state.instance = "test-engine";
  state.stones.catalog = {stone_stop: {name: "Stop stone", color: "#c4281c"},
    stone_direction: {name: "Direction stone", color: "#237841"}};
  const h = harness({state, overrides: {devicePixelRatio: 1, worldToScreen: (x, y) => [x, y], redraw() {}}});
  h.run("canvas = {clientWidth: 500, clientHeight: 500}");
  h.upper = placements.indexOf(top);
  h.lower = placements.indexOf(bottom);
  return h;
}
const chooser = h => h.el("overlap-picker").children;
// The fill colours of the stone marks in the order painted.
const stoneFills = h => paintCalls(h).map(([name, fill]) => name === "fill" && fill)
  .filter(fill => fill === "#c4281c" || fill === "#237841");

for (const reverse of [false, true]) {
  test(`stones paint in the height order of their track, placed ${reverse ? "raised" : "ground"} first`, () => {
    // The raised stone covers the ground one whichever straight was laid first.
    assert.deepEqual(stoneFills(stacked(reverse, true)), ["#c4281c", "#237841"]);
  });

  test(`an armed stone over track at two heights asks where, raised first (placed ${reverse ? "raised" : "ground"} first)`, async () => {
    const h = stacked(reverse);
    h.run('selectTool({stone: "stone_stop"})');
    await h.run("activateAt(0, 0)");
    assert.equal(h.calls.length, 0);
    assert.equal(h.run("selectedPiece"), h.upper);
    assert.match(chooser(h)[1].children[0].textContent, /153\.6 mm · Stop stone · midpoint$/);
    await chooser(h)[2].click();
    assert.deepEqual(h.calls.map(c => [c.path, c.body.placement, c.body.id, c.body.at_port, c.body.remove]),
      [["/api/stone", h.upper, "stone_stop", null, false]]);
  });

  test(`a stone removed over stones at two heights asks which, the one painted on top first (placed ${reverse ? "raised" : "ground"} first)`, async () => {
    const h = stacked(reverse, true);
    assert.equal(h.run("stoneMarkPositions().at(-1).id"), "stone_direction");
    await h.run("removeAt(0, 0)");
    assert.equal(h.calls.length, 0);
    assert.equal(h.run("selectedPiece"), h.upper);
    await chooser(h)[2].click();
    assert.deepEqual(h.calls.map(c => [c.body.placement, c.body.id, c.body.at_port, c.body.remove]),
      [[h.upper, "stone_direction", null, true]]);
  });
}

test("the stone chooser can take the lower track though the selection moves", async () => {
  const h = stacked(false, true);
  await h.run("removeAt(0, 0)");
  const [, select, confirm] = chooser(h);
  select.value = "1"; select.fire("change");
  h.run("selectedPiece = 1");
  await confirm.click();
  assert.deepEqual([h.calls[0].body.placement, h.calls[0].body.id], [0, "stone_stop"]);
});

for (const change of ["revision", "engine", "tool", "cancel", "replace", "selection", "job", "invalid"]) {
  test(`a stone chooser does nothing after ${change}`, async () => {
    const h = stacked(false, true);
    await h.run("removeAt(0, 0)");
    const [, select, confirm, cancel] = chooser(h);
    if (change === "revision") h.run("S.revision++");
    if (change === "engine") h.run('S.instance = "new-engine"');
    if (change === "tool") h.run("selectTool()");
    if (change === "cancel") cancel.click();
    if (change === "replace") await h.run("removeAt(0, 0)");
    if (change === "selection") h.run("focusPieces([0])");
    if (change === "job") h.run("jobLoop = true");
    if (change === "invalid") { select.value = "999"; select.fire("change"); }
    await confirm.click();
    assert.equal(h.calls.length, 0);
  });
}

for (const change of ["revision", "engine"]) {
  test(`a stale stone chooser keeps its target after ${change}`, async () => {
    const h = stacked(false, true);
    await h.run("removeAt(0, 0)");
    const [, select] = chooser(h);
    h.run(change === "revision" ? "S.revision++" : 'S.instance = "new-engine"');
    select.value = "1"; select.fire("change");
    assert.equal(h.run("selectedPiece"), h.upper);
  });
}

test("stacked face stones keep their own faces and identities in the chooser", async () => {
  // Zoomed far out, face stones at two heights fall on one spot.
  const low = level(0), high = level(153.6);
  low.stone_marks = [{id: "stone_stop", at: 0}];
  high.stone_marks = [{id: "stone_direction", at: 1}];
  for (const pl of [low, high]) { pl.ports[0].x = -1; pl.ports[1].x = 1; }
  const h = harness({state: scene([low, high]), overrides: {worldToScreen: (x, y) => [x, y], redraw() {}}});
  h.run("view.scale = 0.1");
  await h.run("removeAt(0, 0)");
  const [, select, confirm] = chooser(h);
  assert.equal(select.children.length, 2);
  select.value = "1"; select.fire("change");
  await confirm.click();
  assert.deepEqual(h.calls.map(c => [c.body.placement, c.body.id, c.body.at_port]), [[0, "stone_stop", 0]]);
});

for (const [beyond, what] of [[0, "on"], [1, "a pixel beyond"], [5, "on the dot, 5 px beyond"]]) {
  test(`an armed stone clicked ${what} the shared face of straights stacked at two heights asks where`, async () => {
    // A connector face lies on the very edge of its piece's paint: a click on it is a
    // click on the piece, whichever side of that edge it falls.
    for (const reverse of [false, true]) {
      const pieces = reverse ? [level(153.6), level(0)] : [level(0), level(153.6)];
      const state = scene(pieces); state.instance = "test-engine";
      state.stones.catalog = {stone_stop: {name: "Stop stone", color: "#c4281c"}};
      const h = harness({state, overrides: {devicePixelRatio: 1, worldToScreen: (x, y) => [x, y], redraw() {}}});
      h.run('canvas = {clientWidth: 500, clientHeight: 500}; selectTool({stone: "stone_stop"})');
      await h.run(`activateAt(${64 + beyond}, 0)`);
      assert.equal(h.calls.length, 0, "nothing is placed before the choice");
      const options = Array.from(chooser(h)[1].children, option => option.textContent);
      assert.equal(options.length, 2);
      assert.match(options[0], /153\.6 mm · Stop stone · port 1$/);
      assert.match(options[1], / 0\.0 mm · Stop stone · port 1$/);
    }
  });
}

test("an armed stone clicked on a ground face under raised track asks where", async () => {
  // The raised straight is painted over the ground straight's east face, its own
  // midpoint there: the face clicked is as much a place as the track painted above it.
  const ground = level(0), raised = level(153.6, true);
  raised.lines = [[[64, -64, 153.6], [64, 64, 153.6]]]; raised.mid = [64, 0];
  raised.ports = raised.lines[0].map(([x, y], port) => ({x, y, port}));
  const state = scene([ground, raised]); state.instance = "test-engine";
  state.stones.catalog = {stone_stop: {name: "Stop stone", color: "#c4281c"}};
  const h = harness({state, overrides: {devicePixelRatio: 1, worldToScreen: (x, y) => [x, y], redraw() {}}});
  h.run('canvas = {clientWidth: 500, clientHeight: 500}; selectTool({stone: "stone_stop"})');
  await h.run("activateAt(64, 0)");
  assert.equal(h.calls.length, 0);
  assert.deepEqual(Array.from(chooser(h)[1].children, option => option.textContent.replace(/^#\d+ /, "")),
    ["Straight at 153.6 · 153.6 mm · Stop stone · midpoint", "Straight at 0 · 0.0 mm · Stop stone · port 1"]);
  // Twelve pixels along the raised straight, off the ground face and its dot: only the
  // raised track is under the pointer, and its midpoint takes the stone unasked.
  h.run("closeOverlapPicker()");
  await h.run("activateAt(64, 12)");
  assert.deepEqual(h.calls.map(c => [c.path, c.body.placement, c.body.at_port]), [["/api/stone", 1, null]]);
});

for (const beyond of [8, 12, 18]) {
  test(`an armed stone clicked ${beyond} px past the shared face of stacked straights asks where, whatever lies beyond`, async () => {
    // Past the face neither straight is painted. On bare floor the two faces are as near as
    // each other; with buffers there, the raised one is painted over the ground one. Either
    // way the order the rows were laid in decides nothing.
    const buffer = z => ({...track([[64, 0, z], [96, 0, z]], `Buffer at ${z}`), ports: [{x: 64, y: 0, port: 0}]});
    for (const beyondIt of [[], [buffer(0), buffer(153.6)], [buffer(153.6), buffer(0)]]) for (const reverse of [false, true]) {
      const rows = reverse ? [level(153.6), level(0)] : [level(0), level(153.6)];
      const state = scene([...rows, ...beyondIt]); state.instance = "test-engine";
      state.stones.catalog = {stone_stop: {name: "Stop stone", color: "#c4281c"}};
      const h = harness({state, overrides: {devicePixelRatio: 1, worldToScreen: (x, y) => [x, y], redraw() {}}});
      h.run('canvas = {clientWidth: 500, clientHeight: 500}; selectTool({stone: "stone_stop"})');
      await h.run(`activateAt(${64 + beyond}, 0)`);
      assert.equal(h.calls.length, 0, "nothing is placed before the choice");
      const options = Array.from(chooser(h)[1].children, option => option.textContent);
      assert.equal(options.length, 2);
      assert.match(options[0], /153\.6 mm · Stop stone · port 1$/);
      assert.match(options[1], / 0\.0 mm · Stop stone · port 1$/);
    }
  });
}

test("what is painted under the pointer sets a stone's height, though that piece takes no stone", async () => {
  // A raised straight ends at x = 64 and a raised piece that takes no stone runs on from there.
  const follower = {...track([[64, 0, 153.6], [192, 0, 153.6]], "Curve at 153.6"), ports: []};
  const editor = pieces => {
    const state = scene(pieces); state.instance = "test-engine";
    state.stones.catalog = {stone_stop: {name: "Stop stone", color: "#c4281c"}};
    const h = harness({state, overrides: {devicePixelRatio: 1, worldToScreen: (x, y) => [x, y], redraw() {}}});
    h.run('canvas = {clientWidth: 500, clientHeight: 500}; selectTool({stone: "stone_stop"})');
    return h;
  };
  // Under it a ground straight whose east face is at x = 88. Ten pixels past the raised
  // face both heights are painted under the pointer, the ground straight hidden: a choice,
  // the raised face first, though it is the nearer too.
  const under = {...level(0), lines: [[[-40, 0, 0], [88, 0, 0]]], mid: [24, 0],
    ports: [{x: -40, y: 0, port: 0}, {x: 88, y: 0, port: 1}]};
  for (const pieces of [[level(153.6), follower, under], [under, follower, level(153.6)]]) {
    const h = editor(pieces);
    await h.run("activateAt(74, 0)");
    assert.equal(h.calls.length, 0, "nothing is placed before the choice");
    assert.deepEqual(Array.from(chooser(h)[1].children, option => option.textContent.replace(/^#\d+ /, "")),
      ["Straight at 153.6 · 153.6 mm · Stop stone · port 1", "Straight at 0 · 0.0 mm · Stop stone · port 1"]);
  }
  // A ground straight beside the pointer instead, its face 10 px from a click 12 px past
  // the raised one: only the raised piece is painted there, and the raised face takes
  // the stone though the ground face is the nearer.
  const beside = {...level(0), lines: [[[78, -10, 0], [78, -138, 0]]], mid: [78, -74],
    ports: [{x: 78, y: -10, port: 0}, {x: 78, y: -138, port: 1}]};
  for (const pieces of [[beside, level(153.6), follower], [follower, level(153.6), beside]]) {
    const h = editor(pieces);
    await h.run("activateAt(76, 0)");
    assert.equal(h.el("overlap-picker").hidden, true);
    assert.deepEqual(h.calls.map(c => [c.body.placement, c.body.at_port]), [[1, 1]]);
  }
});

// An editor with the Stop stone armed over the pieces given.
// *links* are the connectors the layout joins, as a state's exact layout lists them:
// [placement, port, placement, port], the lower end first.
const armedOver = (pieces, links = []) => {
  const state = scene(pieces); state.instance = "test-engine";
  state.snapshot.layout.links = links;
  state.stones.catalog = {stone_stop: {name: "Stop stone", color: "#c4281c"}};
  const h = harness({state, overrides: {devicePixelRatio: 1, worldToScreen: (x, y) => [x, y], redraw() {}}});
  h.run('canvas = {clientWidth: 500, clientHeight: 500}; selectTool({stone: "stone_stop"})');
  return h;
};
const placedAt = h => h.calls.map(c => [c.body.placement, c.body.at_port]);
const offered = h => Array.from(chooser(h)[1].children, option => option.textContent.replace(/^#\d+ /, ""));
const bothFaces = ["Straight at 153.6 · 153.6 mm · Stop stone · port 1", "Straight at 0 · 0.0 mm · Stop stone · port 1"];

test("a piece painted under the pointer stands for a face only where it ends on it, at its height", async () => {
  const buffer = (z, from = 64) => ({...track([[from, 0, z], [from + 32, 0, z]], `Buffer at ${z}`), ports: []});
  // Rows stacked at two heights end at x = 64 and only one of them runs on into a buffer:
  // twelve pixels past the faces the click is on that buffer, and its row's face takes
  // the stone, whichever row was laid first.
  for (const z of [153.6, 0]) for (const rows of [[level(0), level(153.6)], [level(153.6), level(0)]]) {
    const h = armedOver([...rows, buffer(z)]);
    await h.run("activateAt(76, 0)");
    assert.equal(h.el("overlap-picker").hidden, true);
    assert.deepEqual(placedAt(h), [[rows.findIndex(row => row.name === `Straight at ${z}`), 1]]);
  }
  // The same with the buffer's track laid the other way, its end on the face.
  const turned = z => ({...track([[96, 0, z], [64, 0, z]], `Buffer at ${z}`), ports: []});
  for (const z of [153.6, 0]) {
    const h = armedOver([level(0), level(153.6), turned(z)]);
    await h.run("activateAt(76, 0)");
    assert.deepEqual(placedAt(h), [[z ? 1 : 0, 1]]);
  }
  // Rows only a brick apart, 19.2 mm, are two heights still: the buffer of one row does not
  // end on the other row's face. A hundredth of a millimetre off, as heights are rounded, it does.
  for (const [z, row] of [[19.2, 1], [0, 0]]) {
    const h = armedOver([level(0), level(19.2), buffer(z)]);
    await h.run("activateAt(76, 0)");
    assert.equal(h.el("overlap-picker").hidden, true);
    assert.deepEqual(placedAt(h), [[row, 1]]);
  }
  const rounded = armedOver([level(0), level(153.6), buffer(153.61)]);
  await rounded.run("activateAt(76, 0)");
  assert.deepEqual(placedAt(rounded), [[1, 1]]);
  // A buffer whose track begins 5 px past the face still ends on it, as where a joint has
  // play; one 7 px past it does not, and the two faces, as near as each other, are a choice.
  const near = armedOver([level(0), level(153.6), buffer(153.6, 69)]);
  await near.run("activateAt(76, 0)");
  assert.deepEqual(placedAt(near), [[1, 1]]);
  const far = armedOver([level(0), level(153.6), buffer(153.6, 71)]);
  await far.run("activateAt(76, 0)");
  assert.equal(far.calls.length, 0);
  assert.deepEqual(offered(far), bothFaces);
});

test("of the places at one height the nearest takes the stone, whichever piece was laid first", async () => {
  // Two straights end 20 px apart; a click in the gap, 5 px from one face and 15 px from the other.
  const from = (x0, x1) => ({...level(0), lines: [[[x0, 0, 0], [x1, 0, 0]]], mid: [(x0 + x1) / 2, 0],
    ports: [{x: x0, y: 0, port: 0}, {x: x1, y: 0, port: 1}]});
  const far = from(-200, -15), near = from(5, 133);
  for (const pieces of [[far, near], [near, far]]) {
    const h = armedOver(pieces);
    await h.run("activateAt(0, 0)");
    assert.deepEqual(placedAt(h), [[pieces.indexOf(near), 0]]);
  }
  // And with a raised straight across the gap, its midpoint under the click: a choice between
  // the raised midpoint and the nearer of the two ground faces.
  const across = {...level(153.6, true), mid: [0, 0]};
  for (const pieces of [[far, near, across], [across, near, far]]) {
    const h = armedOver(pieces);
    await h.run("activateAt(0, 0)");
    assert.equal(h.calls.length, 0);
    assert.deepEqual(offered(h), ["Straight at 153.6 · 153.6 mm · Stop stone · midpoint", "Straight at 0 · 0.0 mm · Stop stone · port 0"]);
    const [, select, confirm] = chooser(h);
    select.value = "1"; select.fire("change");
    await confirm.click();
    assert.deepEqual(placedAt(h), [[pieces.indexOf(near), 0]]);
  }
});

test("a face is in reach within 20 px and a midpoint within 28, and of one straight's places the nearest counts", async () => {
  // A lone straight from -64 to 64: past its east face, and above its midpoint.
  for (const [x, y, placed] of [[83, 0, [[0, 1]]], [85, 0, []], [0, 27, [[0, null]]], [0, 29, []]]) {
    const h = armedOver([level(0)]);
    await h.run(`activateAt(${x}, ${y})`);
    assert.deepEqual(placedAt(h), placed, `${x}, ${y}`);
  }
  // Zoomed far out a straight is 20 px long, both faces and the midpoint within reach of one click.
  const short = {...level(0), lines: [[[-10, 0, 0], [10, 0, 0]]], mid: [0, 0], ports: [{x: -10, y: 0, port: 0}, {x: 10, y: 0, port: 1}]};
  for (const [x, at] of [[8, 1], [-8, 0], [1, null], [-1, null]]) {
    const h = armedOver([short]);
    await h.run(`activateAt(${x}, 1)`);
    assert.deepEqual(placedAt(h), [[0, at]], `${x}`);
  }
});

test("a piece that has nothing to do with the places in reach leaves the stone to the nearest", async () => {
  // An arch across the pointer, and beside it a ground straight whose face is 8 px away and
  // a raised one's 18 px away, neither under the pointer. The arch ends on neither face,
  // whether it is of the raised straight's height or far above both: the nearest place it is.
  const ground = {...level(0), lines: [[[8, 0, 0], [136, 0, 0]]], mid: [72, 0],
    ports: [{x: 8, y: 0, port: 0}, {x: 136, y: 0, port: 1}]};
  const raised = {...level(19.2), lines: [[[-18, 0, 19.2], [-146, 0, 19.2]]], mid: [-82, 0],
    ports: [{x: -18, y: 0, port: 0}, {x: -146, y: 0, port: 1}]};
  for (const z of [19.2, 153.6]) {
    const arch = {...track([[0, -100, z], [0, 100, z]], "Arch"), ports: []};
    for (const pieces of [[ground, raised, arch], [arch, raised, ground]]) {
      const h = armedOver(pieces);
      assert.deepEqual(Array.from(h.run("placementsAt(0, 0).filter(hit => hit.painted).map(hit => hit.placement)")),
        [pieces.indexOf(arch)]);
      await h.run("activateAt(0, 0)");
      assert.equal(h.el("overlap-picker").hidden, true);
      assert.deepEqual(placedAt(h), [[pieces.indexOf(ground), 0]]);
    }
  }
});

test("on bare floor places within a pixel as near at two heights are a choice; farther apart, the nearer", async () => {
  // Ten pixels past a ground straight's open end, with a raised straight's end half a
  // pixel, or a pixel and a half, farther off: nothing is painted under the pointer.
  const row = (z, end) => ({...level(z), lines: [[[end - 128, 0, z], [end, 0, z]]], mid: [end - 64, 0],
    ports: [{x: end - 128, y: 0, port: 0}, {x: end, y: 0, port: 1}]});
  for (const [end, asks] of [[63.5, true], [62.5, false]]) for (const reverse of [false, true]) {
    const h = armedOver(reverse ? [row(153.6, end), row(0, 64)] : [row(0, 64), row(153.6, end)]);
    assert.equal(h.run("placementsAt(74, 0).filter(hit => hit.painted).length"), 0);
    await h.run("activateAt(74, 0)");
    if (asks) {
      assert.equal(h.calls.length, 0, "nothing is placed before the choice");
      assert.deepEqual(offered(h), bothFaces);
    } else {
      assert.equal(h.el("overlap-picker").hidden, true);
      assert.deepEqual(placedAt(h), [[reverse ? 1 : 0, 1]]);
    }
  }
});

test("stones at one height keep the nearest rule, even painted over each other", async () => {
  // Two level straights crossing at one height, a stone on each at the crossing: the
  // direction mark lies 3 px east of the stop mark, over it.
  const a = level(0), b = level(0, true);
  a.stone_marks = [{id: "stone_stop", at: null}];
  b.stone_marks = [{id: "stone_direction", at: null}];
  b.mid = [3, 0];
  const h = harness({state: scene([a, b]), overrides: {worldToScreen: (x, y) => [x, y], redraw() {}}});
  await h.run("removeAt(2, 0)");
  await h.run("removeAt(1, 0)");
  assert.equal(h.el("overlap-picker").hidden, true);
  assert.deepEqual(h.calls.map(c => c.body.id), ["stone_direction", "stone_stop"]);
});

test("off the overlap the stone or track under the pointer is taken directly", async () => {
  // The ground mark sits 20 px east of the raised one. A click inside one mark only
  // means that one, though the other lies within its 18 px reach.
  const h = stacked(false, true);
  h.context.S.layout.placements[0].mid = [20, 0];
  await h.run("removeAt(17, 0)");
  await h.run("removeAt(3, 0)");
  assert.equal(h.el("overlap-picker").hidden, true);
  assert.deepEqual(h.calls.map(c => [c.body.placement, c.body.id]), [[0, "stone_stop"], [1, "stone_direction"]]);
  // Both midpoints lie within reach of a click 24 px up the raised straight, or 24 px
  // along the ground one, off the other's track: the straight under the pointer takes it.
  const place = stacked(false);
  place.run('selectTool({stone: "stone_stop"})');
  await place.run("activateAt(0, 24)");
  await place.run("activateAt(24, 0)");
  assert.equal(place.el("overlap-picker").hidden, true);
  assert.deepEqual(place.calls.map(c => [c.body.placement, c.body.at_port]), [[1, null], [0, null]]);
});

test("at a joint the stone goes to the face of the straight clicked on", async () => {
  // Level straights meet at the origin. A stone at a face acts on trains running into that
  // face: the joint's two faces are two stones, and the click's side of the joint says which.
  const a = {...level(0), name: "A", mid: [-64, 0], lines: [[[-128, 0, 0], [0, 0, 0]]],
    ports: [{x: -128, y: 0, port: 0}, {x: 0, y: 0, port: 1}]};
  const b = {...level(0), name: "B", mid: [64, 0], lines: [[[0, 0, 0], [128, 0, 0]]],
    ports: [{x: 0, y: 0, port: 0}, {x: 128, y: 0, port: 1}]};
  for (const pieces of [[a, b], [b, a]]) for (const [x, y, piece, port] of [[10, 0, b, 0], [-10, 0, a, 1], [3, 15, b, 0], [-3, -15, a, 1]]) {
    const h = armedOver(pieces);
    assert.equal(h.run(`placementAt(${x}, ${y})`), pieces.indexOf(piece));
    await h.run(`activateAt(${x}, ${y})`);
    assert.deepEqual(placedAt(h), [[pieces.indexOf(piece), port]], `${x}, ${y} in ${pieces.map(p => p.name)}`);
  }
  // Beside thin track, on bare floor, neither is under the pointer: the first laid, as before.
  for (const pieces of [[a, b], [b, a]]) {
    const h = armedOver(pieces.map(piece => ({...piece, width: 20})));
    assert.equal(h.run("placementsAt(1, 15).length"), 0);
    await h.run("activateAt(1, 15)");
    assert.deepEqual(placedAt(h), [[0, pieces[0] === a ? 1 : 0]]);
  }
  // Between the ends of straights the layout does not join, the piece under the pointer
  // decides only where they are within a pixel as near: a face a pixel and a half nearer
  // than the clicked straight's own takes the stone.
  const from = start => ({...b, lines: [[[start, 0, 0], [128, 0, 0]]], ports: [{x: start, y: 0, port: 0}, {x: 128, y: 0, port: 1}]});
  for (const [start, piece, port] of [[-0.5, 0, 1], [-1.5, 1, 0]]) {
    const h = armedOver([a, from(start)]);
    assert.equal(h.run("placementAt(-3, 0)"), 0);
    await h.run("activateAt(-3, 0)");
    assert.deepEqual(placedAt(h), [[piece, port]], `the other straight from ${start}`);
  }
});

test("where rows are stacked, the chooser offers the joint face of each straight under the pointer", async () => {
  const row = (z, from, name) => ({...level(z), name, mid: [from + 64, 0], lines: [[[from, 0, z], [from + 128, 0, z]]],
    ports: [{x: from, y: 0, port: 0}, {x: from + 128, y: 0, port: 1}]});
  const pieces = [row(0, -128, "Ground west"), row(0, 0, "Ground east"), row(153.6, -128, "Raised west"), row(153.6, 0, "Raised east")];
  for (const order of [[0, 1, 2, 3], [3, 2, 1, 0], [1, 3, 0, 2]]) for (const [x, side, port] of [[10, "east", 0], [-10, "west", 1]]) {
    const h = armedOver(order.map(i => pieces[i]));
    await h.run(`activateAt(${x}, 0)`);
    assert.equal(h.calls.length, 0, "nothing is placed before the choice");
    assert.deepEqual(offered(h), [`Raised ${side} · 153.6 mm · Stop stone · port ${port}`, `Ground ${side} · 0.0 mm · Stop stone · port ${port}`]);
  }
});

test("a forced joint is one joint: the face of the straight clicked on, however far apart its two faces lie", async () => {
  // A's east face is at the origin and B is joined to it by force, begun 8 px before that
  // face, the two overlapping, as the layout's links say. Each face lies inside the other
  // straight: from either one the other's face is the nearer, and it took the stone.
  const a = {...level(0), name: "A", mid: [-64, 0], lines: [[[-128, 0, 0], [0, 0, 0]]],
    ports: [{x: -128, y: 0, port: 0}, {x: 0, y: 0, port: 1}]};
  const b = {...level(0), name: "B", mid: [60, 0], lines: [[[-8, 0, 0], [128, 0, 0]]],
    ports: [{x: -8, y: 0, port: 0}, {x: 128, y: 0, port: 1}]};
  for (const pieces of [[a, b], [b, a]]) {
    const joint = [[pieces.indexOf(a), 1, pieces.indexOf(b), 0]].map(link => pieces[0] === a ? link : [...link.slice(2), ...link.slice(0, 2)]);
    for (const [x, piece, port] of [[-12, a, 1], [-20, a, 1], [5, b, 0], [11, b, 0]]) {
      const h = armedOver(pieces, joint);
      assert.deepEqual(Array.from(h.run(`placementsAt(${x}, 0).map(hit => hit.placement)`)), [pieces.indexOf(piece)]);
      await h.run(`activateAt(${x}, 0)`);
      assert.deepEqual(placedAt(h), [[pieces.indexOf(piece), port]], `${x} in ${pieces.map(p => p.name)}`);
    }
    // The joint is in reach where either of its faces is: 19 px past A's face B's own lies
    // 27 px back, and takes the stone; two pixels on, neither is in reach.
    const far = armedOver(pieces, joint);
    await far.run("activateAt(19, 0)");
    assert.deepEqual(placedAt(far), [[pieces.indexOf(b), 0]]);
    const out = armedOver(pieces, joint);
    await out.run("activateAt(21, 0)");
    assert.deepEqual(placedAt(out), []);
    // Two straights that overlap and are not joined are two ends: the nearer face it is.
    const apart = armedOver(pieces);
    await apart.run("activateAt(-12, 0)");
    assert.deepEqual(placedAt(apart), [[pieces.indexOf(b), 0]]);
    // Forced with a gap instead, B begun 8 px past A's face: each straight's own face is
    // the nearer, and in reach though the other, 22 px off, is not.
    const gap = [pieces[0] === a ? a : {...b, lines: [[[8, 0, 0], [128, 0, 0]]], ports: [{x: 8, y: 0, port: 0}, b.ports[1]]},
      pieces[0] === a ? {...b, lines: [[[8, 0, 0], [128, 0, 0]]], ports: [{x: 8, y: 0, port: 0}, b.ports[1]]} : a];
    for (const [x, piece, port] of [[-14, 0, 1], [22, 1, 0]]) {
      const h = armedOver(gap, joint);
      await h.run(`activateAt(${x}, 0)`);
      assert.deepEqual(placedAt(h), [[pieces[0] === a ? piece : 1 - piece, port]], `a gap, ${x} in ${pieces.map(p => p.name)}`);
    }
  }
});

test("where rows are stacked, a forced joint's entry is the face of the straight clicked on too", async () => {
  const row = (z, from, to, name) => ({...level(z), name, mid: [(from + to) / 2, 0], lines: [[[from, 0, z], [to, 0, z]]],
    ports: [{x: from, y: 0, port: 0}, {x: to, y: 0, port: 1}]});
  // The raised row's joint is forced, its east straight begun 8 px before the west one's face.
  const pieces = [row(0, -128, 0, "Ground west"), row(0, 0, 128, "Ground east"),
    row(153.6, -128, 0, "Raised west"), row(153.6, -8, 128, "Raised east")];
  for (const order of [[0, 1, 2, 3], [3, 2, 1, 0], [1, 3, 0, 2]]) {
    const at = i => order.indexOf(i), link = (p, q) => at(p) < at(q) ? [at(p), 1, at(q), 0] : [at(q), 0, at(p), 1];
    for (const [x, side, port] of [[-12, "west", 1], [5, "east", 0], [19, "east", 0]]) {
      const h = armedOver(order.map(i => pieces[i]), [link(0, 1), link(2, 3)]);
      await h.run(`activateAt(${x}, 0)`);
      assert.equal(h.calls.length, 0, "nothing is placed before the choice");
      assert.deepEqual(offered(h), [`Raised ${side} · 153.6 mm · Stop stone · port ${port}`,
        `Ground ${side} · 0.0 mm · Stop stone · port ${port}`], `${x} in ${order}`);
    }
  }
});

test("the piece joined at a face follows it across the play of a forced joint", async () => {
  // A raised straight ends at x = 64 and a raised curve, which takes no stone, is joined to
  // it by force 8 px on; under them a ground straight whose east face is at x = 88. A click
  // on the curve, 12 px past the raised face, is over both heights. By its end alone, 8 px
  // from the face, the curve stood for nothing there, and the stone went unasked to the
  // ground straight it hides.
  const follower = {...track([[72, 0, 153.6], [200, 0, 153.6]], "Curve at 153.6"), ports: [{x: 72, y: 0, port: 0}]};
  const under = {...level(0), lines: [[[-40, 0, 0], [88, 0, 0]]], mid: [24, 0],
    ports: [{x: -40, y: 0, port: 0}, {x: 88, y: 0, port: 1}]};
  for (const pieces of [[level(153.6), follower, under], [under, follower, level(153.6)]]) {
    const raised = pieces.findIndex(piece => piece.name === "Straight at 153.6");
    const h = armedOver(pieces, [raised < 1 ? [raised, 1, 1, 0] : [1, 0, raised, 1]]);
    await h.run("activateAt(76, 0)");
    assert.equal(h.calls.length, 0, "nothing is placed before the choice");
    assert.deepEqual(offered(h), bothFaces);
    // Not joined, a piece that begins 8 px from the face follows nothing: the ground
    // straight under the pointer takes the stone.
    const loose = armedOver(pieces);
    await loose.run("activateAt(76, 0)");
    assert.deepEqual(placedAt(loose), [[pieces.indexOf(under), 1]]);
  }
});

test("only the other face of its joint is as near as the nearest place, no other piece's, though under the pointer", async () => {
  // Thin straights X and Y meet at the origin, and across them, at their height, lies a
  // straight Z whose midpoint is 8 px farther from the click than their joint. The click
  // is on Z alone, and the nearest place takes the stone, joined or not.
  const thin = (x0, x1, name) => ({...level(0), name, width: 20, mid: [(x0 + x1) / 2, 0], lines: [[[x0, 0, 0], [x1, 0, 0]]],
    ports: [{x: x0, y: 0, port: 0}, {x: x1, y: 0, port: 1}]});
  const z = {...level(0, true), name: "Z", lines: [[[6, -72, 0], [6, 56, 0]]], mid: [6, -8],
    ports: [{x: 6, y: -72, port: 0}, {x: 6, y: 56, port: 1}]};
  // The same with Z's first face for its place in reach, 2.5 px farther than the joint:
  // a face of that number, as the joint's other face is, and no part of the joint.
  const faced = {...level(0, true), name: "Z", lines: [[[8, -2, 0], [8, 126, 0]]], mid: [8, 62],
    ports: [{x: 8, y: -2, port: 0}, {x: 8, y: 126, port: 1}]};
  for (const across of [z, faced]) for (const links of [[], [[0, 1, 1, 0]]]) {
    const h = armedOver([thin(-128, 0, "X"), thin(0, 128, "Y"), across], links);
    assert.deepEqual(Array.from(h.run("placementsAt(3, 14).map(hit => hit.placement)")), [2]);
    assert.equal(h.run("stoneMountsAt(3, 14).length"), 1);
    await h.run("activateAt(3, 14)");
    assert.deepEqual(placedAt(h), [[0, 1]]);
  }
});

test("a piece under the pointer follows the face it is joined at, and no other joint in reach", async () => {
  // Thin ground straights joined at the origin, and a raised straight that begins 12 px
  // north of their joint: a click on it, 4 px from its own face and 16 px from the joint
  // below, is on the raised straight alone, and no question is asked.
  const thin = (x0, x1) => ({...level(0), width: 20, mid: [(x0 + x1) / 2, 0], lines: [[[x0, 0, 0], [x1, 0, 0]]],
    ports: [{x: x0, y: 0, port: 0}, {x: x1, y: 0, port: 1}]});
  const raised = {...level(153.6, true), lines: [[[0, 12, 153.6], [0, 140, 153.6]]], mid: [0, 76],
    ports: [{x: 0, y: 12, port: 0}, {x: 0, y: 140, port: 1}]};
  for (const links of [[], [[0, 1, 1, 0]]]) {
    const h = armedOver([thin(-128, 0), thin(0, 128), raised], links);
    assert.deepEqual(Array.from(h.run("placementsAt(0, 16).map(hit => hit.placement)")), [2]);
    await h.run("activateAt(0, 16)");
    assert.equal(h.el("overlap-picker").hidden, true);
    assert.deepEqual(placedAt(h), [[2, 0]]);
  }
});

test("a joint of raised straights keeps the nearest rule though a ground place is in reach", async () => {
  // Two straights 76.8 mm up meet at the origin; a ground straight runs north 25 px
  // east of the joint, its midpoint 27 px away: in reach, its track not under the pointer.
  const raised = (x0, x1) => ({...track([[x0, 0, 76.8], [x1, 0, 76.8]]), stone_ok: true,
    mid: [(x0 + x1) / 2, 0], ports: [{x: x0, y: 0, port: 0}, {x: x1, y: 0, port: 1}]});
  const ground = {...track([[25, -64, 0], [25, 64, 0]]), stone_ok: true, mid: [25, 10],
    ports: [{x: 25, y: -64, port: 0}, {x: 25, y: 64, port: 1}]};
  const h = harness({state: scene([raised(-128, 0), raised(0, 128), ground]),
    overrides: {worldToScreen: (x, y) => [x, y], redraw() {}}});
  h.run('selectTool({stone: "stone_stop"})');
  await h.run("activateAt(2, 0)");                    // on the second raised straight
  assert.equal(h.el("overlap-picker").hidden, true);
  assert.deepEqual(h.calls.map(c => [c.body.placement, c.body.at_port]), [[1, 0]]);
});

for (const z of [0, 153.6]) {
  test(`a joint at ${z} mm keeps the nearest rule though a place at the other height is in reach`, async () => {
    // Zoomed out, two straights at one height meet at the origin, and a straight at the
    // other height lies flush beside the second one: its first face is 17 px from a tap
    // 6 px onto the second straight, in reach, its track not under the pointer. Both
    // joint faces are 6 px away, and the second straight's takes the stone, the one
    // clicked on, as it does with no other height near.
    const level = (x0, y0, x1, y1, z) => ({...track([[x0, y0, z], [x1, y1, z]]), width: 64,
      stone_ok: true, mid: [(x0 + x1) / 2, (y0 + y1) / 2],
      ports: [{x: x0, y: y0, port: 0}, {x: x1, y: y1, port: 1}]});
    const joint = [level(-128, 0, 0, 0, z), level(0, 0, 128, 0, z)];
    for (const placements of [joint, [...joint, level(0, 16, 128, 16, z ? 0 : 153.6)]]) {
      const h = harness({state: scene(placements), overrides: {worldToScreen: (x, y) => [x, y], redraw() {}}});
      h.run("view.scale = 0.25");
      h.run('selectTool({stone: "stone_stop"})');
      await h.run("activateAt(6, 0)");
      assert.equal(h.el("overlap-picker").hidden, true);
      assert.deepEqual(h.calls.map(c => [c.body.placement, c.body.at_port]), [[1, 0]]);
    }
  });
}

for (const [x, at] of [[-70, 0], [0, null], [70, 1]]) {
  test(`a lone straight still takes the face or midpoint clicked at x=${x}`, async () => {
    const state = scene([level(0)]);
    state.stones.catalog = {stone_stop: {name: "Stop stone"}};
    const h = harness({state, overrides: {worldToScreen: (x, y) => [x, y], redraw() {}}});
    h.run('selectTool({stone: "stone_stop"})');
    await h.context.activateAt(x, 0);
    assert.deepEqual(h.calls.map(c => [c.body.placement, c.body.at_port]), [[0, at]]);
  });
}

test("a stone stands at its straight's height, read from the drawn centreline", () => {
  const pl = level(76.8);
  pl.stone_marks = [{id: "stone_stop", at: 0}, {id: "stone_direction", at: null}];
  const h = harness({state: scene([pl]), overrides: {worldToScreen: (x, y) => [x, y]}});
  const heights = code => Array.from(h.run(code));
  assert.deepEqual(heights("stoneMarkPositions().map(m => m.z)"), [76.8, 76.8]);
  assert.deepEqual(heights("[stoneMountsAt(-64, 0)[0].z, stoneMountsAt(0, 0)[0].z]"), [76.8, 76.8]);
  delete pl.lines;  // nothing drawn to read a height from
  assert.deepEqual(heights("stoneMarkPositions().map(m => m.z)"), [0, 0]);
});
