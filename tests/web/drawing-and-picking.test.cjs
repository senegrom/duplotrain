"use strict";
// Drawing and picking: elevation-ordered segments, reused world-space rails,
// coalesced hover hit-tests, and which piece a click or right click picks.
const {test} = require("node:test");
const assert = require("node:assert/strict");
const {harness, scene, track} = require("./reliability-harness.cjs");
const json = v => JSON.parse(JSON.stringify(v));
const tracks = () => [track([[-100, 0, 100], [100, 0, 100]], "Top"),
  track([[0, -100, 0], [0, 100, 0]], "Bottom"), track([[1000, 0, 0], [1100, 0, 0]], "Distant")];

test("elevated visible track is picked first regardless of placement order", () => {
  const raised = track([[-100, 0, 120], [100, 0, 120]]);
  const ground = track([[0, -100, 0], [0, 100, 0]]);
  for (const placements of [[raised, ground], [ground, raised]]) {
    const h = harness({state: scene(placements), overrides: {worldToScreen: (x, y) => [x, y]}});
    assert.equal(h.context.placementAt(0, 0), placements.indexOf(raised));
    const segments = h.context.drawingSegments(placements);
    assert.equal(segments.at(-1).placement, placements.indexOf(raised));
  }
});

test("ramps are ordered by local segments, not whole-piece average elevation", () => {
  const ramp = track([[-100, 0, 0], [100, 0, 200]]);
  const level = track([[-150, 0, 100], [150, 0, 100]]);
  const h = harness({state: scene([ramp, level]), overrides: {worldToScreen: (x, y) => [x, y]}});
  assert.equal(h.context.placementAt(-75, 0), 1);
  assert.equal(h.context.placementAt(75, 0), 0);
});

test("same-height ties agree with painter order and segment picking works between samples", () => {
  const h = harness({state: scene([track([[-200, 0, 0], [200, 0, 0]]),
    track([[-200, 0, 0], [200, 0, 0]])]), overrides: {worldToScreen: (x, y) => [x, y]}});
  assert.equal(h.context.placementAt(0, 0), 1);
  assert.equal(h.context.placementsAt(0, 0).length, 2);
  assert.equal(h.context.placementAt(0, 100), null);
});

test("a click near a joint picks the piece painted there, without a chooser", async () => {
  // Pieces are painted with flat ends: the neighbour's hit padding past its own
  // end neither wins the tie nor makes the click ambiguous.
  const pieces = [track([[0, 0, 0], [128, 0, 0]], "A"), track([[128, 0, 0], [256, 0, 0]], "B")];
  for (const piece of pieces) piece.width = 64;
  for (const scale of [0.9, 4]) {
    const h = harness({state: scene(pieces, 5), events: true});
    h.run(`view = {x: 128, y: 0, scale: ${scale}}; canvas.clientWidth = 1000; canvas.clientHeight = 500`);
    const [jx, jy] = h.run("worldToScreen(128, 0)");
    for (const mm of [3, 8, 30]) {
      assert.equal(h.run(`placementAt(${jx - mm * scale}, ${jy})`), 0, `${mm} mm inside A at ${scale}`);
      assert.equal(h.run(`placementAt(${jx + mm * scale}, ${jy})`), 1, `${mm} mm inside B at ${scale}`);
    }
    h.run("selectTool({remove: true})");
    await h.run(`removeAt(${jx - 8 * scale}, ${jy})`);
    assert.equal(h.el("overlap-picker").hidden, true);
    assert.deepEqual(json(h.calls.at(-1)), {path: "/api/remove", body: {placement: 0}});
  }
});

// Track as the engine sends it: a chord every 10 mm or so along each piece.
const chords = (from, to, n = 13) => Array.from({length: n + 1}, (_, i) =>
  [from[0] + (to[0] - from[0]) * i / n, from[1] + (to[1] - from[1]) * i / n, from[2] ?? 0]);
const bend = (cx, cy, radius, from, to, n = 14) => Array.from({length: n + 1}, (_, i) => {
  const t = (from + (to - from) * i / n) * Math.PI / 180;
  return [cx + radius * Math.sin(t), cy + radius * (1 - Math.cos(t)), 0];
});
const wide = (line, name) => ({...track(line, name), width: 64});

test("a click near a joint picks one piece, however finely the track is sampled", async () => {
  // Every chord is painted as a quad with flat ends. Measured as a round reach about each
  // chord, the one before a piece's last made that piece painted 22 mm into its
  // neighbour, and a click near any joint a choice between the two.
  const pieces = [wide(chords([0, 0], [128, 0]), "A"), wide(chords([128, 0], [256, 0]), "B"),
    wide(bend(256, 0, 250, 0, 30), "C"), wide(bend(256, 0, 250, 30, 60), "D")];
  const joints = [[128, 0, 0], [256, 0, 0], [256 + 125, 250 * (1 - Math.cos(Math.PI / 6)), 30]];
  for (const scale of [0.9, 4]) {
    const h = harness({state: scene(pieces, 5), events: true});
    h.run(`view = {x: 256, y: 60, scale: ${scale}}; canvas.clientWidth = 2000; canvas.clientHeight = 1200`);
    joints.forEach(([jx, jy, degrees], before) => {
      const t = degrees * Math.PI / 180, ux = Math.cos(t), uy = Math.sin(t);
      for (const side of [0, 20, -20]) for (const mm of [1, 3, 8, 15, 21, 30]) for (const way of [-1, 1]) {
        const [sx, sy] = h.run(`worldToScreen(${jx + way * ux * mm - uy * side}, ${jy + way * uy * mm + ux * side})`);
        const hits = json(h.run(`placementsAt(${sx}, ${sy})`));
        assert.deepEqual(hits.map(hit => [hit.placement, hit.painted]), [[way < 0 ? before : before + 1, true]],
          `${mm} mm ${way < 0 ? "before" : "past"} joint ${before}, ${side} mm aside, at ${scale}`);
      }
    });
    h.run("selectTool({remove: true})");
    const [sx, sy] = h.run("worldToScreen(120, 5)");
    await h.run(`removeAt(${sx}, ${sy})`);
    assert.equal(h.el("overlap-picker").hidden, true);
    assert.deepEqual(json(h.calls.at(-1)), {path: "/api/remove", body: {placement: 0}});
  }
});

// Track as the engine sends it: points to a hundredth of a millimetre, and a connector at
// each end of a piece, its heading pointing out of the piece.
const sent = (line, name, headings) => {
  const points = line.map(point => point.map(value => Math.round(value * 100) / 100));
  return {...wide(points, name), ports: [0, 1].map(port => ({port, x: points.at(-port)[0], y: points.at(-port)[1],
    deg: (headings[port] + (port ? 0 : 180)) % 360}))};
};

test("pieces that meet end on one line: a click on their joint picks one of them", () => {
  // Each piece's end is square to its connector's heading. Square to its own last chord,
  // two curves overlapped in a wedge a millimetre wide at their joint, and straight track
  // laid at 60 degrees in a hairline, its points being rounded: a click there was a choice.
  const turn = 250, radians = Math.PI / 180;
  const along = (t, d) => [128 + turn * Math.sin(t * radians) + d * Math.cos(t * radians),
    turn * (1 - Math.cos(t * radians)) + d * Math.sin(t * radians), 0];
  const pieces = [sent(chords([0, 0], [128, 0]), "A", [0, 0]), sent(bend(128, 0, turn, 0, 30), "B", [0, 30]),
    sent(bend(128, 0, turn, 30, 60), "C", [30, 60]), sent(chords(along(60, 0), along(60, 128)), "D", [60, 60]),
    sent(chords(along(60, 128), along(60, 256)), "E", [60, 60])];
  for (const [before, after] of [[0, 1], [1, 2], [2, 3], [3, 4]])
    assert.deepEqual([pieces[before].ports[1].x, pieces[before].ports[1].y], [pieces[after].ports[0].x, pieces[after].ports[0].y]);
  const h = harness({state: scene(pieces, 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
  [0, 30, 60, 60].forEach((degrees, before) => {
    const {x, y} = pieces[before].ports[1], ux = Math.cos(degrees * radians), uy = Math.sin(degrees * radians);
    for (let aside = -31.9; aside < 32; aside += 0.37) for (const on of [-0.3, -0.02, -0.002, 0.002, 0.02, 0.3]) {
      const hits = json(h.run(`placementsAt(${x + ux * on - uy * aside}, ${y + uy * on + ux * aside})`));
      assert.deepEqual(hits.map(hit => [hit.placement, hit.painted]), [[on < 0 ? before : before + 1, true]],
        `${on} mm past joint ${before}, ${aside.toFixed(2)} mm aside`);
    }
  });
  // The end is square to the connector found at it, facing out along the track: not to
  // one that lies elsewhere, faces another way, or belongs to another end of the piece.
  const bent = [[0, 0, 0], [10, 2, 0], [118, 0, 0], [128, 2, 0]];
  const ends = ports => {
    const h = harness({state: scene([{...wide(bent, "Bent"), ports}], 5)});
    const segments = json(h.run("drawingSegments(S.layout.placements)"));
    return [[segments[0].edge[0], segments[0].edge[3]], [segments.at(-1).edge[1], segments.at(-1).edge[2]]];
  };
  const [plainStart, plainEnd] = ends(undefined);
  for (const ports of [[], [{port: 1, x: 128, y: 2, deg: 90}], [{port: 1, x: 128, y: 2, deg: 180}],
                       [{port: 1, x: 128, y: 2, deg: 60}], [{port: 1, x: 128, y: 0.5, deg: 0}],
                       [{port: 1, x: 126, y: 2, deg: 0}], [{port: 1, x: 0, y: 0, deg: 0}]])
    assert.deepEqual(ends(ports), [plainStart, plainEnd], JSON.stringify(ports));
  const close = (points, expected) => points.forEach((point, i) => [0, 1].forEach(k =>
    assert.ok(Math.abs(point[k] - expected[i][k]) < 1e-9, `${JSON.stringify(points)} for ${JSON.stringify(expected)}`)));
  assert.notDeepEqual(plainEnd, [[128, 34, 0], [128, -30, 0]]);
  assert.deepEqual(ends([{port: 1, x: 128, y: 2, deg: 0}]), [plainStart, [[128, 34, 0], [128, -30, 0]]]);
  assert.deepEqual(ends([{port: 1, x: 128.01, y: 2.01, deg: 0}]), [plainStart, [[128, 34, 0], [128, -30, 0]]]);
  assert.deepEqual(ends([{port: 0, x: 0, y: 0, deg: 180}]), [[[0, 32, 0], [0, -32, 0]], plainEnd]);
  // A connector 34 degrees off the last chord still squares the end, to its own heading.
  const turned = Math.SQRT1_2 * 32;
  close(ends([{port: 1, x: 128, y: 2, deg: 45}])[1], [[128 - turned, 2 + turned], [128 + turned, 2 - turned]]);
  // As a switch's branch ends beside its through route: the connector at this end, not the first that faces its way.
  const aside = [Math.sin(Math.PI / 12) * 32, Math.cos(Math.PI / 12) * 32];
  close(ends([{port: 0, x: 0, y: 0, deg: 180}, {port: 1, x: 128, y: 0, deg: 0}, {port: 2, x: 128, y: 2, deg: 15}])[1],
    [[128 - aside[0], 2 + aside[1]], [128 + aside[0], 2 - aside[1]]]);
});

test("without a connector, a previewed piece's end is square to the engine's heading nearest its last chord", () => {
  // The engine's track ends on one of 24 headings, 15 degrees apart, and a curve's sampled
  // chords end a degree off. A previewed piece comes without its connectors.
  const rounded = line => line.map(point => point.map(value => Math.round(value * 100) / 100));
  const previewed = (line, name) => ({...wide(rounded(line), name), ports: undefined});
  const straight = sent(chords([0, 0], [128, 0]), "Placed straight", [0, 0]);
  const pieces = [straight, previewed(bend(128, 0, 250, 0, 30), "Curve"), previewed(bend(128, 0, 250, 30, 60), "Next curve"),
    previewed(bend(128, 0, 250, 30, 60).reverse(), "The same, laid the other way")];
  const h = harness({state: scene(pieces, 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
  const segments = json(h.run("drawingSegments(S.layout.placements)"));
  const of = i => segments.filter(s => s.placement === i);
  const startEdge = i => [of(i)[0].edge[0], of(i)[0].edge[3]], endEdge = i => [of(i).at(-1).edge[1], of(i).at(-1).edge[2]];
  assert.deepEqual(endEdge(0), [[128, 32, 0], [128, -32, 0]]);
  assert.deepEqual(startEdge(1), endEdge(0));             // on the placed straight's own end line
  assert.deepEqual(startEdge(2), endEdge(1));             // two previewed curves meet on one line,
  assert.deepEqual(endEdge(3), startEdge(2).reverse());   // whichever way each is laid
  // Its rails end on that line too.
  const rail = i => of(i)[0].rails.map(([from]) => from);
  assert.deepEqual(rail(1), [[128, 24, 0], [128, -24, 0]]);

  // A chord within three degrees of a heading is set right to it; farther off, a line
  // keeps its own direction, and so does a chord of no length.
  const squareTo = degrees => {
    const t = degrees * Math.PI / 180, line = [[0, 0, 0], [100 * Math.cos(t), 100 * Math.sin(t), 0]];
    const one = harness({state: scene([{...wide(line, "Line"), ports: undefined}], 5)});
    const edge = json(one.run("drawingSegments(S.layout.placements)[0].edge"));
    const turned = ([a, b]) => Math.atan2(b[0] - a[0], a[1] - b[1]) * 180 / Math.PI;
    return [turned([edge[0], edge[3]]), turned([edge[1], edge[2]])];
  };
  const near = (got, want) => got.every(angle => Math.abs(((angle - want + 540) % 360) - 180) < 1e-9);
  for (const [degrees, want] of [[32.9, 30], [27.1, 30], [15.5, 15], [0.5, 0], [-2.9, 0], [179, 180], [-178, 180], [-91, -90],
                                 [33.1, 33.1], [26.9, 26.9], [7.5, 7.5], [-4, -4], [176.9, 176.9]])
    assert.ok(near(squareTo(degrees), want), `a chord at ${degrees} degrees: ends square to ${squareTo(degrees)}, want ${want}`);
  const still = harness({state: scene([{...wide([[5, 5, 0], [5, 5, 0]], "Still"), ports: undefined}], 5)});
  assert.deepEqual(json(still.run("drawingSegments(S.layout.placements)[0].edge")), [[5, 5, 0], [5, 5, 0], [5, 5, 0], [5, 5, 0]]);

  // A previewed road plate's rims run on along that heading.
  const t = Math.PI / 6, plate = {...previewed(chords([10, 20], [10 + 128 * Math.cos(t), 20 + 128 * Math.sin(t)]), "Plate"),
    width: 160, overhang: 16};
  const rims = harness({state: scene([plate], 5)});
  const [head, tail] = json(rims.run("drawingSegments(S.layout.placements).filter(s => s.rim).map(s => s.edge)"));
  for (const [rim, way] of [[head, -1], [tail, 1]]) {
    const out = [rim[1][0] - rim[0][0], rim[1][1] - rim[0][1]];
    assert.ok(Math.abs(out[0] - way * 16 * Math.cos(t)) < 1e-9 && Math.abs(out[1] - way * 16 * Math.sin(t)) < 1e-9, JSON.stringify(out));
  }
});

test("a previewed curve's ghost is laid once where it meets climbing track", () => {
  // A slope comes down to the floor at the origin and a previewed curve goes on from there.
  // The slope's pieces are each of a height of their own, the curve of another level: square
  // to its first chord, the curve reached 0.6 mm over the slope's end at the deck's edge,
  // and the ghost was laid twice on that wedge, and not at all on the one across the track.
  const slope = sent(Array.from({length: 14}, (_, i) => [-128 + 128 * i / 13, 0, 5.6 * (1 - i / 13)]), "Slope", [0, 0]);
  const curve = {...wide(bend(0, 0, 250, 0, 30).map(point => point.map(value => Math.round(value * 100) / 100)), "Curve"),
    ports: undefined};
  for (const pieces of [[slope, curve], [curve, slope]]) {
    const h = harness({events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
    h.context.painted = pieces; h.context.record = recorder();
    h.run("ctx = record; drawLayout({placements: painted}, true)");
    const {ops} = h.context.record;
    for (const y of [-31, -20, -5, 5, 20, 31]) for (const x of [-0.5, -0.2, -0.05, 0.05, 0.2, 0.5])
      assert.equal(paintedOver(ops, x, y).length, 1, `${x}, ${y}: one layer of ghost`);
  }
});

test("headings half a turn apart give vectors that differ by their sign alone", () => {
  // To the last bit: the two pieces at a joint square their ends with the same numbers.
  const h = harness();
  for (let deg = -360; deg < 720; deg += 15) {
    const [x, y] = h.run(`headingVector(${deg})`), [bx, by] = h.run(`headingVector(${deg + 180})`);
    assert.ok(Object.is(x + bx, 0) && Object.is(y + by, 0) && x === -bx && y === -by, `${deg}: ${[x, y, bx, by]}`);
    assert.ok(Math.abs(x - Math.cos(deg * Math.PI / 180)) < 1e-12 && Math.abs(y - Math.sin(deg * Math.PI / 180)) < 1e-12, `${deg}`);
  }
});

test("a line of fewer than two points paints nothing and breaks nothing", () => {
  const plate = {...plateScene(["x"])[0], lines: [[], [[228, 250, 0]], chords([228, 250, 0], [356, 250, 0])],
    ports: [{port: 0, x: 228, y: 250, deg: 180}, {port: 1, x: 356, y: 250, deg: 0}]};
  const west = {...plateScene(["s0"])[0], lines: [[], chords([100, 250, 0], [228, 250, 0]), [[228, 250, 0]]]};
  const h = harness({state: scene([plate, west], 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
  const segments = json(h.run("drawingSegments(S.layout.placements)"));
  assert.deepEqual([segments.filter(s => s.placement === 0).length, segments.filter(s => s.rim).length,
    segments.filter(s => s.placement === 1).length], [15, 2, 13]);
  assert.equal(segments.filter(s => s.on).length, 2);
  assert.deepEqual(json(h.run("placementsAt(220, 250)")).map(hit => hit.placement), [1]);
  assert.deepEqual(json(h.run("placementsAt(220, 310)")).map(hit => [hit.placement, hit.rim]), [[0, true]]);
  h.context.record = recorder();
  h.run("ctx = record; drawLayout(S.layout, false); drawLayout(S.layout, true)");
  // An armed stone asks the pieces painted there where they end.
  for (const piece of [plate, west]) Object.assign(piece, {stone_ok: true, mid: [piece.lines.at(-1)[0][0] + 1, 250]});
  west.lines = [chords([100, 250, 30], [228, 250, 30]), []]; west.mid = [228, 250]; west.ports = [];
  const stones = harness({state: scene([plate, west], 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
  assert.deepEqual(json(stones.run("stoneMountsAt(232, 250)")).map(mount => mount.placement), [1, 0]);
  assert.deepEqual(json(stones.run("stoneMountsAt(240, 250)")).map(mount => mount.placement), [0]);
});

test("the drawing, the picks and an armed stone do without Array.prototype.at", () => {
  // Safari before 15.4 has none, nor Chromium before 92: the page's own arrays, as a state
  // parsed there gives them, then answer to no `at`.
  const row = (z, name) => ({...wide(chords([0, 100, z], [128, 100, z]), name), stone_ok: true, mid: [64, 100],
    ports: [{port: 0, x: 0, y: 100, deg: 180}, {port: 1, x: 128, y: 100, deg: 0}]});
  const pieces = [...plateScene(["s0", "x", "s1"]), row(0, "Ground row"), row(153.6, "Raised row"),
    wide(chords([128, 100, 153.6], [256, 100, 153.6]), "Follower")];
  const outcome = at => {
    const h = harness({state: scene(pieces, 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
    h.run("S = JSON.parse(JSON.stringify(S))");
    if (!at) h.run("delete Array.prototype.at");
    assert.equal(h.run("typeof S.layout.placements.at"), at ? "function" : "undefined");
    h.context.record = recorder();
    h.run("ctx = record; drawLayout(S.layout, false); drawLayout(S.layout, true)");
    return json({painted: h.context.record.ops.length,
      picks: h.run("[[220, 250], [220, 310], [292, 250], [364, 260]].map(([x, y]) => placementsAt(x, y))"),
      stones: h.run("[[140, 100], [120, 100], [64, 100]].map(([x, y]) => stoneMountsAt(x, y))")});
  };
  const without = outcome(false);
  assert.deepEqual(without, outcome(true));
  assert.deepEqual(without.picks.map(hits => hits.map(hit => hit.placement)), [[0], [1], [1], [2]]);
  // Past the rows' faces the follower stands for the raised one; on the rows, both heights.
  assert.deepEqual(without.stones.map(mounts => mounts.map(mount => [mount.placement, mount.at_port])),
    [[[4, 1]], [[4, 1], [3, 1]], [[4, null], [3, null]]]);
});

test("a road plate's rim runs on along its connector's heading", () => {
  // A plate whose sampled track bends at its end: the rim is a rectangle square to the
  // connector, as far as the body reaches, whichever end it is.
  const line = [[200, 250, 0], [210, 252, 0], [318, 250, 0], [328, 252, 0]];
  const rims = ports => {
    const h = harness({state: scene([{...track(line, "Bent plate"), width: 160, overhang: 16, ports}], 5)});
    return json(h.run("drawingSegments(S.layout.placements).filter(s => s.rim).map(s => s.edge)"));
  };
  const [head, tail] = rims([{port: 0, x: 200, y: 250, deg: 180}, {port: 1, x: 328, y: 252, deg: 0}]);
  assert.deepEqual(head, [[200, 170], [184, 170], [184, 330], [200, 330]]);
  assert.deepEqual(tail, [[328, 332], [344, 332], [344, 172], [328, 172]]);
  // Without its connectors, a previewed plate's rims run on along its last chords.
  const [, loose] = rims([]);
  assert.ok(Math.abs(Math.hypot(loose[1][0] - loose[0][0], loose[1][1] - loose[0][1]) - 16) < 1e-9);
  assert.ok(Math.abs((loose[1][1] - loose[0][1]) / (loose[1][0] - loose[0][0]) - 0.2) < 1e-9);
});

test("pieces as near as each other are named topmost first, whichever was laid first", () => {
  // Past the common open end of two rows, one above the other, both ends are merely near.
  const row = z => wide(chords([-64, 0, z], [64, 0, z]), `Row at ${z}`);
  for (const pieces of [[row(0), row(153.6)], [row(153.6), row(0)]]) {
    const h = harness({state: scene(pieces, 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
    for (const past of [3, 10, 20])
      assert.deepEqual(json(h.run(`placementsAt(${64 + past}, 0)`)).map(hit => [pieces[hit.placement].name, hit.painted]),
        [["Row at 153.6", false], ["Row at 0", false]]);
  }
  // The nearer of two comes first, whatever their heights.
  const short = z => wide(chords([-64, 0, z], [60, 0, z]), `Short row at ${z}`);
  for (const pieces of [[row(0), short(153.6)], [short(153.6), row(0)], [short(0), row(153.6)]]) {
    const h = harness({state: scene(pieces, 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
    assert.deepEqual(json(h.run("placementsAt(70, 0)")).map(hit => pieces[hit.placement].name.startsWith("Short")), [false, true]);
  }
});

// A level crossing between two straights along y = 250, its track from x = 228 to 356 and
// its plate 16 mm past both ends; `order` lays the three in any order.
const plateScene = (order, {z = 0, from = z} = {}) => {
  const parts = {
    s0: wide(chords([100, 250, from], [228, 250, z]).map((p, i) => [p[0], p[1], from + (z - from) * i / 13]), "West"),
    x: {...track(chords([228, 250, z], [356, 250, z]), "Level crossing"), width: 160, overhang: 16},
    s1: wide(chords([356, 250, z], [484, 250, z]), "East")};
  return order.map(name => parts[name]);
};
// A canvas that keeps what is painted: every fill with its polygons, every stroke with its lines.
function recorder() {
  const ops = []; let path = [];
  return {ops, beginPath() { path = []; }, moveTo(x, y) { path.push([[x, y]]); },
    lineTo(x, y) { path.at(-1).push([x, y]); }, closePath() {},
    fill() { ops.push({fill: path, style: this.fillStyle}); }, stroke() { ops.push({stroke: path}); }};
}
const holds = (polygon, x, y) => {
  let inside = false;
  for (let i = 0, j = polygon.length - 1; i < polygon.length; j = i++) {
    const [xi, yi] = polygon[i], [xj, yj] = polygon[j];
    if ((yi > y) !== (yj > y) && x < (xj - xi) * (y - yi) / (yj - yi) + xi) inside = !inside;
  }
  return inside;
};
const paintedOver = (ops, x, y) => ops.map((op, i) => op.fill?.some(polygon => holds(polygon, x, y)) ? i : -1)
  .filter(i => i >= 0);
const railAt = (ops, x, y) => ops.findLastIndex(op => op.stroke?.some(([a, b]) =>
  Math.abs(a[1] - y) < 1e-6 && Math.abs(b[1] - y) < 1e-6 && Math.min(a[0], b[0]) <= x && x <= Math.max(a[0], b[0])));

for (const order of [["s0", "x", "s1"], ["x", "s0", "s1"], ["s0", "s1", "x"]]) {
  test(`track joined to a road plate keeps its rails over the plate's rim: ${order.join(" ")}`, () => {
    // The plate lies 16 mm under the end of the track joined to it. Painted in the order of
    // the pieces, a plate laid after its neighbour covered that much of its rails.
    const h = harness({events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
    h.context.painted = plateScene(order); h.context.record = recorder();
    h.run("ctx = record; drawLayout({placements: painted}, false)");
    const {ops} = h.context.record;
    for (const [x, name] of [[214, "West"], [224, "West"], [360, "East"], [370, "East"]]) for (const y of [226, 274]) {
      const rail = railAt(ops, x, y);
      assert.ok(rail >= 0, `${name}'s rail is painted at ${x}, ${y}`);
      assert.deepEqual(paintedOver(ops, x, y).filter(i => i > rail), [], `nothing covers ${name}'s rail at ${x}`);
    }
    // The rim is painted beside the track, in the plate's colour, and its own rails end with its track.
    const [body] = paintedOver(ops, 292, 320);
    assert.deepEqual(paintedOver(ops, 220, 320), [body]);
    assert.deepEqual(paintedOver(ops, 364, 180), [body]);
    assert.deepEqual(paintedOver(ops, 208, 320), []);  // 4 mm beyond the rim
    assert.equal(railAt(ops, 220, 226) > body, true);
    assert.equal(ops[body + 1].stroke.every(([a, b]) => Math.min(a[0], b[0]) >= 228 - 1e-9 &&
      Math.max(a[0], b[0]) <= 356 + 1e-9), true);
  });
}

test("a road plate up a climb lies under the track that climbs to it, in its own colour", () => {
  // Track that climbs to a raised plate is lower than the plate until the joint: ordered
  // by height alone, the plate's rim would cover its last rails.
  const h = harness({events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
  h.context.painted = plateScene(["s0", "x", "s1"], {z: 30, from: 10}); h.context.record = recorder();
  h.run("ctx = record; drawLayout({placements: painted}, false)");
  const {ops} = h.context.record;
  for (const x of [214, 224]) for (const y of [226, 274]) {
    const rail = railAt(ops, x, y);
    assert.ok(rail >= 0);
    assert.deepEqual(paintedOver(ops, x, y).filter(i => i > rail), []);
  }
  // Coloured by its own height, not by its place in the order.
  const [body] = paintedOver(ops, 292, 320);
  assert.deepEqual(paintedOver(ops, 220, 320), [body]);
  assert.equal(ops[body].style, h.run("elevColor(20)"));  // 30 mm, over a lowest track at 10
});

test("a ghost is laid once where its pieces overlap at one height", () => {
  // A suggestion is one translucent colour: laid piece by piece, it would be twice as
  // dense where a road plate's rim lies under its neighbour's end.
  const h = harness({events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
  h.context.painted = plateScene(["s0", "x", "s1"]); h.context.record = recorder();
  h.run("ctx = record; drawLayout({placements: painted}, true)");
  const flat = h.context.record.ops;
  assert.deepEqual(flat.map(op => Object.keys(op)[0]), ["fill"]);
  assert.equal(flat[0].style, "rgba(44,138,75,.35)");
  for (const [x, y] of [[220, 250], [220, 320], [292, 250], [150, 250], [450, 250]])
    assert.ok(flat[0].fill.some(polygon => holds(polygon, x, y)), `the ghost covers ${x}, ${y}`);
  // Track at another height is laid apart, and shows through where it crosses.
  h.context.painted = [...plateScene(["s0", "x", "s1"]), wide(chords([292, 100, 120], [292, 400, 120]), "Over")];
  h.context.record = recorder();
  h.run("ctx = record; drawLayout({placements: painted}, true)");
  assert.deepEqual(h.context.record.ops.map(op => Object.keys(op)[0]), ["fill", "fill"]);
  assert.deepEqual(h.context.record.ops.map(op => op.fill.length), [13 + 15 + 13, 13]);
  // Track that climbs to the plate lies on its rim as flat track does: its last pieces,
  // each at a height of its own, are laid with the plate, not over it.
  for (const [z, from] of [[30, 10], [30, 50]]) {
    h.context.painted = plateScene(["s0", "x", "s1"], {z, from}); h.context.record = recorder();
    h.run("ctx = record; drawLayout({placements: painted}, true)");
    const {ops} = h.context.record;
    for (const [x, y] of [[214, 250], [220, 240], [226, 270], [220, 320], [292, 250], [360, 250]])
      assert.equal(paintedOver(ops, x, y).length, 1, `one layer of ghost at ${x}, ${y} (plate at ${z}, from ${from})`);
    assert.equal(paintedOver(ops, 150, 250).length, 1);
    // The pieces of the climb beyond the rim keep their own heights, as before.
    assert.notEqual(paintedOver(ops, 150, 250)[0], paintedOver(ops, 220, 250)[0]);
  }
  // What lies off the screen is left out of the path.
  h.context.painted = [...plateScene(["s0", "x", "s1"]), wide(chords([2000, 250, 0], [2128, 250, 0]), "Far")];
  h.context.record = recorder();
  h.run("ctx = record; drawLayout({placements: painted}, true)");
  assert.deepEqual(h.context.record.ops.map(op => op.fill.length), [13 + 15 + 13]);
});

for (const order of [["s0", "x", "s1"], ["x", "s0", "s1"], ["s0", "s1", "x"]]) {
  test(`a click on track over a road plate's rim picks the track; beside it, the plate: ${order.join(" ")}`, () => {
    const h = harness({state: scene(plateScene(order), 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
    const at = (x, y) => json(h.run(`placementsAt(${x}, ${y})`)).map(hit => [order[hit.placement], hit.painted]);
    assert.deepEqual(at(220, 250), [["s0", true]]);   // the neighbour's end, over the rim
    assert.deepEqual(at(188, 250), [["s0", true]]);   // 40 mm before the joint
    assert.deepEqual(at(364, 260), [["s1", true]]);
    assert.deepEqual(at(220, 310), [["x", true]]);    // the rim beside the track
    assert.deepEqual(at(292, 250), [["x", true]]);    // the plate's own track
    assert.deepEqual(at(292, 325), [["x", true]]);    // the plate beside its track
    assert.deepEqual(at(205, 310), [["x", false]]);   // 7 mm beyond the rim: within reach, not on it
  });
}

test("a raised road plate's rim is a choice with the track hidden under it, the plate first", async () => {
  // A plate 153.6 mm up, the track that reaches it, and ground track across under its
  // west rim: the rim is the surface painted there. It gives way to the track that
  // lies on it, the end of its neighbour, never to track it covers.
  for (const order of [["s0", "x", "s1", "under"], ["under", "s1", "x", "s0"]]) {
    const parts = Object.fromEntries(plateScene(["s0", "x", "s1"], {z: 153.6}).map((piece, i) => [["s0", "x", "s1"][i], piece]));
    parts.under = wide(chords([220, 100, 0], [220, 400, 0]), "Under");
    const h = harness({state: scene(order.map(name => parts[name]), 5), events: true,
      overrides: {worldToScreen: (x, y) => [x, y]}});
    const at = (x, y) => json(h.run(`placementsAt(${x}, ${y})`)).map(hit => order[hit.placement]);
    assert.deepEqual(at(220, 310), ["x", "under"]);     // on the rim beside the track
    assert.deepEqual(at(292, 250), ["x"]);              // the plate's own deck, clear of the ground track
    assert.deepEqual(at(232, 310), ["x", "under"]);     // its deck over the ground track
    assert.deepEqual(at(220, 250), ["s0", "under"]);    // its neighbour's end, on the rim, over the ground track
    assert.deepEqual(at(200, 250), ["s0", "under"]);
    assert.deepEqual(at(220, 150), ["under"]);
    h.run("selectTool({remove: true})");
    await h.run("removeAt(220, 310)");
    assert.equal(h.calls.length, 0, "nothing is removed before the choice");
    assert.equal(h.el("overlap-picker").hidden, false);
    assert.equal(h.run("selectedPiece"), order.indexOf("x"));
  }
});

test("a rim gives way to the track on itself, not to track that lies on another plate's rim", () => {
  // A ground plate with its neighbours, and a plate 153.6 mm up whose rim hangs over the
  // ground plate's west joint: the west track lies on the ground plate's rim, which gives
  // way to it, and under the raised plate's, which is a choice with it.
  const ground = plateScene(["s0", "x", "s1"]);
  const raised = {...track(chords([232, 250, 153.6], [360, 250, 153.6]), "Raised crossing"), width: 160, overhang: 16};
  const h = harness({state: scene([...ground, raised], 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
  const at = (x, y) => json(h.run(`placementsAt(${x}, ${y})`)).map(hit => [hit.placement, hit.rim]);
  // 216 to 228 is under both rims: the ground plate's (212 to 228) and the raised one's (216 to 232).
  assert.deepEqual(at(220, 250), [[3, true], [0, false]]);
  assert.deepEqual(at(220, 310), [[3, true], [1, true]]);
  assert.deepEqual(at(214, 250), [[0, false]]);
});

test("the pieces that meet a road plate's end lie on its rim there, and are of its level", () => {
  // Per segment of the piece called *name*: the plates it lies on, and its level.
  const lying = (pieces, name) => {
    const h = harness({events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
    h.context.pieces = pieces;
    return json(h.run(`drawingSegments(pieces).filter(s => pieces[s.placement].name === "${name}")
      .map(s => [s.on ?? null, s.level ?? null])`));
  };
  const on = (pieces, name) => lying(pieces, name).filter(([plates]) => plates !== null);
  // Flat track joined to the plate: its first two chords, 19.7 mm, reach over the 16 mm rim.
  // The whole piece is of the plate's level, and stays one fill.
  for (const order of [["s0", "x", "s1"], ["x", "s1", "s0"]]) {
    const flat = plateScene(order), plate = order.indexOf("x");
    for (const name of ["West", "East"]) {
      assert.deepEqual(on(flat, name), [[[plate], 0], [[plate], 0]]);
      assert.deepEqual(lying(flat, name).map(([, level]) => level), Array(13).fill(0));
    }
    assert.deepEqual(lying(flat, "Level crossing"), Array(15).fill([null, null]));
    const h = harness({events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
    h.context.pieces = flat;
    assert.deepEqual(json(h.run("drawingBatches(pieces).map(batch => batch[0].placement)")).sort(), [0, 1, 2]);
    // The plate first, then the pieces on its rims in the order laid.
    assert.deepEqual(json(h.run("drawingBatches(pieces).map(batch => pieces[batch[0].placement].name)")),
      ["Level crossing", ...order.filter(name => name !== "x").map(name => ({s0: "West", s1: "East"})[name])]);
  }
  // Track that climbs to the plate, or down to it, however steeply: the pieces of the climb
  // on the rim are of the plate's level, and the others keep their own heights.
  for (const from of [10, 50, 130]) {
    const climb = lying(plateScene(["s0", "x", "s1"], {z: 30, from}), "West");
    const there = climb.filter(([plates]) => plates !== null);
    assert.ok(there.length >= 2 && there.length < climb.length / 2);
    assert.deepEqual(there, there.map(() => [[1], 30]));
    assert.ok(climb.filter(([plates]) => plates === null).every(([, level]) => level === null));
  }
  // The plate's track runs from 228, 250 to 356, 250 and its rims lie 16 mm past each end,
  // from 170 to 330 across. Track whose end is within a rim's reach of the plate's end, at
  // its height, meets it: joined a joint's play off, or come to it from any side.
  for (const [line, lies] of [
    [chords([100, 252, 0], [225, 252, 0]), true], [chords([228, 394, 0], [228, 266, 0]), true],
    [chords([484, 252, 0], [359, 252, 0]), true], [chords([356, 106, 0], [356, 234, 0]), true],
    [chords([100, 250, 0.01], [228, 250, 0.01]), true],        // its height, as rounded
    [chords([228, 394, 0], [228, 266.5, 0]), false],           // half a millimetre out of reach
    [chords([100, 380, 0], [218, 259, 0]), true],              // across a corner, 13.5 mm off
    [chords([100, 380, 0], [216, 261.5, 0]), false],           // and 16.6 mm off
    [chords([100, 250, 0.1], [228, 250, 0.1]), false],         // a tenth of a millimetre up
    [chords([100, 250, 5.6], [228, 250, 5.6]), false],
    // Track across the rim, beside it, or ending on it far from the plate's end is no neighbour.
    [chords([220, 100, 0], [220, 400, 0]), false], [chords([220, 100, 5.6], [220, 400, 5.6]), false],
    [chords([180, 100, 0], [180, 400, 0]), false], [chords([220, 100, 0], [220, 300, 0]), false]]) {
    const other = lying([...plateScene(["x"]), wide(line, "Other")], "Other");
    assert.equal(other.some(([plates]) => plates !== null), lies, JSON.stringify(line.at(-1)));
    assert.equal(other.every(([, level]) => level !== null), lies, JSON.stringify(line.at(-1)));
    assert.equal(other.some(([, level]) => level !== null), lies, JSON.stringify(line.at(-1)));
  }
  // Nor is another plate, though its track ends where this one's does.
  const second = {...plateScene(["x"])[0], lines: [chords([100, 250, 0], [228, 250, 0])], name: "Second"};
  assert.deepEqual(lying([...plateScene(["x"]), second], "Second"), Array(15).fill([null, null]));
});

test("a switch with a road plate on one branch stays one fill, its rails after its decks", () => {
  // Two routes from one stem, and a plate joined to the second: painted route by route, the
  // route on the rim would cover the other one's rails where the two overlap.
  const stem = chords([100, 250, 0], [228, 250, 0]), branch = chords([100, 250, 0], [228, 230, 0]);
  const plate = {...track(chords([228, 230, 0], [356, 230, 0]), "Level crossing"), width: 160, overhang: 16};
  for (const order of [["switch", "plate"], ["plate", "switch"]]) {
    const parts = {switch: {...wide(stem, "Switch"), lines: [stem, branch]}, plate};
    const h = harness({events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
    h.context.pieces = order.map(name => parts[name]);
    assert.deepEqual(json(h.run("drawingBatches(pieces).map(batch => [pieces[batch[0].placement].name, batch.length])")),
      [["Level crossing", 15], ["Switch", 26]]);
    // Both routes end on the rim, which lies 80 mm to either side of the plate's track.
    const lying = json(h.run("drawingSegments(pieces).filter(s => s.on).map(s => pieces[s.placement].name)"));
    assert.ok(lying.length >= 4 && lying.every(name => name === "Switch"), JSON.stringify(lying));
    h.context.record = recorder();
    h.run("ctx = record; drawLayout({placements: pieces}, false)");
    const {ops} = h.context.record;
    // The first route's rail at 150, 226 lies inside the second route's deck: nothing covers it.
    assert.deepEqual(paintedOver(ops, 150, 226).filter(i => i > railAt(ops, 150, 226)), []);
    assert.ok(railAt(ops, 150, 226) >= 0);
  }
});

test("of a piece with routes at two heights, only the route that ends on a road plate's rim lies on it", () => {
  // A fork: from one stem a route climbs 40 mm to a raised plate, and another stays on the
  // floor and runs on under the plate's rim. Asked of the piece as a whole, the flat route
  // took the plate's level with the route that meets it: painted over the plate, over the
  // piece's own climb and over any track up to the plate's height that crossed it.
  const climb = chords([100, 250], [228, 250]).map(([x, y], i) => [x, y, 40 * i / 13]);
  const flat = chords([100, 250, 0], [260, 280, 0]);
  const parts = {plate: {...track(chords([228, 250, 40], [356, 250, 40]), "Level crossing"), width: 160, overhang: 16},
    over: wide(chords([150, 100, 20], [150, 400, 20], 11), "Over")};
  // Whichever route the piece names first, and whichever way each runs.
  for (const routes of [[climb, flat], [flat, climb], [[...climb].reverse(), [...flat].reverse()]])
  for (const order of [["fork", "plate", "over"], ["over", "plate", "fork"], ["plate", "over", "fork"]]) {
    parts.fork = {...wide(climb, "Fork"), lines: routes};
    const h = harness({state: scene(order.map(name => parts[name]), 5), events: true,
      overrides: {worldToScreen: (x, y) => [x, y]}});
    const fork = json(h.run(`drawingSegments(S.layout.placements).filter(s => s.placement === ${order.indexOf("fork")})
      .map(s => [s.z, s.on ?? null, s.level ?? null])`));
    // The flat route, all of one height, lies on nothing; the last of the climb lies on the rim.
    assert.deepEqual(fork.filter(([z]) => z === 0), Array(13).fill([0, null, null]));
    const there = fork.filter(([, on]) => on !== null);
    assert.ok(there.length >= 2 && there.every(([z, on, level]) => z > 30 && level === 40 && on.length === 1),
      JSON.stringify(there));
    assert.ok(fork.filter(([, on]) => on === null).every(([, , level]) => level === null));
    const at = (x, y) => json(h.run(`placementsAt(${x}, ${y})`)).map(hit => order[hit.placement]);
    assert.deepEqual(at(220, 300), ["plate", "fork"]);   // the rim, over the flat route: a choice, the plate first
    assert.deepEqual(at(240, 300), ["plate", "fork"]);   // the deck, over it
    assert.deepEqual(at(222, 225), ["fork"]);            // the climb's end, on the rim
    assert.deepEqual(at(150, 262), ["over", "fork"]);    // the straight 20 mm up, over both routes
    h.context.record = recorder();
    h.run("ctx = record; drawLayout(S.layout, false)");
    const {ops} = h.context.record;
    // The plate's fill, its deck and both rims, is the last one over the flat route; the
    // straight's, of eleven chords, the last one where it crosses the fork.
    assert.equal(ops[paintedOver(ops, 220, 300).at(-1)].fill.length, 15);
    assert.equal(ops[paintedOver(ops, 150, 262).at(-1)].fill.length, 11);
  }
  // A route that meets the rim and, a long way back along itself, runs under it, as a spiral
  // does: only the track from its end on lies on the rim.
  const spiral = [...chords([220, 100, 0], [220, 400, 0]),
    ...chords([100, 250], [228, 250]).map(([x, y], i) => [x, y, 10 + 30 * i / 13])];
  for (const line of [spiral, [...spiral].reverse()]) {  // met with its last point, or its first
    const h = harness({state: scene([wide(line, "Spiral"), parts.plate], 5), events: true,
      overrides: {worldToScreen: (x, y) => [x, y]}});
    const turns = json(h.run("drawingSegments(S.layout.placements).filter(s => s.placement === 0).map(s => [s.z, s.on ?? null, s.level ?? null])"));
    assert.deepEqual(turns.filter(([z]) => z === 0), Array(13).fill([0, null, null]));
    assert.equal(turns.filter(([z, on, level]) => z > 30 && on !== null && level === 40).length, 4);
    assert.deepEqual(json(h.run("placementsAt(220, 300)")).map(hit => hit.placement), [1, 0]);
  }
  // A climb forced 12 mm into the plate's end meets it still, and all of its track over the
  // rim lies on it: 12 to 28 mm back from its end, farther than the rim's reach.
  const deep = chords([112, 250], [240, 250]).map(([x, y], i) => [x, y, 10 + 30 * i / 13]);
  for (const line of [deep, [...deep].reverse()]) {
    const h = harness({state: scene([wide(line, "Deep"), parts.plate], 5), events: true,
      overrides: {worldToScreen: (x, y) => [x, y]}});
    assert.deepEqual(json(h.run(`drawingSegments(S.layout.placements).filter(s => s.placement === 0 &&
      Math.max(s.a[0], s.b[0]) > 212.001 && Math.min(s.a[0], s.b[0]) < 227.999).map(s => [s.on ?? null, s.level ?? null])`)),
      Array(4).fill([[1], 40]));
    assert.equal(h.run("drawingSegments(S.layout.placements).filter(s => s.placement === 0 && s.on).length"), 4);
  }
});

test("a rim gives way to track that lies on it, though another route of the piece is painted over that track", () => {
  // A piece of two routes one above the other, the lower one joined to a road plate: on the
  // rim the lower route lies on the plate, under the upper one. A pick names a piece by its
  // topmost segment there, the upper route's, which lies on no rim: asked of that segment
  // alone, the rim was offered beside the piece under whose own track it lies.
  const low = chords([100, 250, 0], [228, 250, 0]), high = chords([100, 250, 60], [228, 250, 60]);
  for (const routes of [[low, high], [high, low]]) for (const order of [["two", "x", "s1"], ["x", "s1", "two"]]) {
    const parts = {two: {...wide(low, "Two levels"), lines: routes}, x: plateScene(["x"])[0], s1: plateScene(["s1"])[0]};
    const h = harness({state: scene(order.map(name => parts[name]), 5), events: true,
      overrides: {worldToScreen: (x, y) => [x, y]}});
    const at = (x, y) => json(h.run(`placementsAt(${x}, ${y})`)).map(hit => [order[hit.placement], hit.z]);
    assert.deepEqual(at(220, 250), [["two", 60]]);   // on the rim, under both routes
    assert.deepEqual(at(220, 310), [["x", 0]]);      // the rim beside the track
    assert.deepEqual(at(150, 250), [["two", 60]]);
  }
  // An upper route alone over the rim lies on nothing: the rim under it is a choice with it.
  const aside = chords([100, 322, 60], [228, 322, 60]);
  const two = {...wide(low, "Two levels"), lines: [low, aside]};
  const h = harness({state: scene([two, plateScene(["x"])[0]], 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
  const at = (x, y) => json(h.run(`placementsAt(${x}, ${y})`)).map(hit => [hit.placement, hit.rim]);
  assert.deepEqual(at(220, 325), [[0, false], [1, true]]);
  assert.deepEqual(at(220, 250), [[0, false]]);
  // What is merely near the pointer covers no rim: 2 px beside thin track that lies on the
  // rim, within that track's reach, the rim is the one thing painted, and picked.
  const thin = {...plateScene(["s0"])[0], width: 20};
  const beside = harness({state: scene([thin, plateScene(["x"])[0]], 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
  assert.deepEqual(json(beside.run("placementsAt(220, 262)")).map(hit => [hit.placement, hit.painted, hit.rim]),
    [[1, true, true]]);
  assert.deepEqual(json(beside.run("placementsAt(220, 258)")).map(hit => [hit.placement, hit.painted, hit.rim]),
    [[0, true, false]]);
});

test("a flat piece on a rim is painted after everything else of the plate's height", () => {
  // It is one fill, and its end has to cover the rim: track of its own height laid across
  // it later, far from the plate, lies under it too, on the canvas and in the choice.
  for (const order of [["s0", "x", "s1", "across"], ["across", "s1", "x", "s0"]]) {
    const parts = Object.fromEntries(plateScene(["s0", "x", "s1"]).map((piece, i) => [["s0", "x", "s1"][i], piece]));
    parts.across = wide(chords([150, 100, 0], [150, 400, 0]), "Across");
    const h = harness({state: scene(order.map(name => parts[name]), 5), events: true,
      overrides: {worldToScreen: (x, y) => [x, y]}});
    assert.deepEqual(json(h.run("placementsAt(150, 250)")).map(hit => order[hit.placement]), ["s0", "across"]);
    h.context.record = recorder();
    h.run("ctx = record; drawLayout(S.layout, false)");
    const {ops} = h.context.record;
    assert.equal(paintedOver(ops, 150, 250).length, 2);
    assert.equal(paintedOver(ops, 150, 250).at(-1), paintedOver(ops, 190, 250)[0]);  // the neighbour's own fill
    assert.deepEqual(paintedOver(ops, 150, 250).at(-1), paintedOver(ops, 220, 250).at(-1));
  }
});

test("track on the rims of two road plates is picked alone at either end", () => {
  // A piece shorter than two rims, between two plates, lies on both: each gives way to it.
  const plate = (from, name) => ({...track(chords([from, 250, 0], [from + 128, 250, 0]), name), width: 160, overhang: 16});
  const parts = {a: plate(100, "A"), short: wide(chords([228, 250, 0], [248, 250, 0], 2), "Short"), b: plate(248, "B")};
  for (const order of [["a", "short", "b"], ["b", "short", "a"], ["short", "a", "b"], ["b", "a", "short"]]) {
    const h = harness({state: scene(order.map(name => parts[name]), 5), events: true,
      overrides: {worldToScreen: (x, y) => [x, y]}});
    const at = (x, y) => json(h.run(`placementsAt(${x}, ${y})`)).map(hit => order[hit.placement]);
    // A's rim runs from 228 to 244 and B's from 232 to 248: both lie under the short piece.
    for (const x of [230, 236, 240, 246]) assert.deepEqual(at(x, 250), ["short"], `${x} in ${order}`);
    // Beside the track the two rims are a choice, the plate laid last first.
    assert.deepEqual(at(236, 300), ["a", "b"].sort((p, q) => order.indexOf(q) - order.indexOf(p)));
    h.context.record = recorder();
    h.run("ctx = record; drawLayout(S.layout, true)");
    assert.equal(paintedOver(h.context.record.ops, 236, 250).length, 1, "one layer of ghost on both rims");
  }
  // Between two plates a hair apart in height, as heights are rounded, it is of the higher
  // one's level: painted after both, whichever was laid or looked at last.
  for (const [za, zb] of [[0, 0.04], [0.04, 0]]) for (const order of [["a", "short", "b"], ["b", "short", "a"]]) {
    const raised = (piece, z) => ({...piece, lines: [piece.lines[0].map(([x, y]) => [x, y, z])]});
    const lifted = {a: raised(parts.a, za), short: raised(parts.short, 0.02), b: raised(parts.b, zb)};
    const h = harness({events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
    h.context.pieces = order.map(name => lifted[name]);
    assert.deepEqual(json(h.run("drawingSegments(pieces).filter(s => s.placement === 1).map(s => s.level)")), [0.04, 0.04]);
    assert.equal(h.run("drawingBatches(pieces).at(-1)[0].placement"), 1);
  }
});

test("track that crosses a road plate without meeting its end is ordered by height alone", () => {
  // A plate one slight slope above a straight, 5.6 mm, covers it across its deck and across
  // its rim, as any higher piece does; at one height the piece laid later is on top.
  const pick = (order, z, x) => {
    const parts = {x: plateScene(["x"])[0], other: wide(chords([x, 100, z], [x, 400, z]), "Other")};
    const h = harness({state: scene(order.map(name => parts[name]), 5), events: true,
      overrides: {worldToScreen: (x, y) => [x, y]}});
    h.context.record = recorder();
    h.run("ctx = record; drawLayout(S.layout, false)");
    const last = paintedOver(h.context.record.ops, x, 300).at(-1);
    const picked = json(h.run(`placementsAt(${x}, 300)`)).map(hit => order[hit.placement]);
    // The first of the choice is the piece painted last there.
    assert.equal(h.context.record.ops[last].fill.length > 13, picked[0] === "x", `${order} at ${z}, ${x}`);
    return picked;
  };
  for (const x of [220, 292]) for (const order of [["other", "x"], ["x", "other"]]) {  // across its rim, its deck
    for (const below of [-0.1, -5.6, -11.2, -16, -16.8, -76.8]) assert.deepEqual(pick(order, below, x), ["x", "other"]);
    for (const above of [0.1, 5.6, 16, 16.8]) assert.deepEqual(pick(order, above, x), ["other", "x"]);
    assert.deepEqual(pick(order, 0, x), [order[1], order[0]]);
  }
});

test("two quads overlap where no side of either parts them, and touching is no overlap", () => {
  const h = harness();
  const square = (x, y, size) => [[x, y], [x + size, y], [x + size, y + size], [x, y + size]];
  const diamond = [[0, -10], [10, 0], [0, 10], [-10, 0]];
  const overlap = (p, q) => { h.context.pair = [p, q]; return h.run("quadsOverlap(...pair)"); };
  assert.equal(overlap(square(0, 0, 10), square(5, 5, 10)), true);
  assert.equal(overlap(square(0, 0, 10), square(10, 0, 10)), false);   // an edge in common
  assert.equal(overlap(square(0, 0, 10), square(10.001, 0, 10)), false);
  assert.equal(overlap(square(0, 0, 10), square(9.999, 0, 10)), true);
  // Only a side of the diamond parts it from a square by its corner, whichever is asked first.
  assert.equal(overlap(diamond, square(6, 6, 10)), false);
  assert.equal(overlap(square(6, 6, 10), diamond), false);
  assert.equal(overlap(diamond, square(4, 4, 10)), true);
  assert.equal(overlap(square(4, 4, 10), diamond), true);
  // A chord of a curve is no parallelogram: its fourth side parts it on its own, from
  // either side of the question.
  const slanted = [[0, 0], [10, 0], [10, 10], [-10, 10]], below = square(-9, 1, 3);
  assert.equal(overlap(slanted, below), false);
  assert.equal(overlap(below, slanted), false);
  assert.equal(overlap(slanted, square(-6, 4, 3)), true);
  // A quad with a side of no length is parted by its other sides alone.
  assert.equal(overlap([[0, 0], [0, 0], [10, 0], [0, 10]], square(2, 2, 3)), true);
});

test("two road plates' rims over one another are still a choice, and a rim alone is its plate", () => {
  const plate = y => ({...track(chords([228, y, 0], [356, y, 0]), "Level crossing"), width: 160, overhang: 16});
  const h = harness({state: scene([plate(250), {...plate(250), lines: [chords([84, 250, 0], [212, 250, 0])]}], 5),
    events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
  // The first plate's west rim runs from 212 to 228, the second's east rim too.
  assert.deepEqual(json(h.run("placementsAt(220, 300)")).map(hit => [hit.placement, hit.painted]), [[1, true], [0, true]]);
  assert.deepEqual(json(h.run("placementsAt(220, 300)")).map(hit => hit.z), [0, 0]);
  // A rim over another plate's own deck is a choice too, the plate laid last first: no
  // plate lies on another's rim.
  for (const pieces of [[plate(250), {...plate(250), lines: [chords([364, 250, 0], [492, 250, 0])]}],
                        [{...plate(250), lines: [chords([364, 250, 0], [492, 250, 0])]}, plate(250)]]) {
    const h = harness({state: scene(pieces, 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
    assert.deepEqual(json(h.run("placementsAt(352, 300)")).map(hit => [hit.placement, hit.painted]),
      [[1, true], [0, true]]);
  }
});

test("a rim longer than its piece is wide is found by a click", () => {
  // The shortlist of pieces near the pointer reaches as far as a body does past its track.
  const piece = {...track(chords([200, 250, 0], [300, 250, 0]), "Long rim"), width: 20, overhang: 60};
  const h = harness({state: scene([piece], 5), events: true, overrides: {worldToScreen: (x, y) => [x, y]}});
  assert.deepEqual(json(h.run("placementsAt(150, 250)")).map(hit => hit.painted), [true]);
  assert.deepEqual(json(h.run("placementsAt(350, 255)")).map(hit => hit.painted), [true]);
  assert.deepEqual(json(h.run("placementsAt(120, 250)")), []);
});

test("pieces painted over one another under the pointer still offer the chooser", () => {
  const h = harness({state: scene(tracks(), 5), events: true});
  h.run("view = {x: 0, y: 0, scale: 1}; canvas.clientWidth = 1000; canvas.clientHeight = 500");
  const [x, y] = h.run("worldToScreen(0, 0)");
  assert.deepEqual(json(h.run(`placementsAt(${x}, ${y}).map(hit => hit.placement)`)), [0, 1]);
});

test("right-click removes the piece under the pointer; a touch long-press does not", async () => {
  const h = harness({state: scene([track([[-100, 0, 0], [100, 0, 0]])]), events: true, overrides: {redraw() {}}});
  let prevented = 0;
  const menu = pointerType => h.el("canvas").fire("contextmenu",
    {pointerType, clientX: 250, clientY: 250, preventDefault() { prevented++; }});
  await menu("touch");
  assert.equal(h.calls.length, 0);
  await menu("mouse");
  assert.deepEqual(JSON.parse(JSON.stringify(h.calls)), [{path: "/api/remove", body: {placement: 0}}]);
  assert.equal(prevented, 2);  // the browser's own menu never opens over the track
});

test("a click anywhere on an open end's arrow takes that end, the nearest arrow first", async () => {
  // Two straights face each other across a 75 mm gap, and a third, off to the west, ends
  // facing north. Zoomed in, each red arrow reaches 48 px from its connector's dot: its
  // head is as much the end's target as the dot. Zoomed out, the arrows shrink to 16 px,
  // and their targets with them.
  const right = track([[75, 0, 0], [203, 0, 0]], "Right");
  right.ports = [{port: 0, open: true, sealed: false, x: 75, y: 0, deg: 180, name: "a"},
    {port: 1, open: false, sealed: false, x: 203, y: 0, deg: 0, name: "b"}];
  const left = track([[-128, 0, 0], [0, 0, 0]], "Left");
  left.ports = [{port: 0, open: false, sealed: false, x: -128, y: 0, deg: 180, name: "a"},
    {port: 1, open: true, sealed: false, x: 0, y: 0, deg: 0, name: "b"}];
  const north = track([[-250, -128, 0], [-250, 0, 0]], "North");
  north.ports = [{port: 0, open: false, sealed: false, x: -250, y: -128, deg: 270, name: "a"},
    {port: 1, open: true, sealed: false, x: -250, y: 0, deg: 90, name: "b"}];
  const state = scene([right, left, north], 5);
  state.open_ends = [[0, 0], [1, 1], [2, 1]];
  const h = harness({state, events: true, overrides: {redraw() {}}});
  h.run("view = {x: 0, y: 0, scale: 1.6}; canvas.clientWidth = 1000; canvas.clientHeight = 500");
  h.run('selectTool({piece: {piece: "straight", pieceName: "Straight rail", entry: 0, exit: 1, label: "ahead"}})');
  // The left straight's dot; the right one's is 120 px on, its arrow pointing back.
  const [x, y] = h.run("worldToScreen(0, 0)");
  // On the left arrow's head, 44 px out; between the two heads, nearer each in turn;
  // and 25 px beside the left arrow's head, out of reach of both.
  for (const [dx, dy] of [[44, 0], [55, 0], [66, 0], [44, 25]]) await h.run(`activateAt(${x + dx}, ${y + dy})`);
  // North is up the screen, though screen y counts downward: on that arrow's head.
  const [nx, ny] = h.run("worldToScreen(-250, 0)");
  await h.run(`activateAt(${nx}, ${ny - 44})`);
  // Zoomed out: on its head, 14 px up; and 40 px up, 24 px beyond the head.
  h.run("view.scale = 0.4");
  const [zx, zy] = h.run("worldToScreen(-250, 0)");
  for (const up of [14, 40]) await h.run(`activateAt(${zx}, ${zy - up})`);
  assert.deepEqual(json(h.calls), [
    {path: "/api/attach", body: {piece: "straight", entry: 0, at: [1, 1]}},
    {path: "/api/attach", body: {piece: "straight", entry: 0, at: [1, 1]}},
    {path: "/api/attach", body: {piece: "straight", entry: 0, at: [0, 0]}},
    {path: "/api/attach", body: {piece: "straight", entry: 0, at: [2, 1]}},
    {path: "/api/attach", body: {piece: "straight", entry: 0, at: [2, 1]}}]);
});

// Two straights face each other across a gap of `gap` mm, as where a loop has nearly come
// round: the left one ends at the origin pointing east, the right one starts beyond the gap
// pointing west. With no gap, the two ends meet at one point.
function facingEnds(gap, overrides = {}) {
  const left = track([[-128, 0, 0], [0, 0, 0]], "Left");
  left.ports = [{port: 0, open: false, sealed: false, x: -128, y: 0, deg: 180, name: "a"},
    {port: 1, open: true, sealed: false, x: 0, y: 0, deg: 0, name: "b"}];
  const right = track([[gap, 0, 0], [gap + 128, 0, 0]], "Right");
  right.ports = [{port: 0, open: true, sealed: false, x: gap, y: 0, deg: 180, name: "a"},
    {port: 1, open: false, sealed: false, x: gap + 128, y: 0, deg: 0, name: "b"}];
  const state = scene([left, right], 5);
  state.open_ends = [[0, 1], [1, 0]];
  if (!gap) state.matable = [[[0, 1], [1, 0]]];
  const h = harness({state, events: true, overrides: {redraw() {}, ...overrides}});
  h.run("canvas.clientWidth = 1000; canvas.clientHeight = 500");
  return h;
}

// Zoomed to `scale`, the ends of facingEnds(20), each with where to click it: on its dot,
// and 6 px behind it, just off the dot over its own piece (west of the left end's dot,
// east of the right end's).
function facingClicks(h, scale) {
  h.run(`view = {x: 0, y: 0, scale: ${scale}}`);
  const [lx, ly] = h.run("worldToScreen(0, 0)"), [rx, ry] = h.run("worldToScreen(20, 0)");
  return [[[0, 1], lx, ly], [[0, 1], lx - 6, ly], [[1, 0], rx, ry], [[1, 0], rx + 6, ry]];
}

test("a click on an open end's dot, or just behind it, takes that end though a facing arrow runs over it", async () => {
  // 20 mm apart, the ends are closer than an arrow is long: zoomed in, 32 px apart with
  // 48 px arrows; zoomed out, 8 px apart with 16 px arrows. Each arrow runs over the other
  // end's dot, yet the dot clicked names its own end, and the armed piece attaches there.
  const h = facingEnds(20);
  h.run('selectTool({piece: {piece: "straight", pieceName: "Straight rail", entry: 0, exit: 1, label: "ahead"}})');
  const ends = [];
  for (const scale of [1.6, 0.4]) {
    const clicks = facingClicks(h, scale), [left, right] = h.run("openEndScreenPos()");
    assert.ok(left.tipX > right.x && right.tipX < left.x);  // each arrow runs over the other dot
    for (const [end, x, y] of clicks) {
      await h.run(`activateAt(${x}, ${y})`);
      ends.push(end);
    }
  }
  assert.deepEqual(json(h.calls), ends.map(at => ({path: "/api/attach", body: {piece: "straight", entry: 0, at}})));
});

test("a dot names its end within 22 px; past every dot's reach, the nearest arrow takes the click", async () => {
  // 21 px behind its dot, a click is the end's own, though the facing arrow lies nearer.
  // 23 px behind, out of both dots' reach, the nearest arrow decides: the facing one, its
  // head 7 px off zoomed in and 15 px zoomed out.
  const h = facingEnds(20);
  h.run('selectTool({piece: {piece: "straight", pieceName: "Straight rail", entry: 0, exit: 1, label: "ahead"}})');
  const ends = [];
  for (const scale of [1.6, 0.4]) {
    const [[left, lx, ly], , [right, rx, ry]] = facingClicks(h, scale);
    for (const [end, x, y] of [[left, lx - 21, ly], [right, rx + 21, ry],
      [right, lx - 23, ly], [left, rx + 23, ry]]) {
      await h.run(`activateAt(${x}, ${y})`);
      ends.push(end);
    }
  }
  // The nearest arrow, not the nearest dot. Zoomed in, a straight takes the right one's
  // place: its end stands 60 px on from the left end and 30 px up, its arrow slanting back
  // across the left arrow. A click 44 px out on the left arrow takes the left end, though
  // the slanting arrow passes 10 px off and its dot, 34 px off, is nearer than the left's.
  const slant = track([[37.5, 18.75, 0], [128, 109.25, 0]], "Slant");
  slant.ports = [{port: 0, open: true, sealed: false, x: 37.5, y: 18.75, deg: 225, name: "a"},
    {port: 1, open: false, sealed: false, x: 128, y: 109.25, deg: 45, name: "b"}];
  h.context.S.layout.placements[1] = slant;
  h.run("view = {x: 0, y: 0, scale: 1.6}");
  const [x, y] = h.run("worldToScreen(0, 0)");
  await h.run(`activateAt(${x + 44}, ${y})`);
  ends.push([0, 1]);
  assert.deepEqual(json(h.calls), ends.map(at => ({path: "/api/attach", body: {piece: "straight", entry: 0, at}})));
});

test("Close the loop picks the end whose dot is clicked, and at a dot two ends share, the arrow's", async () => {
  // Grown from on its dot or just behind it, each facing end is the one meant, and a close
  // pick there on the other end closes onto it, never onto the end grown from.
  const searches = [];
  const h = facingEnds(20, {startInteractiveSearch: async (grow, close) => { searches.push(json([grow, close])); }});
  const grown = [], pairs = [];
  for (const scale of [1.6, 0.4]) {
    const [left, leftBehind, right, rightBehind] = facingClicks(h, scale);
    for (const [[grow, gx, gy], [close, cx, cy]] of
      [[left, right], [leftBehind, rightBehind], [right, left], [rightBehind, leftBehind]]) {
      h.run('selectTool({pick: {stage: "grow", grow: null}})');
      await h.run(`activateAt(${gx}, ${gy})`);
      grown.push(json(h.run("pickMode.grow")));
      await h.run(`activateAt(${cx}, ${cy})`);
      pairs.push([grow, close]);
    }
  }
  assert.deepEqual(grown, pairs.map(([grow]) => grow));
  assert.deepEqual(searches, pairs);
  // Two ends that meet share one dot: 10 px out along either arrow, as near the dot for
  // both, the arrow clicked names the end to grow from.
  const met = facingEnds(0), byArrow = [];
  for (const scale of [1.6, 0.4]) {
    met.run(`view = {x: 0, y: 0, scale: ${scale}}`);
    const [x, y] = met.run("worldToScreen(0, 0)");
    for (const dx of [10, -10]) {
      met.run('selectTool({pick: {stage: "grow", grow: null}})');
      await met.run(`activateAt(${x + dx}, ${y})`);
      byArrow.push(json(met.run("pickMode.grow")));
    }
  }
  assert.deepEqual(byArrow, [[0, 1], [1, 0], [0, 1], [1, 0]]);
});

test("an end that meets its mate joins it on a click, though a piece is armed", async () => {
  // Two straights meet end to end unjoined, as a loop's last piece lands on its first:
  // a piece attached there would overlap the mate. The far end, meeting nothing, still
  // takes the armed piece.
  const first = track([[0, 0, 0], [128, 0, 0]], "First");
  first.ports = [{port: 0, open: false, sealed: false, x: 0, y: 0, deg: 180, name: "a"},
    {port: 1, open: true, sealed: false, x: 128, y: 0, deg: 0, name: "b"}];
  const last = track([[128, 0, 0], [256, 0, 0]], "Last");
  last.ports = [{port: 0, open: true, sealed: false, x: 128, y: 0, deg: 180, name: "a"},
    {port: 1, open: true, sealed: false, x: 256, y: 0, deg: 0, name: "b"}];
  const state = scene([first, last], 5);
  state.open_ends = [[0, 1], [1, 0], [1, 1]];
  state.matable = [[[0, 1], [1, 0]]];
  const h = harness({state, overrides: {worldToScreen: (x, y) => [x, y], redraw() {}}});
  h.run('selectTool({piece: {piece: "straight", pieceName: "Straight rail", entry: 0, exit: 1, label: "ahead"}})');
  await h.run("activateAt(128, 0)");
  await h.run("activateAt(256, 0)");
  assert.deepEqual(json(h.calls), [{path: "/api/join", body: {a: [0, 1], b: [1, 0]}},
    {path: "/api/attach", body: {piece: "straight", entry: 0, at: [1, 1]}}]);
});

test("cached world-space rails survive view changes, redraws coalesce into one frame", () => {
  let paints = 0;
  const h = harness({state: scene([track([[0, 0, 0], [100, 0, 0]])]), schedule: true,
    overrides: {paint: () => { paints++; }}});
  const first = h.context.drawingSegments(h.context.S.layout.placements);
  h.context.view = {x: 10, y: 10, scale: 2};
  assert.equal(h.context.drawingSegments(h.context.S.layout.placements), first);
  h.run("draw(); draw(); draw()"); assert.equal(h.frames.length, 1); assert.equal(paints, 0);
  h.frames.shift()(); assert.equal(paints, 1);
  h.run("draw()"); assert.equal(h.frames.length, 1);
});

test("100 hover events cause one hit-test at the final position per frame", () => {
  const calls=[];let paints=0;
  const h=harness({events:true,schedule:true,overrides:{paint:()=>paints++,placementAt:(x,y)=>{calls.push([x,y]);return 0;}}});
  for(let i=0;i<100;i++)h.el("canvas").listeners.pointermove({pointerId:1,pointerType:"mouse",clientX:i,clientY:2});
  assert.equal(calls.length,0);assert.equal(h.frames.length,1);h.frames.shift()();
  assert.deepEqual(calls,[[99,2]]);assert.equal(paints,1);
});

for(const action of ["leave","revision","replace","drag"]) test(`queued hover is dropped on ${action}`,()=>{
  let calls=0;
  const h=harness({events:true,schedule:true,overrides:{paint(){},placementAt:()=>{calls++;return 0;}}});
  h.el("canvas").listeners.pointermove({pointerId:1,pointerType:"pen",clientX:10,clientY:2});
  if(action === "leave")h.el("canvas").listeners.pointerleave();
  if(action === "revision")h.run("S.revision++");
  if(action === "replace")h.context.S={...h.context.S,layout:{...h.context.S.layout,placements:[]}};
  if(action === "drag")h.run("pointers.set(1,{x:10,y:2})");
  h.frames.shift()();assert.equal(calls,0);
});

test("hovering within the same piece does not repaint after coalesced picking", () => {
  let paints = 0;
  const h = harness({state: scene([track([[0, 0, 0], [200, 0, 0]])]), events: true,
    schedule: true, overrides: {paint: () => { paints++; }}});
  const move = (x, y) => h.el("canvas").listeners.pointermove(
    {pointerId: 7, pointerType: "mouse", clientX: x, clientY: y});
  const flush = () => { while (h.frames.length) h.frames.shift()(); };
  move(260, 250); flush();
  assert.equal(h.run("hoveredPiece"), 0); assert.equal(paints, 1);
  move(300, 252); flush();
  assert.equal(paints, 1);
  move(250, 480); flush();
  assert.equal(h.run("hoveredPiece"), null); assert.equal(paints, 2);
  move(260, 480); flush();
  assert.equal(paints, 2);
  h.run("draw()"); flush();
  assert.equal(paints, 3); // Non-hover redraws are never suppressed.
});

test("viewport culling submits only visible track and includes edge padding", () => {
  let fills=0,strokes=0;
  const h=harness({events:true,overrides:{worldToScreen:(x,y)=>[x,y]}});
  const placements=Array.from({length:1000},(_,i)=>track([[100+i*1000,100,0],[200+i*1000,100,0]]));
  h.context.painted=placements;
  h.context.record={beginPath(){},moveTo(){},lineTo(){},closePath(){},fill(){fills++;},stroke(){strokes++;}};
  h.run("ctx=record; drawLayout({placements:painted},false)");
  assert.equal(fills,1); assert.equal(strokes,1);
  assert.equal(h.context.screenBoundsVisible(-100,-100,-1,-1,3),true);
  assert.equal(h.context.screenBoundsVisible(-100,-100,-10,-10,3),false);
  assert.equal(h.context.screenBoundsVisible(NaN,0,1,1),true);
});

test("base raster builds once a frame repeats, on one reused surface, within its pixel cap", () => {
  const h=harness({events:true}); let direct=0,offscreen=0,blits=0,created=0;
  const originalCreate=h.context.document.createElement;
  h.context.document.createElement=tag=>tag==="canvas" ? (created++,{width:0,height:0,
    getContext:()=>({setTransform(){},clearRect(){},beginPath(){},moveTo(){},lineTo(){},closePath(){},
      fill(){offscreen++;},stroke(){}})}) : originalCreate(tag);
  const target={drawImage(){blits++;},beginPath(){},moveTo(){},lineTo(){},closePath(){},fill(){direct++;},stroke(){}};
  h.context.target=target; h.context.layout={placements:[track([[0,0,0],[100,0,0]])]};
  // A new view paints directly; its repeat builds the raster; later repeats only blit.
  h.run("ctx=target; canvas.width=500; canvas.height=500; drawBaseTrack(layout); drawBaseTrack(layout); drawBaseTrack(layout)");
  assert.deepEqual([direct,offscreen,blits,created],[1,1,2,1]);
  // Pan and zoom frames and new geometry paint directly and allocate nothing.
  h.run("for (let i=0;i<5;i++) { view.x++; drawBaseTrack(layout); }");
  h.run("layout={placements:[...layout.placements]}; drawBaseTrack(layout)");
  assert.deepEqual([direct,offscreen,blits,created],[7,1,2,1]);
  assert.equal(h.run("baseRaster"),null);
  // Once the view rests again, the same surface is re-rendered.
  h.context.devicePixelRatio=2; h.run("drawBaseTrack(layout); drawBaseTrack(layout)");
  assert.deepEqual([direct,offscreen,blits,created],[8,2,3,1]);
  h.run("canvas.width=4000;canvas.height=3000;drawBaseTrack(layout);drawBaseTrack(layout)");
  assert.equal(h.run("baseRaster"),null); assert.equal(h.run("rasterSurface"),null);
  assert.deepEqual([direct,created],[10,1]);
  assert.equal(h.run("ctx"),target);
});

test("base raster always restores the real canvas context if drawing throws", () => {
  const h=harness({events:true});
  const target={drawImage(){},beginPath(){},moveTo(){},lineTo(){},closePath(){},fill(){},stroke(){}};
  h.context.target=target;
  h.context.document.createElement=()=>({getContext:()=>({setTransform(){},beginPath(){throw new Error("paint error");}})});
  h.context.layout={placements:[track([[0,0,0],[100,0,0]])]};
  h.run("ctx=target;canvas.width=500;canvas.height=500;drawBaseTrack(layout)");
  assert.throws(()=>h.run("drawBaseTrack(layout)"),/paint error/);
  assert.equal(h.run("ctx"),target); assert.equal(h.run("baseRaster"),null);
});

test("the cached raster is blitted 1:1 in device pixels at a fractional ratio", () => {
  const h = harness({events: true}); const blits = [];
  h.context.document.createElement = () => ({width: 0, height: 0, getContext: () => ({
    setTransform() {}, clearRect() {}, beginPath() {}, moveTo() {}, lineTo() {}, closePath() {},
    fill() {}, stroke() {}})});
  h.context.target = {drawImage: (_surface, ...box) => blits.push(box), beginPath() {},
    moveTo() {}, lineTo() {}, closePath() {}, fill() {}, stroke() {}};
  h.context.layout = {placements: [track([[0, 0, 0], [100, 0, 0]])]};
  h.context.devicePixelRatio = 1.5;  // 333 CSS px: a 499-pixel store, 332.67 CSS px of it
  h.run("ctx = target; canvas.clientWidth = canvas.clientHeight = 333;" +
        "canvas.width = canvas.height = 499; drawBaseTrack(layout); drawBaseTrack(layout)");
  assert.deepEqual(blits, [[0, 0, 499 / 1.5, 499 / 1.5]]);
});
