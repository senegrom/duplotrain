// The editor's requests, asked over HTTP as its page asks them.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { afterEach, beforeEach, test } from "node:test";
import { editor, once, request, start, state } from "./program.mjs";

let program, call;
beforeEach(async () => { program = await start(); call = editor(program.port); });
afterEach(() => program.stop());

/** The reply to a request that must be answered. */
async function ok(path, body) {
  const [status, reply] = await call(path, body);
  assert.equal(status, 200, reply.error);
  return reply;
}
/** Asks for something that must be refused, and changes nothing. Gives the words. */
async function no(path, body) {
  const old = await state(program.port), [status, reply] = await call(path, body);
  assert.equal(status, 409);
  assert.equal(reply.code, undefined);
  assert.equal(await state(program.port), old);
  return reply.error;
}
const attach = (piece, at = null, entry = 0) => ok("/api/attach", { piece, entry, at });
const last = reply => reply.open_ends.at(-1);
async function chain(...pieces) {
  let reply = await attach(pieces[0]);
  for (const piece of pieces.slice(1)) reply = await attach(piece, last(reply));
  return reply;
}
const names = reply => reply.snapshot.layout.placements.map(placement => placement.piece);

test("the palette tells what a button does", async () => {
  const { layout, palette } = await ok("/api/state");
  assert.deepEqual(layout.placements, []);
  // Parts of a bridge name the only ends they join; ordinary track says nothing.
  const takes = id => palette.find(piece => piece.id === id).variants.map(variant => [variant.label, variant.takes]);
  assert.deepEqual(takes("curve").sort(), [["turn left", undefined], ["turn right", undefined]]);
  assert.deepEqual(takes("ramp"), [["↑ climb 58mm", undefined], ["↓ descend 58mm", ["arch_foot"]]]);
  assert.deepEqual(takes("span"), [["↑ climb 19mm", ["ramp_top"]], ["↓ descend 19mm", undefined]]);
  // What no drawing shows, only where it holds: a road plate is longer than its joints, and some pieces hold no train.
  const traits = ({ plate, drivable }) => JSON.stringify({ plate, drivable });
  assert.deepEqual(Object.fromEntries(palette.map(piece => [piece.id, traits(piece)]).filter(([, text]) => text !== "{}")),
    { level_crossing: '{"plate":true}', buffer: '{"drivable":false}', offramp: '{"drivable":false}' });
  const ramp = await attach("ramp");
  assert.deepEqual(ramp.layout.placements[0].ports.map(end => end.kind), [undefined, "ramp_top"]);
  await attach("level_crossing", [0, 0]);
  const { placements } = (await attach("buffer", [1, 1])).layout;
  assert.deepEqual(placements.map(traits), ["{}", '{"plate":true}', '{"drivable":false}']);
  assert.deepEqual(placements.map(placement => placement.overhang), [undefined, 16, undefined]);
});

test("pieces are placed, taken back and cleared away", async () => {
  const first = await attach("curve");
  assert.deepEqual([first.layout.placements.length, first.open_ends.length], [1, 2]);
  assert.equal((await attach("straight", last(first))).layout.placements.length, 2);
  assert.equal((await ok("/api/undo")).layout.placements.length, 1);
  assert.deepEqual((await ok("/api/clear")).layout.placements, []);
});

test("nobody can place what is not in the box", async () => {
  await ok("/api/inventory", { counts: { switch: 1 } });
  const reply = await attach("switch");
  assert.match(await no("/api/attach", { piece: "switch", entry: 0, at: last(reply) }), /no 'switch' left/);
});

test("half a circle is closed", async () => {
  await chain(...Array(6).fill("curve"));
  let job = await ok("/api/search/start", { slop: 0, max_results: 8 });
  for (let i = 0; job.status === "running" && i < 5000; i++) job = await ok("/api/search/tick", { job_id: job.job_id });
  const { search_job } = await ok("/api/search/publish", { job_id: job.job_id });
  const exact = search_job.candidates.filter(candidate => candidate.exact);
  assert.ok(search_job.found >= 1);
  assert.deepEqual(exact[0].added, { curve: 6 });
  const { layout } = await ok("/api/apply", { index: exact[0].index });
  assert.deepEqual([layout.closed, layout.placements.length], [true, 12]);
  assert.equal((await call("/api/search/tick", { job_id: job.job_id, revision: 0 }))[1].code, "stale_revision");
});

test("ends that meet are joined", async () => {
  const [[a, b]] = (await chain(...Array(12).fill("curve"))).matable;
  assert.equal((await ok("/api/join", { a, b })).layout.closed, true);
});

test("what is exported can be imported", async () => {
  const saved = (await attach("curve")).snapshot.layout;
  assert.equal(saved.format, "duplotrain-layout/1");
  await ok("/api/clear");
  assert.deepEqual((await ok("/api/import", { data: saved })).snapshot.layout, saved);
});

test("a set adds to the box", async () => {
  const old = await ok("/api/state"), box = old.sets.find(set => set.code === "10882"), now = await ok("/api/add_set", { code: "10882" });
  assert.ok(Object.keys(box.pieces).length > 1);
  for (const [kind, counts] of [["inventory", box.pieces], ["stones", box.stones]])
    for (const [id, count] of Object.entries(counts)) assert.equal(now[kind].owned[id], (old[kind].owned[id] ?? 0) + count, id);
  assert.match(await no("/api/add_set", { code: "1234" }), /unknown set/);
});

test("action stones clip onto straights, one place each", async () => {
  await attach("straight");
  const stone = (placement, id, more) => ({ placement, id, ...more }), marks = reply => reply.layout.placements[0].stone_marks;
  assert.deepEqual(marks(await ok("/api/stone", stone(0, "stone_direction"))), [{ id: "stone_direction", at: null }]);
  assert.deepEqual(marks(await ok("/api/stone", stone(0, "stone_direction"))), []);
  await attach("curve", [0, 1]);
  assert.match(await no("/api/stone", stone(1, "stone_stop")), /clip onto straights/);
  // Where a stone cannot go is said before how many are left.
  assert.equal((await ok("/api/stone", stone(0, "stone_stop"))).stones.remaining.stone_stop, 0);
  assert.match(await no("/api/stone", stone(1, "stone_stop")), /clip onto straights/);
  assert.match(await no("/api/stone", stone(0, "stone_stop", { at_port: 0 })), /no 'stone_stop' left/);
});

test("a stone is taken from the place that was chosen", async () => {
  await ok("/api/unlimited", { on: true });
  await attach("straight");
  for (const at_port of [null, 0, 1]) await ok("/api/stone", { placement: 0, id: "stone_lights", at_port });
  for (const at_port of [null, 0, 1]) {
    const reply = await ok("/api/stone", { placement: 0, id: "stone_lights", at_port, remove: true });
    assert.deepEqual(reply.layout.placements[0].stone_marks.map(mark => mark.at), [null, 0, 1].filter(at => at !== at_port));
    await ok("/api/undo");
  }
});

test("a buffer is a button in the palette, and its face takes no track", async () => {
  const [variant] = (await ok("/api/state")).palette.find(piece => piece.id === "buffer").variants;
  assert.equal(variant.label, "cap the end");
  const reply = await attach("buffer", last(await attach("straight")), variant.entry);
  assert.deepEqual(names(reply), ["straight", "buffer"]);
  assert.ok(reply.layout.placements[1].ports.some(end => end.sealed));
  assert.ok(!reply.open_ends.some(([piece, end]) => piece === 1 && end === 1));
  assert.match(await no("/api/attach", { piece: "straight", entry: 0, at: [1, 1] }), /sealed/);
});

test("a piece that goes gives its number to the next, stones stay where they are", async () => {
  await chain("straight", "curve", "curve");
  await ok("/api/stone", { placement: 0, id: "stone_stop" });
  const reply = await ok("/api/remove", { placement: 1 });
  assert.deepEqual(names(reply), ["straight", "curve"]);
  assert.deepEqual(reply.layout.placements[0].stone_marks.map(mark => mark.id), ["stone_stop"]);
  assert.equal(reply.open_ends.length, 4);
  assert.equal(await no("/api/remove", { placement: 7 }), "no placement 7");
});

test("what cannot be done is refused in words", async () => {
  assert.equal(await no("/api/attach", { piece: "warp_gate", entry: 0, at: null }), "unknown piece 'warp_gate'");
  assert.match(await no("/api/apply", { index: 3 }), /solve again/);
  assert.match(await no("/api/attach", { piece: "straight", entry: -1, at: null }), /port/);
  assert.equal(await no("/api/inventory", []), "request body must be a JSON object");
  assert.equal(await no("/api/attach", {}), "'piece'");
  assert.equal(await no("/api/nowhere–🚂", {}), "no route /api/nowhere%E2%80%93%F0%9F%9A%82");
  const saved = (await attach("straight")).snapshot.layout;
  for (const number of ["1e999999999", "1/0"]) {
    saved.placements[0].frame.x[0] = number;
    assert.match(await no("/api/import", { data: saved }), /frame coefficient/);
  }
});

test("without limits the box never runs empty", async () => {
  await attach("crossing");
  assert.match(await no("/api/attach", { piece: "crossing", entry: 0, at: [0, 1] }), /no 'crossing' left/);
  const { inventory } = await ok("/api/unlimited", { on: true });
  assert.ok(inventory.unlimited && inventory.remaining.crossing > 1);
  assert.equal((await attach("crossing", [0, 1])).layout.placements.length, 2);
  const back = (await ok("/api/unlimited", { on: false })).inventory;
  assert.deepEqual([back.unlimited, back.remaining.crossing], [false, 0]);
});

test("a project opens with its settings, and that can be undone", async () => {
  const session = (await attach("curve")).snapshot;
  await ok("/api/clear");
  const preferences = { view: { x: 14, y: -30, scale: 1.5 }, search: { max_pieces: 52, slop: 1, reversing: true } };
  const reply = await ok("/api/project/open", { data: { format: "duplotrain-project/1", name: "Bridge", session, preferences } });
  assert.equal(reply.project.name, "Bridge");
  assert.deepEqual([reply.project.preferences.view, reply.snapshot], [preferences.view, session]);
  assert.deepEqual((await ok("/api/undo")).layout.placements, []);
  assert.deepEqual((await ok("/api/redo")).snapshot, session);
});

test("a train drives with the switches as they are set, and every train is tried", async () => {
  const [choice] = (await attach("switch")).train_switches, old = await state(program.port);
  assert.deepEqual(choice.options.map(option => option.port), [1, 2]);
  const trip = await ok("/api/drive", { start: [0, 0], switch_states: { 0: 2 } });
  assert.deepEqual([trip.steps, trip.terminal.at_port], [[[0, 0, 2]], 2]);
  const { job_id } = await ok("/api/routes/start"), all = await ok("/api/routes/tick", { job_id });
  assert.ok(all.complete && all.classification !== null);
  assert.equal(await state(program.port), old);
});

test("a tab that is behind cannot remove the wrong piece", async () => {
  const { revision } = await chain("straight", "curve", "switch");
  await ok("/api/remove", { placement: 0, revision });
  const [status, reply] = await call("/api/remove", { placement: 1, revision });
  assert.deepEqual([status, reply.code, names(reply.state)], [409, "stale_revision", ["curve", "switch"]]);
  assert.deepEqual(names(await ok("/api/remove", { placement: 0, revision: reply.state.revision })), ["switch"]);
});

test("of two that change the same state one wins", async () => {
  const { revision } = await chain("straight", "curve", "switch");
  const replies = await Promise.all(Array.from({ length: 8 }, () => call("/api/remove", { placement: 0, revision })));
  assert.deepEqual(replies.map(([status]) => status).sort(), [200, ...Array(7).fill(409)]);
  assert.deepEqual(names(await ok("/api/state")), ["curve", "switch"]);
});

test("a server that has started anew does not take the old one's word", async t => {
  const { instance: old } = await ok("/api/state"), second = await start(), ask = editor(second.port);
  t.after(() => second.stop());
  const { instance, revision } = (await ask("/api/attach", { piece: "straight", entry: 0, at: null }))[1];
  assert.match(instance, /^[0-9a-f]{16}$/);
  assert.notEqual(instance, old);
  const [status, reply] = await ask("/api/remove", { placement: 0, revision, instance: old });
  assert.deepEqual([status, reply.code, reply.state.instance], [409, "stale_revision", instance]);
  assert.equal((await ask("/api/remove", { placement: 0, revision, instance }))[0], 200);
});

test("answers are JSON without blanks, in ASCII", async () => {
  const words = request(program.port, "POST", "/api/attach", { body: Buffer.from('{"revision":0,"piece":"not a piece – 🚂","entry":0}').toString("latin1") });
  for (const text of [request(program.port, "POST", "/api/state"), request(program.port, "GET", "/missing\xe9"), words]) {
    const { body } = await once(program.port, text), raw = body.toString("latin1");
    assert.match(raw, /^[ -~]*$/);
    // Numbers are left as they stand: JavaScript would write 0.0 as 0.
    assert.equal(raw.replace(/"(?:[^"\\]|\\.)*"/g, '""').includes(" "), false);
  }
  assert.equal((await once(program.port, words)).json.error, "unknown piece 'not a piece – 🚂'");
});

test("a real project of some size opens", async () => {
  const data = JSON.parse(readFileSync(new URL("../fixtures/bridge-completed.json", import.meta.url), "utf8"));
  await ok("/api/unlimited", { on: true });
  const reply = await ok("/api/import", { data });
  assert.equal(reply.layout.placements.length, data.placements.length);
  const report = await ok("/api/check");
  assert.deepEqual([report.overlap_check_complete, report.overlaps], [true, []]);
});
