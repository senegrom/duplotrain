// How long the searches take on this machine:
//
//     node benchmarks/run.mjs [--repeats 3] [--program PATH] [PART OF A NAME]
//
// The editor's cases ask the engine of the page, the boxes ask the program (--program, or duplotrain in the repository's folder). Every line is one case
// in JSON: the times are medians, in milliseconds. The states searched and what was found are the same on every machine, and a test holds them.
import { spawnSync } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { parseArgs } from "node:util";
import harness from "../tests/web/engine-harness.cjs";

const ROOT = path.join(import.meta.dirname, "..");
const { values, positionals } = parseArgs({ allowPositionals: true, options: { repeats: { type: "string", default: "3" }, program: { type: "string" } } });
const repeats = Math.max(1, Number.parseInt(values.repeats, 10) || 1), part = positionals[0] ?? "";
const program = [values.program, path.join(ROOT, "duplotrain.exe"), path.join(ROOT, "duplotrain")].find(file => file && existsSync(file));
const module = harness.load(process.env.ENGINE ?? harness.ENGINE);
const fixture = name => JSON.parse(readFileSync(path.join(ROOT, "tests/fixtures", `${name}.json`), "utf8"));
const median = times => Number(times.sort((a, b) => a - b)[times.length >> 1].toFixed(2));

/** A session of the editor. */
class Editor {
  engine = harness.open(module);
  revision = 0;
  constructor(layout, more = {}) {
    const { snapshot } = this.state();
    this.ask("restore", { data: { ...snapshot, unlimited: true, ...more, layout: layout ?? snapshot.layout } });
  }
  ask(request, body = {}) {
    this.text = this.engine.ask(`/api/${request}`, JSON.stringify({ revision: this.revision, ...body }));
    const reply = JSON.parse(this.text);
    if (reply.__error !== undefined) throw new Error(`${request}: ${reply.__error}`);
    this.revision = (reply.state ?? reply).revision ?? this.revision;
    return reply;
  }
  state() { return this.ask("state"); }
  /** Lays pieces one after the other from a first one on. */
  chain(...pieces) {
    for (const piece of pieces) {
      const last = this.state().snapshot.layout.placements.length - 1;
      this.ask("attach", { piece, entry: 0, at: last < 0 ? null : [last, 1] });
    }
    return this.state().snapshot.layout;
  }
  search(options = {}) {
    let job = this.ask("search/start", { max_pieces: 26, max_results: 8, ...options });
    while (job.status === "running") job = this.ask("search/tick", { job_id: job.job_id });
    return job;
  }
}

/** `layout` with closed circles of twelve curves beside it, which are in the way of nothing. */
function withCircles(layout, count, x0, y0, apart, columns) {
  const circle = new Editor().chain(...Array(12).fill("curve"));
  const placements = [...layout.placements], links = [...layout.links];
  for (let i = 0; i < count; i++) {
    const offset = placements.length, [dx, dy] = [x0 + apart * (i % columns), y0 + apart * Math.floor(i / columns)];
    const moved = ([a, ...rest], by) => [`${Number(a) + by}`, ...rest];
    for (const { piece, frame } of circle.placements) placements.push({ piece, frame: { ...frame, x: moved(frame.x, dx), y: moved(frame.y, dy) } });
    for (const [a, p, b, q] of [...circle.links, [0, 0, 11, 1]]) links.push([a + offset, p, b + offset, q]);
  }
  return { ...layout, placements, links };
}

/** Runs `prepare` and then what it returns, which is timed. */
function timed(prepare) {
  const times = [];
  let result;
  for (let i = 0; i < repeats; i++) {
    const run = prepare(), begun = performance.now();
    result = run();
    times.push(performance.now() - begun);
  }
  return [result, median(times)];
}

const gap = fixture("bridge-gap"), cases = [];
const add = (name, run) => { if (name.includes(part)) cases.push([name, run]); };

function closing(name, layout, options, more) {
  add(name, () => {
    const [job, ms] = timed(() => { const editor = new Editor(layout(), more); return () => editor.search(options); });
    return { pieces: layout().placements.length, ms, states: job.searched, found: job.found, status: job.status };
  });
}
for (const [name, ...pieces] of [
  ["half a circle", ...Array(6).fill("curve")], ["two curves", "curve", "curve"], ["mixed", "straight", "straight", "curve", "curve", "curve", "curve"],
  ["half a bridge", ...Array(6).fill("curve"), "ramp"],
]) closing(`gap: ${name}`, () => new Editor().chain(...pieces));
for (const [stock, more] of [["finite", { unlimited: false }], ["unlimited", {}]]) {
  for (const [way, grow, close] of [["forward", 1, 0], ["back", 0, 1]]) {
    add(`gap: reported bridge, ${stock}, ${way}`, () => {
      const counts = {};
      for (const { piece } of gap.placements) counts[piece] = (counts[piece] ?? 0) + 1;
      for (const [piece, n] of Object.entries({ curve: 16, straight: 4, ramp: 2, span: 2 })) counts[piece] = (counts[piece] ?? 0) + n;
      const [job, ms] = timed(() => {
        const editor = new Editor(gap, { inventory: counts, ...more }), open = editor.state().open_ends;
        return () => editor.search({ grow: open[grow], close: open[close] });
      });
      return { pieces: gap.placements.length, ms, states: job.searched, found: job.found, status: job.status };
    });
  }
}
for (const circles of [10, 40]) closing(`gap: reported bridge beside ${circles} circles`, () => withCircles(gap, circles, 4000, 1500, 1024, 8));

for (const circles of [0, 38, 118]) {
  add(`check: closed bridge beside ${circles} circles`, () => {
    const layout = withCircles(fixture("bridge-completed"), circles, 5000, 0, 1200, 10);
    const [, ms] = timed(() => { const editor = new Editor(layout); editor.ask("check"); return () => editor.ask("check"); });
    const [text, state] = timed(() => { const editor = new Editor(layout); editor.state(); return () => { editor.state(); return editor.text; }; });
    return { pieces: layout.placements.length, ms, state_ms: state, bytes: Buffer.byteLength(text) };
  });
}
add("state: eight suggestions for the reported bridge", () => {
  const [text, ms] = timed(() => {
    const editor = new Editor(gap), job = editor.search();
    editor.ask("search/publish", { job_id: job.job_id });
    return () => { editor.state(); return editor.text; };
  });
  return { pieces: gap.placements.length, ms, bytes: Buffer.byteLength(text) };
});

for (const [name, ...options] of [
  ["12 curves, 6 straights, all loops", "--curve", 12, "--straight", 6, "--max-results", 1000],
  ["100 shortest teardrops", "--curve", 12, "--straight", 4, "--switch", 2, "--max-results", 100, "--reversing"],
  ["at most 14 pieces with a crossing", "--curve", 16, "--straight", 8, "--switch", 2, "--crossing", 1, "--max-pieces", 14, "--max-results", 100],
  ["steam train, bridge and track pack", "--set", 10874, "--set", 10872, "--set", 10882, "--no-reversing"],
  ["every piece, one switch", "--curve", 12, "--straight", 4, "--switch", 1, "--use-all"],
]) {
  if (!program) continue;
  add(`box: ${name}`, () => {
    const [told, ms] = timed(() => () => spawnSync(program, ["solve", ...options.map(String)], { encoding: "utf8", env: { ...process.env, COLUMNS: "200" } }));
    const seen = told.stdout.match(/^(\d+) distinct loop\(s\) found \(([\d,]+) states/m);
    if (!seen) throw new Error(told.stdout + told.stderr);
    return { ms, states: Number(seen[2].replaceAll(",", "")), found: Number(seen[1]) };
  });
}

console.log(JSON.stringify({ repeats, node: process.version, program: program ? path.basename(program) : null }));
for (const [name, run] of cases) console.log(JSON.stringify({ case: name, ...run() }));
