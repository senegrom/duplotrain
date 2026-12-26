// What a run leaves in the folder for its results: the names, how many, and what the layouts are.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { COMMAND } from "./program.mjs";

const room = mkdtempSync(join(tmpdir(), "duplotrain-"));
after(() => rmSync(room, { recursive: true, force: true, maxRetries: 5 }));

function run(...args) {
  const [file, ...words] = COMMAND;
  const { error, status, stdout, stderr } = spawnSync(file, [...words, ...args], { cwd: room, encoding: "utf8", env: { ...process.env, COLUMNS: "200" } });
  if (error) throw error;
  return { code: status, out: stdout, err: stderr };
}

const numbered = count => Array.from({ length: count }, (_, i) => `loop_${String(i + 1).padStart(2, "0")}`).flatMap(name => [`${name}.json`, `${name}.png`]);
const layout = (folder, name) => JSON.parse(readFileSync(join(room, folder, name), "utf8"));

test("the best loops are saved with their numbers, and the files of an earlier run go", () => {
  const all = ["solve", "--curve", "12", "--straight", "6", "-o", "loops"];
  assert.equal(run(...all, "--top", "12").code, 0);
  assert.deepEqual(readdirSync(join(room, "loops")).sort(), numbered(12));
  assert.match(run("check", "loops/loop_12.json").out, /Fully closed: every connector is exactly mated\./);
  for (const mine of ["loop_1.json", "loop_x.json", "my loop.json"]) writeFileSync(join(room, "loops", mine), "{}");
  assert.equal(run(...all, "--top", "2").code, 0);
  assert.deepEqual(readdirSync(join(room, "loops")).sort(), [...numbered(2), "loop_1.json", "loop_x.json", "my loop.json"].sort());
});

test("a teardrop is saved with its stone, which clips onto a straight, and a loop without", () => {
  assert.equal(run("solve", "--curve", "12", "--switch", "1", "--straight", "3", "--min-pieces", "14", "--reversing", "-o", "drops", "--top", "99").code, 0);
  const saved = readdirSync(join(room, "drops")).filter(name => name.endsWith(".json")).map(name => layout("drops", name));
  const stoned = saved.filter(({ accessories }) => accessories.length > 0);
  assert.ok(stoned.length > 0 && stoned.length < saved.length);
  for (const { placements, accessories: [[piece, stone], ...more] } of stoned) assert.deepEqual([placements[piece].piece, stone, more], ["straight", "stone_direction", []]);
});

test("networks of just one size are found and saved", () => {
  const { code, out } = run("networks", "--buffer", "2", "--straight", "3", "--curve", "2", "--min-pieces", "5", "--max-pieces", "5", "-o", "nets");
  assert.equal(code, 0, out);
  const names = readdirSync(join(room, "nets")).filter(name => name.endsWith(".json"));
  assert.ok(names.length > 0);
  for (const name of names) assert.equal(layout("nets", name).placements.length, 5);
});

test("perfect track has as many stones as the sets have, and those that are added", () => {
  // A ring needs one stone, a line between two buffers one before each of them. Set 10874 has one.
  const stones = (folder, ...more) => {
    assert.equal(run("perfect", "--set", "10874", "--buffer", "2", "--max-pieces", "6", "-o", folder, "--top", "99", ...more).code, 0);
    const saved = readdirSync(join(room, folder)).filter(name => name.endsWith(".json")).map(name => layout(folder, name).accessories.length);
    return [...new Set(saved)].sort();
  };
  assert.deepEqual(stones("one"), [1]);
  assert.deepEqual(stones("two", "--stones", "1"), [1, 2]);
});

test("a forced loop is accepted with just its gap for play, and not with less", () => {
  // Twelve curves close by themselves; one straight more leaves a gap of its own length.
  assert.equal(run("solve", "--curve", "12", "--straight", "1", "--use-all", "--slop", "128", "-o", "forced", "--top", "1").code, 0);
  const just = run("check", "--slop", "128", "forced/loop_01.json"), less = run("check", "--slop", "127.9", "forced/loop_01.json");
  assert.match(just.out, /Forced fit: total planar gap 128 mm\.\nWithin requested slop budget 128 mm/);
  assert.equal(just.code, 0);
  assert.match(less.out, /Not accepted as closed within slop budget 127\.9 mm\./);
  assert.equal(less.code, 1);
});
