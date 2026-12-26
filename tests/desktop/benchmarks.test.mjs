// The boxes that docs/performance.md measures: the program goes to as many places as it says, and finds as many loops.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { COMMAND } from "./program.mjs";

test("the loops of a box take as many places as they did", () => {
  const script = fileURLToPath(new URL("../../benchmarks/run.mjs", import.meta.url));
  const run = spawnSync(process.execPath, [script, "--repeats", "1", "--program", COMMAND[0], "box:"], { encoding: "utf8" });
  assert.equal(run.status, 0, run.stderr);
  const [, ...rows] = run.stdout.trim().split("\n").map(line => JSON.parse(line));
  assert.deepEqual(rows.map(({ case: name, states, found }) => [name, states, found]), [
    ["box: 12 curves, 6 straights, all loops", 3373, 18],
    ["box: 100 shortest teardrops", 8560, 113],
    ["box: at most 14 pieces with a crossing", 2948, 100],
    ["box: steam train, bridge and track pack", 2694, 25],
    ["box: every piece, one switch", 11488, 0],
  ]);
});
