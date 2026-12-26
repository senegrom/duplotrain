// The searches that docs/performance.md measures go to as many places as it says, and find what they found. How long they take is not looked at.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

/** What the benchmarks say of the cases whose names have `part` in them, without their times. */
function told(part) {
  const run = spawnSync(process.execPath, [fileURLToPath(new URL("../../benchmarks/run.mjs", import.meta.url)), "--repeats", "1", part], { encoding: "utf8" });
  assert.equal(run.status, 0, run.stderr);
  const [, ...rows] = run.stdout.trim().split("\n").map(line => JSON.parse(line));
  return rows.map(({ ms, state_ms, ...row }) => {
    assert.ok(ms >= 0);
    return row;
  });
}

test("closing a gap takes as many places as it did", () => {
  const eight = { found: 8, status: "results_ready" };
  assert.deepEqual(told("gap:"), [
    { case: "gap: half a circle", pieces: 6, states: 0, ...eight },
    { case: "gap: two curves", pieces: 2, states: 133, ...eight },
    { case: "gap: mixed", pieces: 6, states: 138, ...eight },
    { case: "gap: half a bridge", pieces: 7, states: 0, ...eight },
    { case: "gap: reported bridge, finite, forward", pieces: 59, states: 1788, ...eight },
    { case: "gap: reported bridge, finite, back", pieces: 59, states: 764, ...eight },
    { case: "gap: reported bridge, unlimited, forward", pieces: 59, states: 1948, ...eight },
    { case: "gap: reported bridge, unlimited, back", pieces: 59, states: 924, ...eight },
    { case: "gap: reported bridge beside 10 circles", pieces: 179, states: 1948, ...eight },
    { case: "gap: reported bridge beside 40 circles", pieces: 539, states: 1948, ...eight },
  ]);
});

test("checks and states of large layouts have the size that they had", () => {
  assert.deepEqual([...told("check:"), ...told("state:")], [
    { case: "check: closed bridge beside 0 circles", pieces: 83, bytes: 68626 },
    { case: "check: closed bridge beside 38 circles", pieces: 539, bytes: 407717 },
    { case: "check: closed bridge beside 118 circles", pieces: 1499, bytes: 1136722 },
    { case: "state: eight suggestions for the reported bridge", pieces: 59, bytes: 126375 },
  ]);
});
