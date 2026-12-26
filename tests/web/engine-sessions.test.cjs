"use strict";
// The engine gives every recorded request the recorded answer, to the last byte (see engine-harness.cjs).
const {test} = require("node:test");
const assert = require("node:assert/strict");
const {ENGINE, difference, load, read} = require("./engine-harness.cjs");

test("every recorded session gets the recorded answers", () => {
  const engine = load(ENGINE), sessions = read(), wrong = [];
  for (const session of sessions) {
    let found;
    try { found = difference(engine, session); } catch (error) { found = {step: "?", wanted: "an answer", text: error.message}; }
    if (!found) continue;
    const asked = session.steps[found.step]?.slice(0, 2).join(" ").slice(0, 300) ?? "";
    wrong.push(`${session.test}, step ${found.step}: ${asked}\n  wanted ${found.wanted}\n  got    ${found.text.slice(0, 300)}`);
  }
  assert.ok(sessions.length > 1000);
  assert.equal(wrong.length, 0, `${wrong.length} of ${sessions.length} sessions differ:\n${wrong.slice(0, 5).join("\n")}\n(node tests/web/engine-harness.cjs OLD.wasm shows both answers)`);
});
