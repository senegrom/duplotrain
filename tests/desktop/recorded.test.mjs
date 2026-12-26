// Odd requests, answered as the Python server answered them that this program has replaced (recorded on 26 December 2026).
// Where an answer is another one now, all present ones are left in tests/data/desktop-requests.json.gz.new. After a change that was meant
// that file takes the place of the old one; a new question is a row [request, []].
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { after, before, test } from "node:test";
import { gunzipSync, gzipSync } from "node:zlib";
import { FILES, content } from "../../scripts/build-page.mjs";
import { answersIn, open, start } from "./program.mjs";

let program;
before(async () => { program = await start(); });
after(() => program.stop());

// Rows of [request, answers], in letters of one byte. An answer is [status, type, Connection, body].
const DATA = new URL("../data/desktop-requests.json.gz", import.meta.url), ROWS = JSON.parse(gunzipSync(readFileSync(DATA)));
const RULES = ["no-store", "nosniff", "DENY", "frame-ancestors 'none'", "same-origin"];

/** An answer as it was recorded: STATE and FILE stand for what other tests look at. */
function told({ status, reason, headers, body }) {
  assert.deepEqual(["cache-control", "x-content-type-options", "x-frame-options", "content-security-policy", "cross-origin-resource-policy"].map(name => headers[name]), RULES);
  const file = body.length > 0 && FILES.find(name => content(name).equals(body));
  const text = body.toString("latin1").replace(/"state":\{"layout".*\}\}$/s, '"state":STATE}');
  return [`${status} ${reason}`, headers["content-type"] ?? "", headers.connection ?? "", file ? `FILE ${file}` : text.startsWith('{"layout":') ? "STATE" : text];
}

async function ask(request) {
  const line = await open(program.port);
  line.send(request);
  line.socket.end();
  assert.equal(await line.ended, "end");
  line.socket.destroy();
  return answersIn(line.answer).map(told);
}

test("the server says what it has always said", async () => {
  assert.ok(ROWS.length > 300);
  const { port } = program, present = [];
  for (let i = 0; i < ROWS.length; i += 20)
    present.push(...await Promise.all(ROWS.slice(i, i + 20).map(async ([request]) =>
      [request, JSON.parse(JSON.stringify(await ask(request.replaceAll("{p}", port))).replaceAll(port, "{p}"))])));
  const lines = present.map(row => JSON.stringify(row));
  if (lines.some((line, i) => line !== JSON.stringify(ROWS[i]))) writeFileSync(new URL("desktop-requests.json.gz.new", DATA), gzipSync(`[\n${lines.join(",\n")}\n]\n`, { level: 9 }));
  for (const [i, row] of ROWS.entries()) assert.deepEqual(present[i], row);
});
