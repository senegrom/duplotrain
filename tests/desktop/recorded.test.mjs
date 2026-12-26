// Odd and damaged requests, answered as the Python server answered them that the program replaced (recorded on 25 December 2026).
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { after, before, test } from "node:test";
import { gunzipSync } from "node:zlib";
import { FILES, content } from "../../scripts/build-page.mjs";
import { answersIn, open, start } from "./program.mjs";

let program;
before(async () => { program = await start(); });
after(() => program.stop());

// Rows of [request, answers], in letters of one byte. An answer is [status, type, Connection, body], or text if it has no head.
const ROWS = JSON.parse(gunzipSync(readFileSync(new URL("../data/desktop-requests.json.gz", import.meta.url))));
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
  if (!line.answer.toString("latin1", 0, 9).startsWith("HTTP/1.1 ")) return line.answer.length ? [line.answer.toString("latin1")] : [];
  return answersIn(line.answer, request.split(" ", 1)[0]).map(told);
}

test("the server says what it has always said", async () => {
  assert.ok(ROWS.length > 400);
  const { port } = program;
  for (let i = 0; i < ROWS.length; i += 20)
    await Promise.all(ROWS.slice(i, i + 20).map(async ([request, answers]) => {
      const got = await ask(request.replaceAll("{p}", port));
      assert.deepEqual(JSON.parse(JSON.stringify(got).replaceAll(String(port), "{p}")), answers, JSON.stringify(request));
    }));
});
