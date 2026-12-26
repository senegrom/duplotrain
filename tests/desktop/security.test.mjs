// What the editor's server refuses, over real sockets, without trusting what browsers do.
import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import { editor, once, request, start, state } from "./program.mjs";

let program, port;
before(async () => {
  program = await start();
  port = program.port;
  await editor(port)("/api/attach", { piece: "straight", entry: 0, at: null });
});
after(() => program.stop());

/** Asks at the editor's present revision, so that nothing but the refusal keeps the straight from going. */
async function refused(status, { method = "POST", path = "/api/clear", fields, body, half, version } = {}) {
  const old = await state(port), { revision } = JSON.parse(old);
  body ??= JSON.stringify({ revision });
  const lines = fields?.map(line => line.replaceAll("{port}", port)) ?? [`Host: 127.0.0.1:${port}`, "Content-Type: application/json"];
  if (!lines.some(line => /^content-length:/i.test(line))) lines.push(`Content-Length: ${Buffer.byteLength(body, "latin1")}`);
  const answer = await once(port, request(port, method, path, { fields: lines, body, bare: true, version }), { half });
  assert.equal(answer.status, status);
  assert.equal(answer.count, 1);
  assert.equal(typeof answer.json.error, "string");
  assert.equal(answer.headers.connection, "close");
  assert.ok(!("access-control-allow-origin" in answer.headers));
  assert.equal(await state(port), old);
  return answer.json.error;
}
const JSON_TYPE = "Content-Type: application/json", HOST = "Host: 127.0.0.1:{port}";

for (const origin of ["https://attacker.invalid", "null", "http://127.0.0.1:1", "https://127.0.0.1:{port}", "http://localhost:{port}",
  "http://127.0.0.1:{port}.attacker.invalid", "http://127.0.0.1:{port}/", "http://127.0.0.1:{port} https://attacker.invalid"])
  test(`a foreign or malformed origin cannot clear: ${origin}`, async () => {
    assert.equal(await refused(403, { fields: [HOST, JSON_TYPE, `Origin: ${origin}`] }), "cross-origin editor request forbidden");
  });

for (const type of [null, "text/plain", "application/x-www-form-urlencoded", "multipart/form-data", "application/jsonp", "text/plain; application/json", ""])
  for (const body of [undefined, ""])
    test(`a simple or missing content type cannot clear: ${type}, ${body ?? "with a body"}`, async () => {
      assert.equal(await refused(415, { body, fields: [HOST, ...(type === null ? [] : [`Content-Type: ${type}`])] }), "editor requests require application/json");
    });

for (const host of [null, "attacker.invalid:{port}", "127.0.0.1.attacker.invalid:{port}", "127.0.0.1:1", "127.0.0.1", "127.1:{port}", "2130706433:{port}",
  "localhost.attacker.invalid:{port}", "attacker@127.0.0.1:{port}", "127.0.0.1:{port}/", "[::1]:{port}"])
  for (const [method, path] of [["GET", "/"], ["POST", "/api/clear"]])
    test(`another host's name does not lead here: ${method} with ${host}`, async () => {
      // Forwarded names are no way around the check either.
      const fields = [JSON_TYPE, ...(host === null ? [] : [`Host: ${host}`]), "X-Forwarded-Host: 127.0.0.1:{port}"];
      assert.equal(await refused(403, { method, path, fields }), "invalid local editor host");
    });

for (const [line, status] of [[HOST, 403], ["Origin: http://127.0.0.1:{port}", 403], [JSON_TYPE, 415], ["Content-Length: 2", 409], ["Sec-Fetch-Site: same-origin", 403]])
  test(`a field that decides must not come twice: ${line}`, () => refused(status, {
    body: "{}", fields: [HOST, JSON_TYPE, "Origin: http://127.0.0.1:{port}", "Content-Length: 2", "Sec-Fetch-Site: same-origin", line],
  }));

for (const site of ["cross-site", "same-site", "invalid"])
  test(`what a browser says of the site is checked without an origin: ${site}`, async () => {
    assert.equal(await refused(403, { fields: [HOST, JSON_TYPE, `Sec-Fetch-Site: ${site}`] }), "cross-site editor request forbidden");
  });

for (const host of ["127.0.0.1", "localhost"])
  for (const browser of [false, true])
    test(`the page itself and other programs on this computer work: ${host}, ${browser ? "browser" : "program"}`, async () => {
      const { revision } = JSON.parse(await state(port)), body = JSON.stringify({ revision });
      const fields = [`Host: ${host}:${port}`, "Content-Type: application/json; charset=utf-8", `Content-Length: ${body.length}`,
        ...(browser ? [`Origin: http://${host}:${port}`, "Sec-Fetch-Site: same-origin"] : [])];
      const answer = await once(port, request(port, "POST", "/api/clear", { fields, body, bare: true }));
      assert.equal(answer.status, 200);
      assert.deepEqual(answer.json.layout.placements, []);
      const [status] = await editor(port)("/api/attach", { piece: "straight", entry: 0, at: null, revision: answer.json.revision });
      assert.equal(status, 200);
    });

for (const path of ["clear", "undo", "inventory", "import", "restore", "attach", "remove", "search/start", "apply", "stone", "join", "unlimited", "add_set", "redo",
  "project/open", "check", "drive", "routes/start"])
  test(`the guard stands before every request: /api/${path}`, () => refused(403, { path: `/api/${path}`, fields: [HOST, JSON_TYPE, "Origin: https://attacker.invalid"] }));

for (const length of ["-1", "+2", "two", "2, 2", "2097153", "9".repeat(20)])
  test(`a wrong length changes nothing: ${length}`, async () => {
    const error = await refused(409, { body: "{}", fields: [HOST, JSON_TYPE, `Content-Length: ${length}`] });
    assert.equal(error, length === "2097153" ? "request body larger than 2 MB" : "invalid request length");
  });

test("a body that ends early changes nothing", async () => {
  assert.equal(await refused(409, { half: true, body: "{}", fields: [HOST, JSON_TYPE, "Content-Length: 100"] }), "incomplete request body");
});

test("a body in chunks is not taken for an empty one", async () => {
  assert.equal(await refused(409, { fields: [HOST, JSON_TYPE, "Transfer-Encoding: chunked"] }), "unsupported or ambiguous request framing");
});

for (const [body, error] of [
  ["not json", "Expecting value: line 1 column 1 (char 0)"],
  ["\xff", "'utf-8' codec can't decode byte 0xff in position 0: invalid start byte"],
  ['{"a": "\xe2\x82"}', "'utf-8' codec can't decode bytes in position 7-8: invalid continuation byte"],
  ['{"a": "\xf0\x9f\x9a', "'utf-8' codec can't decode bytes in position 7-9: unexpected end of data"],
  ["[".repeat(2000) + "]".repeat(2000), "JSON nested more than 64 levels deep"],
  ["[]", "request body must be a JSON object"],
])
  test(`a body that is no JSON is refused: ${JSON.stringify(body.slice(0, 20))}`, async () => { assert.equal(await refused(409, { body }), error); });

test("deep nesting is refused before it is read, brackets in strings are none", async () => {
  const deep = `{"data":{"format":"duplotrain-layout/1","placements":[],"x":${"[".repeat(6000)}${"]".repeat(6000)}},"revision":0}`;
  assert.equal(await refused(409, { path: "/api/import", body: deep }), "JSON nested more than 64 levels deep");
  const { revision } = JSON.parse(await state(port));
  const answer = await once(port, request(port, "POST", "/api/undo", { body: JSON.stringify({ name: "[".repeat(500), revision: revision + 1 }) }));
  assert.equal(answer.json.code, "stale_revision");  // it was read
});

test("quotes that never end are read once", async () => {
  const begun = performance.now();
  await refused(409, { body: '{"name": "' + '\\"'.repeat(32000) });
  assert.ok(performance.now() - begun < 5000);
});

test("nobody gets leave to ask from another site", async () => {
  assert.equal(await refused(403, { method: "OPTIONS" }), "cross-origin editor access is not enabled");
});

test("a request to read cannot change anything", async () => { assert.equal(await refused(404, { method: "GET" }), "no route /api/clear"); });

const RULES = {
  "x-content-type-options": "nosniff", "x-frame-options": "DENY", "content-security-policy": "frame-ancestors 'none'",
  "cross-origin-resource-policy": "same-origin", "cache-control": "no-store",
};
/** Every answer says these, and when it was given. */
function assertRules({ headers }) {
  for (const [name, value] of Object.entries(RULES)) assert.equal(headers[name], value, name);
  assert.ok(!("access-control-allow-origin" in headers));
  assert.match(headers.date, /^(Mon|Tue|Wed|Thu|Fri|Sat|Sun), \d\d (Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec) \d{4} \d\d:\d\d:\d\d GMT$/);
  assert.ok(Math.abs(Date.parse(headers.date) - Date.now()) < 60000);
}

test("answers cannot be framed, kept or taken for something else", async () => {
  for (const [method, path] of [["GET", "/"], ["GET", "/editor.js"], ["GET", "/nowhere"], ["POST", "/api/state"], ["POST", "/api/nowhere"]])
    assertRules(await once(port, request(port, method, path)));
});

for (const [name, lines, status, reason, explanation] of [
  ["a method there is not", ["HEAD / HTTP/1.1"], 501, "Unsupported method ('HEAD')", null],
  ["a word that is no method", ["B<&'D / HTTP/1.1"], 501, 'Unsupported method ("B<&\'D")', "Server does not support this operation"],
  ["too many fields", ["GET / HTTP/1.1", ...Array.from({ length: 101 }, (_, i) => `X-${i}: y`)], 431, "Too many headers", "got more than 100 headers"],
  ["a field too long", ["GET / HTTP/1.1", `X: ${"y".repeat(65536)}`], 431, "Line too long", "got more than 65536 bytes when reading header line"],
  ["an address too long", [`GET /${"a".repeat(65536)} HTTP/1.1`], 414, "URI Too Long", "URI is too long"],
  ["a first line of four words", ["GET / and HTTP/1.1"], 400, "Bad request syntax ('GET / and HTTP/1.1')", "Bad request syntax or unsupported method"],
])
  test(`the server's own pages keep the same rules: ${name}`, async () => {
    const answer = await once(port, [...lines, "Host: x", "", ""].join("\r\n"));
    assert.equal(answer.status, status);
    assert.equal(answer.reason, reason);
    assertRules(answer);
    assert.equal(answer.headers["content-type"], "text/html;charset=utf-8");
    assert.equal(answer.headers.connection, "close");
    if (explanation === null) return;
    const text = reason.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;");
    assert.ok(answer.body.includes(`<p>Error code: ${status}</p>\n        <p>Message: ${text}.</p>\n        <p>Error code explanation: ${status} - ${explanation}.</p>`));
  });

test("a request older than HTTP/1.0 is answered without a head, and names no host", async () => {
  for (const line of ["GET /", "GET / HTTP/0.9\r\nHost: 127.0.0.1:" + port])
    assert.equal((await once(port, `${line}\r\n\r\n`)).whole.toString(), '{"error":"invalid local editor host"}');
  for (const [line, text] of [["POST /", "Bad HTTP/0.9 request type ('POST')"], ["GET / HTTP/x", "Bad request version ('HTTP/x')"], ["GET / HTTP/2.0", "Invalid HTTP version (2.0)"]])
    assert.ok((await once(port, `${line}\r\n\r\n`)).whole.toString().startsWith("<!DOCTYPE HTML>") && (await once(port, `${line}\r\n\r\n`)).whole.includes(`<p>Message: ${text}.</p>`));
});
