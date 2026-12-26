// How long a connection lives, and that nobody waits for a slow client: neither the others nor the server itself.
import assert from "node:assert/strict";
import { once as happens } from "node:events";
import { after, before, describe, test } from "node:test";
import { answersIn, editor, once, open, pause, request, start, state } from "./program.mjs";

let program, port;
before(async () => { program = await start(); port = program.port; });
after(() => program.stop());

const KEEP = { fields: ["Connection: keep-alive"], body: "{}" };
const post = (path, more = KEEP) => request(port, "POST", path, more);

// ---- which connections stay ----

test("answered requests share a connection, and a refusal ends it", async () => {
  const line = await open(port), fields = ["Connection: TE, Keep-Alive"];
  const ask = async (path, body, count, more = []) => {
    line.send(post(path, { body: JSON.stringify(body), fields: [...fields, ...more] }));
    return (await line.answers(count))[count - 1];
  };
  const first = await ask("/api/state", {}, 1), { revision } = first.json;
  const attach = { piece: "straight", entry: 0, at: null };
  // An edit, one refused as stale but answered with the state, and another: all on this connection.
  const edit = await ask("/api/attach", { ...attach, revision }, 2), stale = await ask("/api/clear", { revision }, 3);
  const clear = await ask("/api/clear", { revision: revision + 1 }, 4);
  assert.deepEqual([first, edit, stale, clear].map(answer => [answer.status, answer.version, answer.headers.connection]),
    [[200, "HTTP/1.1", undefined], [200, "HTTP/1.1", undefined], [409, "HTTP/1.1", undefined], [200, "HTTP/1.1", undefined]]);
  assert.equal(stale.json.code, "stale_revision");
  assert.equal(stale.json.error, "The session changed in another tab, or this page is out of date. Your action was not applied. Review the refreshed layout and try again.");
  assert.equal(stale.json.state.layout.placements.length, 1);
  // A refusal says that it closes the connection, and does. It has undone nothing.
  const refusal = await ask("/api/undo", { revision: revision + 2 }, 5, ["Origin: https://attacker.invalid"]);
  assert.deepEqual([refusal.status, refusal.headers.connection], [403, "close"]);
  assert.equal(await line.ended, "end");
  line.socket.destroy();
  assert.deepEqual(JSON.parse(await state(port)).layout.placements, []);
});

for (const [name, first, fields, body = "{}"] of [
  ["one that does not ask", "POST /api/state HTTP/1.1", []],
  ["one that asks for something else", "POST /api/state HTTP/1.1", ["Connection: TE"]],
  ["one that cannot", "POST /api/state HTTP/1.0", []],
  ["one that cannot, whatever it asks for", "POST /api/state HTTP/1.0", ["Connection: keep-alive"]],
  ["one that asks to close", "POST /api/state HTTP/1.1", ["Connection: close"]],
  ["one that asks to close among other things", "POST /api/state HTTP/1.1", ["Connection: TE, close"]],
  ["one that asks for both", "POST /api/state HTTP/1.1", ["Connection: Keep-Alive ,CLOSE"]],
  ["one that asks for both on two lines", "POST /api/state HTTP/1.1", ["Connection: keep-alive", "Connection: close"]],
  ["one that is refused", "POST /api/nowhere HTTP/1.1", ["Connection: keep-alive"], '{"revision":0}'],
  ["one that gets the page", "GET / HTTP/1.1", ["Connection: keep-alive"]],
  ["one that gets a file", "GET /editor.js HTTP/1.1", ["Connection: keep-alive"]],
])
  test(`every other connection closes after its answer: ${name}`, async () => {
    const [method, path, version] = first.split(" ");
    const answer = await once(port, request(port, method, path, { version, fields, body }));
    assert.equal(answer.status, path === "/api/nowhere" ? 409 : 200);
    assert.equal(answer.headers.connection, "close");
    assert.ok(answer.took < 3000);
  });

test("requests that come at once are answered one after the other", async () => {
  const line = await open(port);
  line.send(post("/api/state") + post("/api/clear", { ...KEEP, body: '{"revision":-1}' }) + post("/api/state", { body: "{}" }) + post("/api/state"));
  assert.equal(await line.ended, "end");  // with the third, which does not ask to stay
  line.socket.destroy();
  assert.deepEqual(answersIn(line.answer).map(answer => answer.status), [200, 409, 200]);
});

test("a request is read however it is cut into pieces", async () => {
  const line = await open(port);
  for (const letter of post("/api/state")) { line.send(letter); await new Promise(setImmediate); }
  const [answer] = await line.answers(1);
  line.socket.destroy();
  assert.equal(answer.status, 200);
});

test("a client that waits for a word before it sends the body gets it", async () => {
  const line = await open(port), whole = post("/api/state", { body: "{}", fields: ["Expect: 100-continue"] });
  line.send(whole.slice(0, -2));
  const [word] = await line.answers(1);
  assert.deepEqual([word.status, word.reason, word.headers["cache-control"]], [100, "Continue", "no-store"]);
  line.send("{}");
  assert.equal((await line.answers(2))[1].status, 200);
  line.socket.destroy();
});

test("a client that has said its last word still gets its answer", async () => {
  for (const [method, path] of [["POST", "/api/state"], ["GET", "/editor.js"]]) {
    const answer = await once(port, request(port, method, path, { body: method === "POST" ? "{}" : "" }), { half: true });
    assert.equal(answer.status, 200);
  }
  assert.equal((await once(port, "", { half: true })).whole.length, 0);
});

test("a client that resets a kept connection ends it, and nobody hears of it", async () => {
  for (let i = 0; i < 5; i++) {
    const line = await open(port);
    line.send(post("/api/state"));
    await line.answers(1);
    line.socket.resetAndDestroy();
  }
  JSON.parse(await state(port));
  assert.equal(program.err, "");
  assert.match(program.out, /^[^\n]*\n$/);
});

test("head and body leave together and wait for no confirmation", async () => {
  // Apart, the body would wait on a kept connection until the client has confirmed the head: 40 ms and more for each request.
  const line = await open(port), took = [];
  for (let i = 1; i <= 100; i++) {
    const first = happens(line.socket, "data"), old = line.answer.length, begun = performance.now();
    line.send(post("/api/state"));
    const [piece] = await first;
    await line.answers(i);
    took.push(performance.now() - begun);
    assert.equal(line.answer.length - old, piece.length);
  }
  line.socket.destroy();
  assert.ok(took.sort((a, b) => a - b)[50] < 30);  // some may take longer on a busy computer
});

// ---- bodies that come late, slowly or never ----

const FOREIGN = ["Origin: https://attacker.invalid"];

test("a refused body is taken in before the refusal goes out, but not waited for for long", async () => {
  const whole = post("/api/clear", { fields: FOREIGN, body: " ".repeat(1000) });
  const missing = await once(port, whole.slice(0, -1000));
  assert.equal(missing.status, 403);
  assert.ok(missing.took > 200 && missing.took < 2000, `${missing.took} ms`);
  assert.equal((await once(port, whole)).status, 403);
});

test("bytes that trickle in cannot draw out a refusal", async () => {
  const line = await open(port), begun = performance.now();
  line.send(post("/api/clear", { fields: FOREIGN, body: " ".repeat(4096) }).slice(0, -4096));
  const drops = setInterval(() => line.send("x"), 50);
  const [answer] = await line.answers(1);
  clearInterval(drops);
  line.socket.destroy();
  assert.equal(answer.status, 403);
  assert.ok(performance.now() - begun < 1500);
});

test("what one request has read of its body does not count for the next", async () => {
  const line = await open(port), body = "{}" + " ".repeat(998);
  line.send(post("/api/state", { ...KEEP, body }));
  await line.answers(1);
  const begun = performance.now();
  line.send(request(port, "GET", "/api/clear", { body }).slice(0, -body.length));
  const [, answer] = await line.answers(2);  // this body has not come, so the refusal waits for it
  line.socket.destroy();
  assert.deepEqual([answer.status, answer.headers.connection], [404, "close"]);
  assert.ok(performance.now() - begun > 200);
});

for (const [name, first, fields, body, status] of [
  ["the page", "GET / HTTP/1.1", ["Content-Length: 2"], "{}", 200],
  ["a change with GET", "GET /api/clear HTTP/1.1", ["Content-Length: 2"], "{}", 404],
  ["chunks", "POST /api/clear HTTP/1.1", ["Transfer-Encoding: chunked"], "2\r\n{}\r\n0\r\n\r\n", 409],
  ["two lengths", "POST /api/clear HTTP/1.1", ["Content-Length: 2", "Content-Length: 2"], "{}", 409],
  ["a length that is none", "POST /api/clear HTTP/1.1", ["Content-Length: +2"], "{}", 409],
  ["OPTIONS", "OPTIONS /api/clear HTTP/1.1", ["Content-Length: 2"], "{}", 403],
])
  test(`a body that comes late does not cost the client its answer: ${name}`, async () => {
    const old = await state(port), line = await open(port);
    line.socket.pause();  // a connection that is reset loses what its client has not read yet
    line.send([first, ...fields, `Host: 127.0.0.1:${port}`, "Content-Type: application/json", "", ""].join("\r\n"));
    await pause(100);  // by now the server has answered, and would have closed
    line.send(body);
    await pause(100);
    line.socket.resume();
    const how = await line.ended, [answer] = answersIn(line.answer);
    line.socket.destroy();
    assert.deepEqual([how, answer.status], ["end", status]);
    assert.equal(await state(port), old);
  });

test("the server does not wait for ever for a client to close", async () => {
  const line = await open(port);
  line.send(request(port, "GET", "/"));
  assert.equal(await line.ended, "end");  // the server says at once that no more will come
  const begun = performance.now(), lost = happens(line.socket, "error");
  const drops = setInterval(() => line.send("x"), 50);
  await lost;
  clearInterval(drops);
  assert.ok(performance.now() - begun < 2500);
});

describe("after ten seconds", { concurrency: true }, () => {
  const near = took => assert.ok(took > 9000 && took < 15000, `${took} ms`);
  test("a kept connection without a request closes", async () => {
    const line = await open(port);
    line.send(post("/api/state"));
    await line.answers(1);
    const begun = performance.now();
    assert.equal(await line.ended, "end");
    near(performance.now() - begun);
    line.socket.destroy();
  });
  test("one without a first request closes too, without an answer", async () => {
    const { whole, took } = await once(port, "", { patience: 20000 });
    assert.equal(whole.length, 0);
    near(took);
  });
  test("a body that trickles in is given up", async () => {
    const line = await open(port), begun = performance.now();
    line.send(post("/api/clear", { fields: [], body: "x".repeat(100) }).slice(0, -100));
    const drops = setInterval(() => line.send("x"), 500);
    const [answer] = await line.answers(1);
    clearInterval(drops);
    line.socket.destroy();
    near(performance.now() - begun);
    assert.deepEqual([answer.status, answer.json.error], [408, "request body timed out"]);
  });
  test("what came while the program did not get to run is answered", { skip: process.platform === "win32" && "there is no signal that stops a program" }, async t => {
    const other = await start(), line = await open(other.port);
    t.after(() => other.stop());
    line.send(request(other.port, "POST", "/api/state", KEEP));
    await line.answers(1);
    other.child.kill("SIGSTOP");
    line.send(request(other.port, "POST", "/api/state", KEEP));
    await pause(11000);
    other.child.kill("SIGCONT");
    assert.equal((await line.answers(2))[1].status, 200);
    line.socket.destroy();
  });
});

// ---- many clients ----

test("a client that does not read holds up nobody", async () => {
  const slow = await open(port);
  slow.socket.pause();
  slow.send(post("/api/state").repeat(1000));
  const waiting = await Promise.all(Array.from({ length: 60 }, () => open(port)));  // and these say nothing
  for (let i = 0; i < 20; i++) {
    const { status, took } = await once(port, request(port, "POST", "/api/state", { body: "{}" }));
    assert.equal(status, 200);
    assert.ok(took < 2000);
  }
  slow.socket.resume();
  assert.equal((await slow.answers(1000)).length, 1000);
  for (const line of [slow, ...waiting]) line.socket.destroy();
});

test("a thousand connections one after the other", async () => {
  for (let i = 0; i < 1000; i++) assert.equal((await once(port, request(port, "GET", "/editor.css"))).status, 200);
});

test("a request may have 2 MB", async () => {
  const call = editor(port), [, { revision }] = await call("/api/state");
  const body = `{"revision":${revision},"x":"${"a".repeat(2 * 1024 * 1024)}`.slice(0, 2 * 1024 * 1024 - 2) + '"}';
  const answer = await once(port, post("/api/clear", { body }));
  assert.deepEqual([body.length, answer.status], [2097152, 200]);
});
