"use strict";
// The track engine as its tests use it, and the recorded sessions: requests with the answers that the engine has to give.
//
// They are in tests/data/sessions.jsonl.br, one session per line: {test, start, steps: [[path, body, answer], ...], all}. `start` is a saved
// session to begin with, or null. "$rev", "$instance" and "$job" in a body stand for what the engine said last. A step ["clock", seconds] lets time
// pass. Of an answer over 120 characters there are only the first four digits of its SHA-256; `all` is a digest of all answers together; an answer
// that is left out is not looked at. The first answers were those of the Python program that the engine has replaced.
//
//     node tests/web/engine-harness.cjs OLD.wasm [PART OF A NAME]     where the engine answers otherwise than another one, both answers in full
//     node tests/web/engine-harness.cjs --write [MORE.jsonl]          puts the engine's present answers into the file, after a change that was meant,
//                                                                     and adds new sessions: a line for each, {test, start, steps: [[path, body], ...]}
const {createHash} = require("node:crypto");
const {readFileSync, writeFileSync} = require("node:fs");
const {join} = require("node:path");
const zlib = require("node:zlib");

const ROOT = join(__dirname, "../.."), SESSIONS = join(ROOT, "tests/data/sessions.jsonl.br"), ENGINE = join(ROOT, "engine/duplotrain.wasm");
const encoder = new TextEncoder(), decoder = new TextDecoder();
const digest = (text, digits) => createHash("sha256").update(text).digest("hex").slice(0, digits);
const short = text => text.length <= 120 ? text : digest(text, 4);
const load = file => new WebAssembly.Module(readFileSync(file));
const read = () => zlib.brotliDecompressSync(readFileSync(SESSIONS)).toString().split("\n").filter(Boolean).map(line => JSON.parse(line));

// A new engine, as a page starts it, but with a clock that stands still and an id that is always the same.
function open(module) {
  const engine = new WebAssembly.Instance(module).exports;
  engine.__wasm_call_ctors?.();
  let now = 1e6;
  const lend = (bytes, use) => {
    const size = Math.max(1, bytes.length), at = engine.blood_alloc(size, 16) >>> 0;
    if (!at) throw new Error("out of memory");
    new Uint8Array(engine.memory.buffer, at, bytes.length).set(bytes);
    const result = use(at, bytes.length);
    engine.blood_free(at, size);
    return result;
  };
  const session = lend(encoder.encode("00c0ffee00c0ffee"), (at, n) => engine.open_session(at, n, 32));
  return {
    pass(seconds) { now += seconds * 1000; },
    size() { return engine.memory.buffer.byteLength; },
    ask(path, body) {
      const length = lend(encoder.encode(path), (p, pathLength) => lend(encoder.encode(body), (b, bodyLength) =>
        engine.dispatch(session, now, p, pathLength, b, bodyLength) >>> 0));
      return lend(new Uint8Array(length), at => {
        engine.read_reply(session, at, length);
        return decoder.decode(new Uint8Array(engine.memory.buffer, at, length));
      });
    },
  };
}

// All answers of an engine to one session. Ids in them become <instance> and <job 1>, <job 2>: they differ from engine to engine.
function* answers(module, {start, steps}) {
  const engine = open(module), names = new Map(), said = {$rev: 0, $instance: null, $job: null};
  const ask = (path, body) => {
    if (path === "clock") { engine.pass(Number(body)); return ""; }
    for (const [name, value] of Object.entries(said)) body = body.replaceAll(JSON.stringify(name), () => JSON.stringify(value));
    let text = engine.ask(path, body);
    const reply = JSON.parse(text), seen = reply.state ?? reply, job = seen.job_id ?? seen.search_job?.job_id;
    if ("revision" in seen) said.$rev = seen.revision;
    if ("instance" in seen) { said.$instance = seen.instance; names.set(seen.instance, "<instance>"); }
    if (job) { said.$job = job; if (!names.has(job)) names.set(job, `<job ${names.size}>`); }
    // The longest first: a job's id may begin with the instance's.
    for (const id of [...names.keys()].sort((a, b) => b.length - a.length)) text = text.replaceAll(id, names.get(id));
    return text;
  };
  ask("/api/state", "{}");
  if (start !== null) ask("/api/restore", `{"revision":0,"data":${start}}`);
  for (const [path, body] of steps) yield ask(path, body);
}

// The first step at which an engine answers otherwise than the file says, or null.
function difference(module, session) {
  const all = createHash("sha256");
  let i = 0;
  for (const text of answers(module, session)) {
    const wanted = session.steps[i][2];
    if (wanted !== undefined && short(text) !== wanted) return {step: i, wanted, text};
    if (wanted !== undefined) all.update(text + "\n");
    i++;
  }
  return all.digest("hex").slice(0, 16) === session.all ? null : {step: i, wanted: session.all, text: "all answers together"};
}

function compare(other, part = "") {
  const mine = load(ENGINE), theirs = load(other);
  let differ = 0;
  for (const session of read()) {
    if (!session.test.includes(part)) continue;
    const a = answers(theirs, session), b = answers(mine, session);
    for (const [i, [path, body, wanted]] of session.steps.entries()) {
      const before = a.next().value, after = b.next().value;
      if (before === after || wanted === undefined) continue;
      let at = 0;
      while (before[at] === after[at]) at++;
      const from = Math.max(0, at - 80);
      console.log(`${session.test}, step ${i}: ${path} ${body.slice(0, 300)}\n  before ${before.slice(from, at + 160)}\n  now    ${after.slice(from, at + 160)}`);
      differ++;
      break;  // what follows would only repeat the difference
    }
  }
  console.log(`${differ} sessions differ`);
}

function write(more) {
  const mine = load(ENGINE), sessions = read();
  // An answer that is left out of an old session is not looked at; a new session has none yet.
  for (const line of more ? readFileSync(more, "utf8").split("\n").filter(Boolean) : []) {
    const session = JSON.parse(line);
    sessions.push({...session, steps: session.steps.map(([path, body]) => [path, body, ""])});
  }
  const text = sessions.map(session => {
    const all = createHash("sha256"), given = answers(mine, session), steps = session.steps.map(([path, body, ...wanted]) => {
      const answer = given.next().value;
      if (!wanted.length) return [path, body];
      all.update(answer + "\n");
      return [path, body, short(answer)];
    });
    return JSON.stringify({...session, steps, all: all.digest("hex").slice(0, 16)}) + "\n";
  }).join("");
  const options = {[zlib.constants.BROTLI_PARAM_LGWIN]: 24, [zlib.constants.BROTLI_PARAM_SIZE_HINT]: Buffer.byteLength(text)};
  writeFileSync(SESSIONS, zlib.brotliCompressSync(text, {params: options}));
  console.log(`${sessions.length} sessions`);
}

module.exports = {ENGINE, difference, load, open, read};
if (require.main === module) {
  if (process.argv[2] === "--write") write(process.argv[3]);
  else if (process.argv[2]) compare(process.argv[2], process.argv[3]);
  else console.log("node tests/web/engine-harness.cjs OLD.wasm [PART OF A NAME] | --write [MORE.jsonl]");
}
