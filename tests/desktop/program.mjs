// Starts `duplotrain gui` for a test and speaks HTTP with it byte by byte.
import { spawn } from "node:child_process";
import { connect } from "node:net";
import { fileURLToPath } from "node:url";
import { words } from "../../scripts/common.mjs";

// What is tested: the program in the repository's folder, or the command line in DUPLOTRAIN.
const PROGRAM = process.platform === "win32" ? "duplotrain.exe" : "duplotrain";
export const COMMAND = process.env.DUPLOTRAIN ? words(process.env.DUPLOTRAIN) : [fileURLToPath(new URL(`../../${PROGRAM}`, import.meta.url))];
export const MESSAGE = /^duplotrain editor at http:\/\/127\.0\.0\.1:(\d+)\/  \(Ctrl\+C to stop\)\r?\n$/;

const running = new Set();
process.on("exit", () => { for (const child of running) child.kill("SIGKILL"); });

/** The program, once it has told its address, or once it has ended without one (then `port` is undefined). */
export async function start(args = ["--port", "0", "--no-browser"], env = {}) {
  const [file, ...words] = COMMAND;
  const child = spawn(file, [...words, "gui", ...args], { stdio: ["ignore", "pipe", "pipe"], env: { ...process.env, ...env } });
  const program = { child, out: "", err: "" };
  running.add(child);
  program.ended = new Promise((done, fail) => {
    child.on("error", fail);
    child.on("close", (code, signal) => { running.delete(child); done(code ?? signal); });
  });
  child.stderr.on("data", data => { program.err += data; });
  await Promise.race([program.ended, new Promise(told => child.stdout.on("data", data => {
    program.out += data;
    if (program.out.includes("\n")) told();
  }))]);
  program.port = Number(MESSAGE.exec(program.out)?.[1]) || undefined;
  program.stop = async () => { child.kill("SIGKILL"); await program.ended; };
  return program;
}

export const pause = ms => new Promise(done => setTimeout(done, ms).unref());

/** A connection that keeps everything the server says. `ended` tells when the server has said its last word, or how it was lost. */
export async function open(port) {
  const socket = connect({ port, host: "127.0.0.1", allowHalfOpen: true, noDelay: true });
  const line = { socket, answer: Buffer.alloc(0) };
  const waiting = new Set();
  socket.on("data", data => { line.answer = Buffer.concat([line.answer, data]); for (const look of waiting) look(); });
  line.ended = new Promise(done => { socket.on("end", () => done("end")); socket.on("error", error => done(error.code)); });
  line.send = data => new Promise(done => socket.write(data, "latin1", done));
  // Waits for the first `count` answers; rejects when the connection ends before.
  line.answers = (count, method) => new Promise((done, fail) => {
    const look = () => {
      const read = answersIn(line.answer, method);
      if (read.length < count) return;
      waiting.delete(look);
      done(read);
    };
    waiting.add(look);
    line.ended.then(how => { look(); fail(new Error(`${how} after ${line.answer.toString("latin1").slice(0, 300)}`)); });
    look();
  });
  await new Promise((done, fail) => { socket.on("connect", done); socket.on("error", fail); });
  return line;
}

/** The whole answers at the beginning of some bytes. */
export function answersIn(bytes, method = "GET") {
  const out = [];
  while (true) {
    const end = bytes.indexOf("\r\n\r\n");
    if (end < 0) return out;
    const [first, ...lines] = bytes.toString("latin1", 0, end).split("\r\n");
    const [, version, status, reason] = /^(HTTP\/\d\.\d) (\d{3}) (.*)$/.exec(first);
    const fields = lines.map(line => { const at = line.indexOf(": "); return [line.slice(0, at).toLowerCase(), line.slice(at + 2)]; });
    const headers = Object.fromEntries(fields);
    // To HEAD the length is told, but no body follows.
    const length = method === "HEAD" || reason.endsWith("('HEAD')") || status === "100" ? 0 : Number(headers["content-length"]);
    if (fields.length !== Object.keys(headers).length) throw new Error(`a field twice in ${first}`);
    if (bytes.length < end + 4 + length) return out;
    const body = bytes.subarray(end + 4, end + 4 + length);
    out.push({ version, status: Number(status), reason, headers, body, ...(/^application\/json/.test(headers["content-type"]) ? { json: JSON.parse(body) } : {}) });
    bytes = bytes.subarray(end + 4 + length);
  }
}

/** Sends one request as it stands and reads until the server closes: the one answer, and how long all that took. */
export async function once(port, request, { method = request.split(" ", 1)[0], half = false, patience = 5000 } = {}) {
  const begun = performance.now(), line = await open(port);
  line.send(request);
  if (half) line.socket.end();  // no more will come from here
  const how = await Promise.race([line.ended, pause(patience).then(() => "not closed")]), took = performance.now() - begun;
  line.socket.destroy();
  if (how !== "end") throw new Error(`${how} after ${line.answer.toString("latin1").slice(0, 300)}`);
  const all = answersIn(line.answer, method);
  return { ...all[0], count: all.length, whole: line.answer, took };
}

/** The text of a request. `fields` are lines; Host, type and length are added unless `bare`. */
export function request(port, method, path, { fields = [], body = "", bare = false, version = "HTTP/1.1" } = {}) {
  const usual = bare ? [] : [`Host: 127.0.0.1:${port}`, "Content-Type: application/json", `Content-Length: ${Buffer.byteLength(body, "latin1")}`];
  return [`${method} ${path} ${version}`, ...usual, ...fields, "", body].join("\r\n");
}

/** Asks the editor as its page does, each time at the revision it saw last. */
export function editor(port) {
  let revision = 0;
  const call = async (path, body = {}) => {
    const response = await fetch(`http://127.0.0.1:${port}${path}`, {
      method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify(Array.isArray(body) ? body : { revision, ...body }),
    });
    const reply = await response.json();
    if (response.ok) revision = reply.revision ?? revision;
    return [response.status, reply];
  };
  return call;
}

/** What the editor has, without what every answer renews. */
export async function state(port) { return (await once(port, request(port, "POST", "/api/state"))).whole.toString("latin1").split("\r\n\r\n")[1]; }
