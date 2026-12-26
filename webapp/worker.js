/* The track engine: one WebAssembly module built from Blood, whose name scripts/site.mjs stamps. */
"use strict";
const ENGINE = "__ENGINE__", EVENTS = 32;  // EVENTS: search steps or train runs per tick
const encoder = new TextEncoder(), decoder = new TextDecoder();
// The page shows these texts: an error's message, not its "Error: " name.
const errorText = error => error?.message || String(error);
let engine = null, session = 0n;

// A lost or refused download names its file; one still running says so once a second.
async function download(url) {
  const lost = error => new Error(`Could not load ${url}: ${errorText(error)}`);
  const response = await fetch(url).catch(error => { throw lost(error); });
  if (!response.ok) throw lost(`HTTP ${response.status}`);
  const reader = response.body.getReader(), chunks = [];
  for (let reported = 0;;) {
    const {done, value} = await reader.read().catch(error => { throw lost(error); });
    if (done) return new Uint8Array(await new Blob(chunks).arrayBuffer());
    chunks.push(value);
    if (Date.now() - reported >= 1000) { reported = Date.now(); postMessage({loading: true}); }
  }
}
// Views are made anew each time: growing the memory detaches the old ones.
function lend(bytes, use) {
  const size = Math.max(1, bytes.length), at = engine.blood_alloc(size, 16) >>> 0;
  if (!at) throw new Error("The track engine is out of memory");
  new Uint8Array(engine.memory.buffer, at, bytes.length).set(bytes);
  const result = use(at, bytes.length);
  engine.blood_free(at, size);
  return result;
}
function dispatch(path, body) {
  const length = lend(encoder.encode(path), (p, pathLength) => lend(encoder.encode(body ?? ""), (b, bodyLength) =>
    engine.dispatch(session, performance.now(), p, pathLength, b, bodyLength) >>> 0));
  return lend(new Uint8Array(length), at => {
    engine.read_reply(session, at, length);
    return decoder.decode(new Uint8Array(engine.memory.buffer, at, length));
  });
}
const booted = (async () => {
  const {instance} = await WebAssembly.instantiate(await download(ENGINE), {});
  engine = instance.exports;
  engine.__wasm_call_ctors?.();
  const id = [...crypto.getRandomValues(new Uint8Array(8))].map(b => b.toString(16).padStart(2, "0")).join("");
  session = lend(encoder.encode(id), (at, length) => engine.open_session(at, length, EVENTS));
  postMessage({ready: true});
})();
booted.catch(error => postMessage({bootError: errorText(error)}));
onmessage = async ({data: {id, path, body}}) => {
  try {
    await booted;
    postMessage({id, res: dispatch(path, body)});
  } catch (error) {
    // Every refusal is an answer. An exception is a trap, which leaves the engine's
    // memory half changed: the page must start a new one.
    postMessage({id, fatal: errorText(error)});
  }
};
