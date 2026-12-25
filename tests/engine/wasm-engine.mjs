// The port's WebAssembly file as an engine for play.mjs: ENGINE=duplotrain.wasm node play.mjs wasm-engine.mjs GOLDEN.jsonl
import { readFileSync } from "node:fs";
const wasm = new WebAssembly.Module(readFileSync(process.env.ENGINE));
const imports = WebAssembly.Module.imports(wasm);
if (imports.length) throw new Error(`the engine wants imports: ${imports.map(i => i.name)}`);
const encoder = new TextEncoder(), decoder = new TextDecoder();
export async function create() {
  const e = new WebAssembly.Instance(wasm).exports;
  e.__wasm_call_ctors?.();
  let ms = 1e6;
  const lend = (bytes, use) => {
    const size = Math.max(1, bytes.length), at = e.blood_alloc(size, 16) >>> 0;
    if (!at) throw new Error("out of memory");
    new Uint8Array(e.memory.buffer, at, bytes.length).set(bytes);
    const result = use(at, bytes.length); e.blood_free(at, size); return result;
  };
  const session = lend(encoder.encode("00c0ffee00c0ffee"), (at, n) => e.open_session(at, n, 32));
  return {
    clock(seconds) { ms += seconds * 1000; },
    dispatch(path, body) {
      const length = lend(encoder.encode(path), (p, pn) => lend(encoder.encode(body), (b, bn) => e.dispatch(session, ms, p, pn, b, bn) >>> 0));
      return lend(new Uint8Array(length), at => {
        e.read_reply(session, at, length);
        return decoder.decode(new Uint8Array(e.memory.buffer, at, length));
      });
    },
  };
}
