// The track engine: engine/*.blood, compiled to engine/duplotrain.wasm.
//
// The compiled file is committed. A visitor needs only that file, and whoever works on the page needs no
// compiler. engine/duplotrain.json names the compiler and the digests of the sources and of the file;
// tests/web/engine.test.mjs fails when they no longer belong together.
import { execFileSync } from "node:child_process";
import { mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { digestOf, readText, sha256, words } from "./common.mjs";

export const ENGINE = path.join(import.meta.dirname, "../engine");
export const WASM = path.join(ENGINE, "duplotrain.wasm"), FACTS = path.join(ENGINE, "duplotrain.json");
const VERSION = "0.0.21";
const OPTIONS = ["--target", "wasm32-unknown-unknown", "--emit", "cdylib", "--opt", "2"];
/** A warm build can keep old code; and iPhones before iOS 16.4 have no SIMD. */
const SETTINGS = { BLOOD_QUERY_V2_COLD: "1", BLOOD_CPU: "-mno-simd128" };

/** What is compiled: the names and texts of the package's files, without its tests. The compiler keeps a folder beside them that is called `.blood`. */
export const engineSources = (folder = ENGINE) => readdirSync(folder, { withFileTypes: true })
  .filter(entry => entry.isFile() && /\.blood$|^package\.lock$/.test(entry.name) && !entry.name.endsWith("_tests.blood"))
  .map(entry => entry.name).sort().map(name => [name, readText(path.join(folder, name))]);

/** Compiles the engine with the compiler that the command line `blood` starts. */
export function buildEngine(blood) {
  const [program, ...first] = words(blood);
  const run = (args, options) => execFileSync(program, [...first, ...args], options);
  const version = run(["--version"], { encoding: "utf8" }).trim();
  if (!version.includes(VERSION)) throw new Error(`the engine needs Blood ${VERSION}, not ${version}`);
  // The compiler keeps a store beside the sources: give it a folder of its own.
  const folder = mkdtempSync(path.join(tmpdir(), "duplo-"));
  try {
    const sources = engineSources();
    for (const [name, text] of sources) writeFileSync(path.join(folder, name), text);
    run(["build", "duplo.web", ...OPTIONS, "-o", "engine.wasm"],
      { cwd: folder, env: { ...process.env, ...SETTINGS }, stdio: "inherit" });
    const wasm = readFileSync(path.join(folder, "engine.wasm"));
    writeFileSync(WASM, wasm);
    writeFileSync(FACTS, `${JSON.stringify({
      blood: VERSION, options: OPTIONS.join(" "), cpu: SETTINGS.BLOOD_CPU, sources: digestOf(sources), wasm: sha256(wasm),
    }, null, 2)}\n`);
    return wasm.length;
  } finally {
    rmSync(folder, { recursive: true, force: true });
  }
}
