// The committed engine is the one that its sources make, and it can reach nothing outside itself.
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { digestOf, readText, sha256 } from "../../scripts/common.mjs";
import { engineSources, FACTS, WASM } from "../../scripts/engine.mjs";

test("the engine was built from these sources", () => {
  const facts = JSON.parse(readText(FACTS));
  assert.equal(facts.wasm, sha256(readFileSync(WASM)), "duplotrain.wasm is not the file that duplotrain.json describes");
  assert.equal(facts.sources, digestOf(engineSources()), "engine/*.blood changed: run scripts/build-engine.mjs");
});

test("the engine imports nothing: neither the network nor the page is within its reach", () => {
  assert.deepEqual(WebAssembly.Module.imports(new WebAssembly.Module(readFileSync(WASM))), []);
});

test("only its sources are compiled: no tests, and not the folder that the compiler keeps beside them", t => {
  const folder = mkdtempSync(path.join(tmpdir(), "duplo-"));
  t.after(() => rmSync(folder, { recursive: true, force: true }));
  mkdirSync(path.join(folder, ".blood"));
  for (const name of ["b.blood", "a.blood", "a_tests.blood", "package.lock", "package.json", "duplotrain.wasm", "README.md"]) writeFileSync(path.join(folder, name), `${name}\r\n`);
  assert.deepEqual(engineSources(folder), ["a.blood", "b.blood", "package.lock"].map(name => [name, `${name}\n`]));
});
