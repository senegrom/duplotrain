// What README.md tells to type can be typed: every command in it does its work, one after the other in a new folder, with the files that it names.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { COMMAND } from "./program.mjs";

const readme = readFileSync(new URL("../../README.md", import.meta.url), "utf8").replaceAll("\r\n", "\n");
const blocks = [...readme.matchAll(/^```(\w*)\n(.*?)^```$/gms)];
const lines = blocks.flatMap(([, , text]) => text.split("\n")).map(line => line.split("#")[0].trim()).filter(line => line.startsWith("duplotrain "));

const room = mkdtempSync(join(tmpdir(), "duplotrain-readme-"));
after(() => rmSync(room, { recursive: true, force: true, maxRetries: 5 }));
writeFileSync(join(room, "my-measurements.json"), blocks.find(([, language]) => language === "json")[2]);
writeFileSync(join(room, "mybox.json"), /a file like (\{.*\})/.exec(readme)[1]);

test("there are commands", () => assert.ok(lines.length >= 15));

for (const line of lines) {
  if (line === "duplotrain gui") continue; // it goes on until somebody ends it: start.test.mjs
  test(line, () => {
    const [file, ...words] = COMMAND, { status, stderr } = spawnSync(file, [...words, ...line.split(/ +/).slice(1)], { cwd: room, encoding: "utf8" });
    assert.deepEqual([status, stderr], [0, ""]);
  });
}
