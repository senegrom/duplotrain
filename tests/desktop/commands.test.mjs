// The command line: what it prints, how it ends and what it writes, against the answers in tests/data/commands.jsonl.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";

const WINDOWS = process.platform === "win32";
// What is tested: the program in the repository's folder, or the command line in DUPLOTRAIN, its words parted by blanks.
const PROGRAM = process.env.DUPLOTRAIN?.split(" ") ?? [fileURLToPath(new URL(`../../duplotrain${WINDOWS ? ".exe" : ""}`, import.meta.url))];
const COMMANDS = ["check", "classify", "demo", "gui", "pieces", "render", "sets", "solve"];

const recorded = readFileSync(new URL("../data/commands.jsonl", import.meta.url), "utf8").trimEnd().split("\n").map(line => JSON.parse(line));
const environment = { ...process.env };
for (const name of ["COLUMNS", "FORCE_COLOR", "NO_COLOR", "TERM"]) delete environment[name];

// All command lines run in one folder with the files that they name. What they write goes to its folder `w`, or beside those files.
const room = mkdtempSync(join(tmpdir(), "duplotrain-"));
const files = new Map(recorded.filter(line => "file" in line).map(line => [line.file, line]));
const written = new Map();
for (const name of files.keys()) lay(name);
after(() => rmSync(room, { recursive: true, force: true, maxRetries: 5 }));

function put(name, data) {
  mkdirSync(dirname(join(room, name)), { recursive: true });
  writeFileSync(join(room, name), data);
}

function lay(name) {
  const { text, base64, runs } = files.get(name);
  put(name, text ?? (base64 === undefined ? runs.map(([letter, count]) => letter.repeat(count)).join("") : Buffer.from(base64, "base64")));
  written.set(name, statSync(join(room, name)).mtimeMs);
}

/** What is new, changed or gone: the text of a file, `true` for a picture or an empty folder, `false` for a file that is gone. */
function changes() {
  const out = {}, there = new Set();
  for (const path of readdirSync(room, { recursive: true })) {
    const name = path.replaceAll("\\", "/"), full = join(room, path), is = statSync(full);
    there.add(name);
    if (is.isDirectory()) {
      if (name !== "w" && readdirSync(full).length === 0) out[`${name}/`] = true;
    } else if (written.get(name) !== is.mtimeMs) {
      const data = readFileSync(full);
      out[name] = data.toString("latin1", 0, 8) === "\x89PNG\r\n\x1a\n" || data.toString();
    }
  }
  for (const name of files.keys()) if (!there.has(name)) out[name] = false;
  return out;
}

function run(args, env) {
  const [file, ...words] = PROGRAM;
  const { error, status, signal, stdout, stderr } = spawnSync(file, [...words, ...args], { cwd: room, env: { ...environment, ...env }, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });
  if (error) throw error;
  // How long a search took is no part of the answer.
  const out = stdout.replace(/(searched[ \n]+in[ \n]+(?:\x1b\[1;36m)?)\d+\.(\x1b\[0m)?\d/, (_, words, look = "") => `${words}0.${look}0`);
  return { code: status ?? signal, out, err: stderr };
}

/** The answer to one command line. `before` names files that are in the way, and folders with a slash at the end. */
function answer(args, { env, before = [], prepare } = {}) {
  mkdirSync(join(room, "w"));
  for (const name of before) if (name.endsWith("/")) mkdirSync(join(room, name), { recursive: true }); else if (name !== "w") put(name, "old");
  const tidy = prepare?.();
  const told = run(args, env);
  tidy?.();
  const found = changes();
  rmSync(join(room, "w"), { recursive: true, maxRetries: 5 });
  for (const name of Object.keys(found)) if (files.has(name)) lay(name); else rmSync(join(room, name), { recursive: true, force: true });
  return { ...told, files: found };
}

// The recording comes from Windows, where the parts of a path are joined with a backslash. Of a long text it has only a digest.
const system = text => WINDOWS ? text : text.replaceAll("\\", "/");
const like = (text, model) => typeof model !== "string" ? text : model.startsWith("sha256 ") ? `sha256 ${createHash("sha256").update(text).digest("hex").slice(0, 16)}` : system(text);

/** What is wrong with the answer to one command line, if anything. */
function wrong({ args, env, before, code, out, err, files: left = {} }) {
  const got = answer(args, { env, before });
  got.out = like(got.out, out);
  got.err = system(got.err);
  for (const [name, text] of Object.entries(got.files)) got.files[name] = like(text, left[name]);
  try {
    assert.deepEqual(got, { code, out: system(out), err: system(err), files: left });
  } catch (error) {
    return `duplotrain ${args.map(word => JSON.stringify(word)).join(" ")}   ${JSON.stringify({ env, before })}\n${error.message.slice(0, 3000)}\n`;
  }
}

const lines = recorded.filter(line => "args" in line && (WINDOWS || !line.windows));
for (const [command, asked] of Object.entries(Object.groupBy(lines, ({ args: [first] }) => COMMANDS.includes(first) ? first : "no command"))) {
  test(`${command}: ${asked.length} command lines`, () => {
    const failed = asked.map(wrong).filter(Boolean);
    assert.equal(failed.length, 0, `${failed.length} are answered in another way:\n${failed.slice(0, 5).join("\n")}`);
  });
}

test("the version is that of the package", () => {
  const [, version] = /version: "(.+)"/.exec(readFileSync(new URL("../../desktop/package.blood", import.meta.url), "utf8"));
  assert.deepEqual(run(["--version"]), { code: 0, out: `duplotrain, version ${version}\n`, err: "" });
});

test("what solve saves, check and render can read", () => {
  assert.equal(run(["solve", "--curve", "12", "-o", "trip"]).code, 0);
  assert.match(run(["check", "trip/loop_01.json"]).out, /\nFully closed: every connector is exactly mated\.\n/);
  assert.deepEqual(run(["render", "trip/loop_01.json"]), { code: 0, out: system("Wrote trip\\loop_01.png\n"), err: "" });
  rmSync(join(room, "trip"), { recursive: true });
});

// What the system says about a file is not in the recording: its words differ. So here only what comes before them.
function refused(args, message, options) {
  const { code, out, err, files } = answer(args, options);
  assert.deepEqual([code, system(err).slice(0, message.length)], [1, system(message)], err);
  assert.match(err.slice(message.length), /^.+\n$/);
  return { out, files };
}

test("pictures that cannot be written", () => {
  for (const command of [["render", "circle.json"], ["demo"]]) {
    for (const [name, why] of [["w/gone/p.png", ""], ["w/p.xyz", "Format 'xyz' is not supported"]]) {
      assert.deepEqual(refused([...command, "-o", name], `Error: cannot write ${name}: ${why}`), { out: "", files: {} });
    }
  }
});

test("a folder for the results that cannot be used costs no search", () => {
  const solve = ["solve", "--curve", "12", "-o"];
  assert.deepEqual(refused([...solve, "box.json/sub"], "Error: cannot create box.json\\sub: "), { out: "", files: {} });
  if (process.getuid?.() === 0) return;  // whom nothing is forbidden
  const locked = join(room, "w", "out"), everybody = "*S-1-1-0";
  const prepare = () => {
    mkdirSync(locked);
    if (WINDOWS) spawnSync("icacls", [locked, "/deny", `${everybody}:(WD)`]); else chmodSync(locked, 0o555);
    return () => WINDOWS ? spawnSync("icacls", [locked, "/remove:d", everybody]) : chmodSync(locked, 0o755);
  };
  assert.deepEqual(refused([...solve, "w/out"], "Error: cannot write to w\\out: ", { prepare }), { out: "", files: { "w/out/": true } });
});

test("results are shown, also if they cannot be saved", () => {
  const solve = ["solve", "--curve", "12", "-o", "w/out"];
  for (const name of ["loop_01.json", "loop_01.png"]) {
    assert.match(refused(solve, `Error: cannot write w\\out\\${name}: `, { before: [`w/out/${name}/`] }).out, /Loops, on the floor first/);
  }
  if (!WINDOWS) return;  // elsewhere a file that is protected can be deleted
  const old = join(room, "w/out/loop_01.json");
  const prepare = () => { chmodSync(old, 0o444); return () => chmodSync(old, 0o644); };
  const { out, files } = refused(solve, "Error: cannot replace the earlier results in w\\out: ", { before: ["w/out/loop_01.json"], prepare });
  assert.match(out, /Loops, on the floor first/);
  assert.deepEqual(files, { "w/out/loop_01.json": "old" });
});
