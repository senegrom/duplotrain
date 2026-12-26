// The command line: what it prints, how it ends and what it writes, against the answers in tests/data/commands.jsonl. Where one differs on
// Windows, all present answers are left in commands.jsonl.new. A new question is a line {"args":[...]}, with "env" and "before" if it needs them.
import assert from "node:assert/strict";
import { spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { chmodSync, linkSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { after, test } from "node:test";
import { COMMAND as PROGRAM } from "./program.mjs";

const WINDOWS = process.platform === "win32";
const COMMANDS = ["check", "classify", "demo", "gui", "networks", "perfect", "pieces", "render", "sets", "solve"];

const DATA = new URL("../data/commands.jsonl", import.meta.url);
const recorded = readFileSync(DATA, "utf8").trimEnd().split("\n").map(line => JSON.parse(line));
const present = new Map();  // for lines whose answer is another one now
after(() => {
  if (present.size > 0 && WINDOWS) writeFileSync(new URL("commands.jsonl.new", DATA), recorded.map(line => `${JSON.stringify(present.get(line) ?? line)}\n`).join(""));
});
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
function wrong(line) {
  const { args, env, before, code, out = "", err = "", files: left = {} } = line;
  const got = answer(args, { env, before });
  got.out = like(got.out, out);
  got.err = system(got.err);
  for (const [name, text] of Object.entries(got.files)) got.files[name] = like(text, left[name]);
  try {
    assert.deepEqual(got, { code, out: system(out), err: system(err), files: left });
  } catch (error) {
    present.set(line, { ...line, ...got, files: Object.keys(got.files).length > 0 ? got.files : undefined });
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
  // Other people can as well, as far as files here are for others at all.
  if (!WINDOWS) for (const name of ["loop_01.json", "loop_01.png"]) assert.equal(statSync(join(room, "trip", name)).mode & 0o044, 0o044 & ~process.umask());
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

test("a picture never takes the place of its own layout file, whatever that is called", () => {
  const file = files.get("ring.png");
  const same = [["-o", "ring.png"], ["-o", "./dir/../ring.png"], ["-o", "w/other.png"], ...(WINDOWS ? [["-o", "RING.PNG"]] : [])];
  for (const out of same) {
    const prepare = () => { linkSync(join(room, "ring.png"), join(room, "w", "other.png")); };
    const { code, err, files } = answer(["render", "ring.png", ...out], { prepare });
    assert.equal(code, 2);
    assert.match(err, /Error: the picture would replace the layout file; name it with -o\n$/);
    assert.deepEqual(files, { "w/other.png": file.text });
  }
});

test("a file that is protected stays as it is", () => {
  if (process.getuid?.() === 0) return;  // whom nothing is forbidden
  const protect = name => () => { chmodSync(join(room, name), 0o444); return () => chmodSync(join(room, name), 0o644); };
  const before = ["w/p.png"], untouched = { "w/p.png": "old" };
  assert.deepEqual(refused(["render", "circle.json", "-o", "w/p.png"], "Error: cannot write w/p.png: ", { before, prepare: protect("w/p.png") }), { out: "", files: untouched });
  if (!WINDOWS) return;  // elsewhere the folder decides what can be deleted
  for (const name of ["w/out/loop_01.json", "w/out/loop_40.png"]) {
    const { out, files } = refused(["solve", "--curve", "12", "-o", "w/out"], "Error: cannot replace the earlier results in w\\out: ", { before: [name], prepare: protect(name) });
    assert.match(out, /Loops, on the floor first/);  // what was found is shown all the same
    assert.deepEqual(files, { [name]: "old" });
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
  for (const [command, title] of [["solve", /Loops, on the floor first/], ["networks", /Closed networks, on the floor first/]]) {
    for (const name of ["loop_01.json", "loop_01.png"]) {
      assert.match(refused([command, "--curve", "12", "-o", "w/out"], `Error: cannot write w\\out\\${name}: `, { before: [`w/out/${name}/`] }).out, title);
    }
  }
});

test("a reader that goes away early ends the program without a word", async () => {
  // The answer is longer than any pipe, so the program has to wait for its reader.
  put("long.json", JSON.stringify([{ id: "long", notes: "a".repeat(1000000), paths: [{ segments: [{ type: "straight", run: 128 }] }] }]));
  const [file, ...words] = PROGRAM;
  const child = spawn(file, [...words, "pieces", "--json", "--catalog", "long.json"], { cwd: room, stdio: ["ignore", "pipe", "pipe"] });
  child.stdout.destroy();
  let err = "";
  child.stderr.on("data", data => { err += data; });
  const how = await new Promise(done => child.on("close", (code, signal) => done(code ?? signal)));
  rmSync(join(room, "long.json"));
  assert.ok(how === 1 || how === "SIGPIPE", `${how}`);
  assert.equal(err, "");
});

test("without an output the work is done all the same", t => {
  mkdirSync(join(room, "w"));
  const shell = WINDOWS ? "C:\\Program Files\\Git\\bin\\bash.exe" : "sh";
  const { error, status, stderr } = spawnSync(shell, ["-c", '"$0" "$@" >&-', ...PROGRAM, "solve", "--curve", "12", "-o", "w/out"], { cwd: room, encoding: "utf8" });
  const saved = Object.keys(changes());
  rmSync(join(room, "w"), { recursive: true });
  if (error) return t.skip("no shell that can close it");
  assert.deepEqual([status, stderr, saved], [0, "", ["w/out/loop_01.json", "w/out/loop_01.png"]]);
});
