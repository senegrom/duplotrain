// How the program starts and ends.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:net";
import { tmpdir } from "node:os";
import { delimiter, join, resolve } from "node:path";
import { test } from "node:test";
import { COMMAND, MESSAGE, once, open, pause, request, start, state } from "./program.mjs";

const WINDOWS = process.platform === "win32";

test("it tells its address, and on the same port it can start again at once", async t => {
  const first = await start();
  t.after(() => first.stop());
  assert.match(first.out, MESSAGE);
  assert.equal(first.err, "");
  const { port } = first;
  await once(port, request(port, "GET", "/"));  // closed by the server: the system remembers that for minutes
  const kept = await open(port);
  kept.send(request(port, "POST", "/api/state", { fields: ["Connection: keep-alive"], body: "{}" }));
  await kept.answers(1);
  await first.stop();
  const second = await start(["--port", String(port), "--no-browser"]);
  t.after(() => second.stop());
  assert.equal(second.port, port);
  await state(port);
  kept.socket.destroy();
});

test("a second program cannot take a port that is in use", async t => {
  // On Windows two programs could listen on one port, if they do not forbid it, and would share its requests.
  const first = await start(), other = createServer();
  t.after(() => { other.close(); return first.stop(); });
  await new Promise(done => other.listen(0, "127.0.0.1", done));
  for (const port of [first.port, other.address().port]) {
    const second = await start(["--port", String(port), "--no-browser"]);
    t.after(() => second.stop());
    assert.equal(second.port, undefined, second.out);
    assert.equal(await second.ended, 1);
    assert.match(second.err, new RegExp(`^Error: cannot serve on port ${port}: .+`));
    assert.equal(second.out, "");
  }
  await state(first.port);
});

test("Ctrl+C ends it without a word, whoever is still connected", async t => {
  if (WINDOWS) {
    // Ctrl+C goes to everybody at a console, so the program gets one of its own, with a helper that presses the keys.
    const [file, ...words] = COMMAND, quoted = text => `'${text.replaceAll("'", "''")}'`;
    const script = `
      Add-Type 'using System; using System.Runtime.InteropServices; public static class Keys {
        [DllImport("kernel32")] public static extern bool SetConsoleCtrlHandler(IntPtr handler, bool add);
        [DllImport("kernel32")] public static extern bool GenerateConsoleCtrlEvent(uint key, uint group); }'
      [void][Keys]::SetConsoleCtrlHandler([IntPtr]::Zero, $false)
      $start = New-Object Diagnostics.ProcessStartInfo ${quoted(file)}, ${quoted([...words, "gui --port 0 --no-browser"].join(" "))}
      $start.UseShellExecute = $false; $start.RedirectStandardOutput = $true; $start.RedirectStandardError = $true
      $program = [Diagnostics.Process]::Start($start)
      $line = $program.StandardOutput.ReadLine()
      $client = New-Object Net.Sockets.TcpClient '127.0.0.1', ([int]($line -replace '.*:(\\d+)/.*', '$1'))
      [void][Keys]::SetConsoleCtrlHandler([IntPtr]::Zero, $true)
      [void][Keys]::GenerateConsoleCtrlEvent(0, 0)
      if (-not $program.WaitForExit(20000)) { $program.Kill(); 'does not end' }
      "$($program.ExitCode)|$line|$($program.StandardOutput.ReadToEnd())|$($program.StandardError.ReadToEnd())"`;
    const helper = spawn("powershell", ["-NoProfile", "-NonInteractive", "-EncodedCommand", Buffer.from(script, "utf16le").toString("base64")], { windowsHide: true });
    let told = "";
    helper.stdout.on("data", data => { told += data; });
    helper.stderr.resume();
    await new Promise(done => helper.on("close", done));
    assert.match(told.trim(), /^0\|duplotrain editor at http:\/\/127\.0\.0\.1:\d+\/  \(Ctrl\+C to stop\)\|\|$/);
    return;
  }
  const program = await start(), line = await open(program.port);
  t.after(() => program.stop());
  program.child.kill("SIGINT");
  assert.equal(await program.ended, 0);
  assert.equal(program.err, "");
  assert.match(program.out, MESSAGE);
  line.socket.destroy();
});

/** A folder for the test, and the file in which a stand-in for a browser notes the address it was given. */
function notebook(t) {
  const folder = mkdtempSync(join(tmpdir(), "duplotrain-")), file = join(folder, "address");
  t.after(() => rmSync(folder, { recursive: true, force: true }));
  const read = async () => {
    for (let i = 0; i < 100 && !existsSync(file); i++) await pause(100);
    return readFileSync(file, "utf8").trim();
  };
  return { folder, file, read };
}

test("it shows the page in the browser of the user's choice", async t => {
  // Node is the stand-in: it takes the address for the name of a script, and notes that before it fails to find one.
  const { folder, file, read } = notebook(t), script = join(folder, "note.cjs");
  writeFileSync(script, `require("node:fs").writeFileSync(${JSON.stringify(file)}, process.argv[1]);`);
  const program = await start(["--port", "0"], { BROWSER: process.execPath, NODE_OPTIONS: `--require ${JSON.stringify(script)}` });
  t.after(() => program.stop());
  const address = `http://127.0.0.1:${program.port}/`, noted = await read();
  assert.ok([address, resolve(address)].includes(noted), noted);
  assert.equal((await once(program.port, request(program.port, "GET", "/"))).status, 200);
});

test("without a choice the system shows it", { skip: WINDOWS && "a real browser would open" }, async t => {
  const { folder, file, read } = notebook(t);
  for (const name of ["open", "xdg-open"]) writeFileSync(join(folder, name), `#!/bin/sh\necho "$1" > "${file}"\n`, { mode: 0o755 });
  const program = await start(["--port", "0"], { BROWSER: "", PATH: `${folder}${delimiter}${process.env.PATH}` });
  t.after(() => program.stop());
  assert.equal(await read(), `http://127.0.0.1:${program.port}/`);
});
