// The browser tests' certificate must be checked like any other, and trust in it must not reach anybody's own machine.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { once } from "node:events";
import { mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import https from "node:https";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import tls from "node:tls";
import { localhostTls, withTrustIn } from "../browser/tls.mjs";

function temporary(t) {
  const folder = mkdtempSync(path.join(tmpdir(), "duplo-tls-"));
  t.after(() => rmSync(folder, { recursive: true, force: true }));
  return folder;
}
const noOpenssl = !process.env.CI && spawnSync("openssl", ["version"]).error ? "openssl is not on the PATH" : false;

test("the certificate is good for localhost, and only with its authority", { skip: noOpenssl }, async t => {
  const folder = temporary(t), { ca, ...own } = localhostTls(folder);
  const server = https.createServer(own, (_request, response) => response.end("verified"));
  await once(server.listen(0, "127.0.0.1"), "listening");
  t.after(() => server.close());
  const { port } = server.address();
  const connect = async options => {
    const socket = tls.connect({ port, host: "127.0.0.1", servername: "localhost", ...options });
    try { await once(socket, "secureConnect"); return socket.authorized; } finally { socket.destroy(); }
  };
  const authority = tls.createSecureContext({ ca: readFileSync(ca) });
  assert.equal(await connect({ secureContext: authority }), true);
  await assert.rejects(connect({}), { code: "UNABLE_TO_VERIFY_LEAF_SIGNATURE" });
  await assert.rejects(connect({ secureContext: authority, servername: "not-localhost.invalid" }), { code: "ERR_TLS_CERT_ALTNAME_INVALID" });
  if (process.platform !== "win32") for (const name of ["ca-key.pem", "server-key.pem"])  // Windows has no such bits
    assert.equal(statSync(path.join(folder, name)).mode & 0o777, 0o600, name);
});

/** A machine that only notes what it is told to run: the tests never touch the trust store of the one they run on. */
function runner(t, { env = {}, failAt, ...machine } = {}) {
  const ca = path.join(temporary(t), "the ca.pem"), commands = [];
  writeFileSync(ca, "a certificate");
  return { ca, commands, machine: {
    env: { DUPLOTRAIN_TEST_SYSTEM_CA: "1", GITHUB_ACTIONS: "true", RUNNER_ENVIRONMENT: "github-hosted", ...env },
    platform: "linux", root: false, ...machine,
    run(program, args) {
      commands.push([program, ...args]);
      if (commands.length === failAt) throw new Error(`${args.join(" ")} failed`);
    },
  } };
}

test("nothing is trusted but on a hosted Linux runner that asks for it", async t => {
  for (const other of [{ env: { DUPLOTRAIN_TEST_SYSTEM_CA: "0" } }, { env: { DUPLOTRAIN_TEST_SYSTEM_CA: undefined } },
    { env: { RUNNER_ENVIRONMENT: "self-hosted" } }, { env: { GITHUB_ACTIONS: "false" } }, { platform: "darwin" }]) {
    const { ca, commands, machine } = runner(t, other);
    await assert.rejects(withTrustIn(ca, () => assert.fail("went on without trust"), machine), /Only a GitHub-hosted Linux runner/);
    assert.deepEqual(commands, []);
  }
});

for (const fails of [false, true]) test(`the authority is trusted while the ${fails ? "failing " : ""}tests run, and no longer`, async t => {
  const { ca, commands, machine } = runner(t);
  const run = withTrustIn(ca, async () => {
    assert.equal(commands.length, 2);
    if (fails) throw new Error("the browser failed");
    return "done";
  }, machine);
  if (fails) await assert.rejects(run, /the browser failed/);
  else assert.equal(await run, "done");
  const anchor = commands[0].at(-1);
  assert.match(anchor, /^\/usr\/local\/share\/ca-certificates\/duplotrain-test-[\w-]+\.crt$/);
  assert.deepEqual(commands, [
    ["sudo", "-n", "install", "-m", "0644", "--", ca, anchor], ["sudo", "-n", "update-ca-certificates"],
    ["sudo", "-n", "rm", "-f", "--", anchor], ["sudo", "-n", "update-ca-certificates", "--fresh"],
  ]);
});

for (const [failAt, what] of [[1, "installing"], [2, "the first update"], [3, "removing"]]) test(`the trust store is made anew even if ${what} fails`, async t => {
  const { ca, commands, machine } = runner(t, { failAt });
  await assert.rejects(withTrustIn(ca, () => assert.equal(failAt, 3), machine), / failed$/);
  assert(commands.some(command => command[2] === "rm" && command.at(-1) === commands[0].at(-1)));
  assert.deepEqual(commands.at(-1), ["sudo", "-n", "update-ca-certificates", "--fresh"]);
});

test("root needs no sudo, and every run has a file of its own", async t => {
  const { ca, commands, machine } = runner(t, { root: true });
  for (let run = 0; run < 2; run++) await withTrustIn(ca, () => {}, machine);
  assert.deepEqual(commands.map(([program]) => program), Array(2).fill(["install", "update-ca-certificates", "rm", "update-ca-certificates"]).flat());
  const anchors = [0, 2, 4, 6].map(i => commands[i].at(-1));
  assert.deepEqual([anchors[0] === anchors[1], anchors[2] === anchors[3], anchors[0] === anchors[2]], [true, true, false]);
});
