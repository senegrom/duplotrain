// Certificates that live for one test run, and trust in them on a throwaway CI machine.
import { execFileSync } from "node:child_process";
import { randomUUID } from "node:crypto";
import { chmodSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";

/** A certificate for localhost, issued by an authority made for it, both good for a day: `key` and `cert` for a
 *  server, and `ca`, the authority's file. All files stay in `folder`, which the caller removes afterwards.
 *  Nothing trusts the authority yet, and nobody has to look away from certificate errors. */
export function localhostTls(folder) {
  const [ca, caKey, cert, key, request, extensions] =
    ["ca.pem", "ca-key.pem", "server.pem", "server-key.pem", "server.csr", "server.ext"].map(name => path.join(folder, name));
  const openssl = (...args) => execFileSync("openssl", args, { stdio: "pipe", timeout: 30_000 });
  writeFileSync(extensions, `\
basicConstraints=critical,CA:FALSE
keyUsage=critical,digitalSignature,keyEncipherment
extendedKeyUsage=serverAuth
subjectAltName=DNS:localhost,IP:127.0.0.1
`);
  openssl("req", "-x509", "-newkey", "rsa:2048", "-sha256", "-nodes", "-keyout", caKey, "-out", ca, "-days", "1",
    "-subj", "/CN=DUPLOTRAIN ephemeral browser-test CA", "-addext", "basicConstraints=critical,CA:TRUE,pathlen:0",
    "-addext", "keyUsage=critical,keyCertSign,cRLSign");
  openssl("req", "-new", "-newkey", "rsa:2048", "-sha256", "-nodes", "-keyout", key, "-out", request, "-subj", "/CN=localhost");
  openssl("x509", "-req", "-in", request, "-CA", ca, "-CAkey", caKey, "-set_serial", "1", "-out", cert, "-days", "1",
    "-sha256", "-extfile", extensions);
  for (const secret of [caKey, key]) chmodSync(secret, 0o600);
  return { key: readFileSync(key), cert: readFileSync(cert), ca };
}

/** Runs `action` while this machine's own trust store holds the authority in the file `ca`.
 *
 *  WebKit's release builds take no authority from a variable, so the system's store must hold it. That is done only
 *  where somebody asks for it on a machine that is thrown away, a Linux runner hosted by GitHub: never on anybody's
 *  own machine. The authority goes again whatever happens. The last argument stands for the machine, for the tests. */
export async function withTrustIn(ca, action, { env = process.env, platform = process.platform,
  root = process.geteuid?.() === 0, run = execFileSync } = {}) {
  if (env.DUPLOTRAIN_TEST_SYSTEM_CA !== "1" || env.GITHUB_ACTIONS !== "true" || env.RUNNER_ENVIRONMENT !== "github-hosted" ||
      platform !== "linux")
    throw new Error("Only a GitHub-hosted Linux runner that asks for it (DUPLOTRAIN_TEST_SYSTEM_CA=1) is made to trust " +
      "a test certificate. Nothing was installed.");
  const system = (...command) => {
    const [program, ...args] = root ? command : ["sudo", "-n", ...command];
    run(program, args, { stdio: "pipe", timeout: 60_000 });
  };
  const anchor = `/usr/local/share/ca-certificates/duplotrain-test-${randomUUID()}.crt`;
  try {
    system("install", "-m", "0644", "--", ca, anchor);  // the certificate, never a key
    system("update-ca-certificates");
    return await action();
  } finally {
    try { system("rm", "-f", "--", anchor); } finally { system("update-ca-certificates", "--fresh"); }
  }
}
