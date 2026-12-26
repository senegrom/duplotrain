// The two hosts of the editor that the browser tests run on: the program on this machine, which serves the page and
// answers it, and the built site, whose engine runs in the page. `local` and `site` are Playwright's `test` for each.
import { test as base, expect } from "@playwright/test";
import { spawn } from "node:child_process";
import { once } from "node:events";
import { mkdtempSync, readdirSync, readFileSync, rmSync } from "node:fs";
import http from "node:http";
import https from "node:https";
import { tmpdir } from "node:os";
import path from "node:path";
import { words } from "../../scripts/common.mjs";
import { makeSite } from "../../scripts/site.mjs";
import { localhostTls } from "./tls.mjs";

/** The command that starts the program: $DUPLOTRAIN, or the one built into the repository's folder. */
const PROGRAM = process.env.DUPLOTRAIN ? words(process.env.DUPLOTRAIN) :
  [path.join(import.meta.dirname, "../..", process.platform === "win32" ? "duplotrain.exe" : "duplotrain")];

/** The local editor: the program in a process of its own, and its API as another client of it sees it. */
class LocalEditor {
  async start(port = 0) {
    const [command, ...first] = PROGRAM;
    this.process = spawn(command, [...first, "gui", "--no-browser", "--port", String(port)], { stdio: ["ignore", "pipe", "inherit"] });
    this.url = await new Promise((resolve, reject) => {
      let told = "";
      this.process.stdout.setEncoding("utf8").on("data", text => {
        told += text;
        const address = told.match(/http:\/\/127\.0\.0\.1:\d+\//);
        if (address) resolve(address[0]);
      });
      this.process.on("error", error => reject(new Error(`Cannot start the editor (${error.message}). Build the program, or name its command in DUPLOTRAIN.`)));
      this.process.on("exit", code => reject(new Error(`The editor ended with ${code} and named no address: ${told}`)));
    });
    return this;
  }
  async stop() {
    if (this.process.exitCode !== null || this.process.signalCode !== null) return;
    const ended = once(this.process, "exit");
    this.process.kill();
    await ended;
  }
  /** A new program at the same address, which knows nothing of what the old one held. */
  async restart() {
    await this.stop();
    await this.start(new URL(this.url).port);
  }
  /** Opens the page and waits until it has the program's state, has looked for an autosave and has made one. */
  async open(page, file = "") {
    await page.goto(this.url + file);
    await page.waitForFunction(() => S !== null && !apiBusy && recoveryAttempted);
    await page.evaluate(() => saveSession());
  }
  async ask(route, body = {}) {
    const response = await fetch(new URL(route, this.url), {
      method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body),
    });
    const answer = await response.json();
    if (!response.ok) throw new Error(`${route}: ${answer.error}`);
    return answer;
  }
  state() { return this.ask("/api/state"); }
  async snapshot() { return (await this.state()).snapshot; }
  async pieces() { return (await this.snapshot()).layout.placements.map(placement => placement.piece); }
  /** An edit by another client than the page. */
  async edit(route, body) { return this.ask(route, { ...body, revision: (await this.state()).revision }); }
  /** Puts something else in the session: any of its layout, inventory, stones and unlimited. */
  async set(changes) { return this.edit("/api/restore", { data: { ...await this.snapshot(), ...changes } }); }
}

/** The files of the site under test: those in $DUPLOTRAIN_STATIC_DIST, or a site made from the sources here. */
export function siteUnderTest() {
  const dist = process.env.DUPLOTRAIN_STATIC_DIST;
  if (dist) return new Map(readdirSync(dist, { recursive: true, withFileTypes: true }).filter(entry => entry.isFile())
    .map(entry => path.join(entry.parentPath, entry.name)).map(file => [path.relative(dist, file).replaceAll("\\", "/"), readFileSync(file)]));
  // On CI the tests are to hold for the very files that are published, not for others like them.
  if (process.env.CI) throw new Error("DUPLOTRAIN_STATIC_DIST must name the folder with the built site");
  return makeSite({ pages: true }).files;
}

const TYPES = {
  html: "text/html; charset=utf-8", js: "text/javascript", css: "text/css", webmanifest: "application/manifest+json",
  wasm: "application/wasm", png: "image/png", ico: "image/x-icon",
};

/** Serves the files that `current()` names, under the policy of their .htaccess. No answer may be kept by the browser:
 *  what is there without the server comes from the offline copy. A name may hold a query, and is then only found with it. */
export async function serve(current, tls) {
  const answer = (request, response) => {
    const files = current(), name = request.url.slice(1) || "index.html", bare = name.split("?")[0];
    const content = files.get(name) ?? files.get(bare);
    response.writeHead(content === undefined ? 404 : 200, {
      "Content-Type": TYPES[bare.split(".").at(-1)] ?? "text/plain",
      "Content-Security-Policy": files.get(".htaccess").toString().match(/Content-Security-Policy "([^"\n]+)"/)[1],
      "Cache-Control": "no-store",
    }).end(content);
  };
  const server = tls ? https.createServer({ key: tls.key, cert: tls.cert, minVersion: "TLSv1.2" }, answer) : http.createServer(answer);
  await once(server.listen(0, "127.0.0.1"), "listening");
  return {
    port: server.address().port,
    async stop() {
      if (!server.listening) return;
      server.closeAllConnections();
      await once(server.close(), "close");
    },
  };
}

/** Runs `action`, and fails if a page of the context met an error that none of its scripts caught. Whatever the test
 *  fails for, the requests without an answer are named: a page that lacks one of its scripts fails in many ways. */
export async function withoutErrors(context, action) {
  const errors = [], unanswered = [];
  let failed = true;
  context.on("weberror", error => errors.push(error.error()));
  context.on("requestfailed", request => unanswered.push(`${request.url()}: ${request.failure()?.errorText}`));
  try {
    await action();
    expect(errors).toEqual([]);
    failed = base.info().errors.length > 0;
  } finally {
    if (failed) console.log("Requests without an answer:", unanswered);
  }
}

/** A folder that is gone after `use`. */
export async function temporaryFolder({}, use) {
  const folder = mkdtempSync(path.join(tmpdir(), "duplo-browser-"));
  await use(folder);
  rmSync(folder, { recursive: true, force: true, maxRetries: 10 });
}

const test = base.extend({
  noErrors: [({ context }, use) => withoutErrors(context, use), { auto: true }],
});

export const local = test.extend({
  isMobile: true,
  editor: async ({}, use) => {
    const editor = await new LocalEditor().start();
    try { await use(editor); } finally { await editor.stop(); }
  },
});

export const site = test.extend({
  // Over HTTPS as the real site, since the policy upgrades insecure requests.
  ignoreHTTPSErrors: true,
  certificates: [temporaryFolder, { scope: "worker" }],
  address: [async ({ certificates }, use) => {
    const files = siteUnderTest(), server = await serve(() => files, localhostTls(certificates));
    await use(`https://127.0.0.1:${server.port}/`);
    await server.stop();
  }, { scope: "worker" }],
  editor: async ({ address }, use) => use({
    async open(page) {
      await page.goto(address);
      await expect(page.locator("#status")).toContainText("Engine ready");
    },
  }),
});
