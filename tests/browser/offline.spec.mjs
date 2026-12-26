// The offline copy of the built site, in a profile of its own whose server is then really gone.
import { expect, test as base } from "@playwright/test";
import { once } from "node:events";
import net from "node:net";
import path from "node:path";
import { sha256 } from "../../scripts/common.mjs";
import { serve, siteUnderTest, temporaryFolder, withoutErrors } from "./hosts.mjs";
import { choose, failEngine, layouts, openSection, pieces, placeStraight, status, watchWorkers } from "./page.mjs";
import { localhostTls, withTrustIn } from "./tls.mjs";

/** `profile(current, use)` serves the files that `current()` names on localhost and opens a new browser on them.
 *
 *  Chromium takes http://localhost for a secure origin. WebKit does as the policy says there, too, and asks for all that
 *  the page loads over HTTPS. So it gets HTTPS, with a certificate that it really trusts, as on the real site. Only a
 *  runner that CI throws away is made to trust one (see tls.mjs): elsewhere WebKit skips these tests. */
const test = base.extend({
  folder: temporaryFolder,
  profile: async ({ playwright, browserName, folder }, use) => {
    test.skip(browserName === "webkit" && process.env.DUPLOTRAIN_TEST_SYSTEM_CA !== "1",
      "WebKit needs the test's certificate in the trust store of a CI runner (DUPLOTRAIN_TEST_SYSTEM_CA=1)");
    await use(async (current, action) => {
      const tls = browserName === "webkit" ? localhostTls(folder) : undefined, server = await serve(current, tls);
      const run = async () => {
        const context = await playwright[browserName].launchPersistentContext(path.join(folder, "profile"),
          { viewport: { width: 390, height: 844 }, hasTouch: true });
        const url = `http${tls ? "s" : ""}://localhost:${server.port}/`;
        try { await withoutErrors(context, () => action({ context, url, server })); } finally { await context.close(); }
      };
      try { await (tls ? withTrustIn(tls.ca, run) : run()); } finally { await server.stop(); }
    });
  },
});
const ready = (page, build = "") => expect(status(page)).toContainText(`Engine ready — runs in your browser · build ${build}`);
const offline = page => page.locator("#offline-status");
/** A file as the page gets it, from the network or from the offline copy. */
const fetched = (page, name) => page.evaluate(async name => {
  const response = await fetch(name, { cache: "no-store" });
  return response.ok && response.text();
}, name);

/** Takes the network away: the server has stopped and answers nobody, and Chromium is told that it is offline too.
 *  (WebKit's offline mode would also stop what the service worker answers.) */
async function disconnect(context, url, server, browserName) {
  await server.stop();
  const attempt = net.connect(Number(new URL(url).port), "127.0.0.1");
  await expect(once(attempt, "connect")).rejects.toThrow(/ECONNREFUSED/);
  if (browserName === "chromium") await context.setOffline(true);
}

test("the installed site starts again without a network, with the same session", async ({ profile, browserName }) => {
  const files = siteUnderTest();
  await profile(() => files, async ({ context, url, server }) => {
    const page = context.pages()[0] ?? await context.newPage();
    await page.goto(url);
    expect(await page.evaluate(() => window.isSecureContext)).toBe(true);
    await ready(page);
    // The opener of projects also reads the session that a failed engine hands out.
    const session = { format: "duplotrain-session/1", layout: layouts.circle, inventory: { curve: 15 }, stones: { stone_stop: 3 }, unlimited: false };
    await choose(page, "#projectfile", "confirmed-session.json", session);
    await expect(status(page)).toContainText("Opened project:");
    expect(await page.evaluate(() => S.snapshot)).toEqual(session);
    await openSection(page, "Version and offline access");
    await page.locator("#offline-install").click();
    await expect(offline(page)).toContainText(/Offline ready|failed|remain available/);  // whichever comes first
    await expect(offline(page)).toContainText("Offline ready");
    // A complete copy and a worker in charge of the page are two things, and a reload needs both.
    expect(await page.evaluate(async () => {
      const { active } = await navigator.serviceWorker.getRegistration();
      return [navigator.serviceWorker.controller?.state, active?.state];
    })).toEqual(["activated", "activated"]);
    await page.evaluate(() => saveSession());
    await disconnect(context, url, server, browserName);
    expect(await fetched(page, "./index.html")).toContain("duplotrain");
    await page.reload();
    await ready(page);
    expect(await page.evaluate(() => S.snapshot)).toEqual(session);
    await openSection(page, "Version and offline access");
    await expect(offline(page)).toContainText("Offline ready");
  });
});

/** The site under another build stamp: a version of its own, with every digest right. Each file is known under its
 *  exact address alone, so that the server never answers a request for an old version with a new one. */
function versionOf(files, build) {
  const worker = files.get("service-worker.js").toString();
  const value = name => JSON.parse(worker.match(new RegExp(`const ${name} = (.*);`))[1]), old = value("BUILD");
  const version = new Map([[".htaccess", files.get(".htaccess")]]);
  const assets = value("ASSETS").map(asset => {
    const url = asset.url.replace(old, build), content = files.get(asset.url.split("?")[0]);
    const stamped = /\.(js|html|css|webmanifest)(\?|$)/.test(url) ? Buffer.from(content.toString().replaceAll(old, build)) : content;
    version.set(url, stamped);
    return { url, bytes: stamped.length, sha256: sha256(stamped) };
  });
  const name = sha256(JSON.stringify(assets)).slice(0, 16);
  version.set("service-worker.js", worker.replace(/const BUILD = .*;/, `const BUILD = "${build}";`)
    .replace(/const VERSION = .*;/, `const VERSION = "${name}";`).replace(/const ASSETS = .*;/, () => `const ASSETS = ${JSON.stringify(assets)};`));
  return { build, name, files: version };
}

test("a tab left open over three updates still starts its own engine without a network", async ({ profile, browserName }) => {
  const files = siteUnderTest(), versions = ["ab000001", "ab000002", "ab000003", "ab000004"].map(build => versionOf(files, build));
  let current = versions[0];
  await profile(() => current.files, async ({ context, url, server }) => {
    await watchWorkers(context);
    const oldTab = context.pages()[0] ?? await context.newPage(), build = page => page.evaluate(() => window.duplotrainBuild);
    await oldTab.goto(url);
    await ready(oldTab, "ab000001");
    await placeStraight(oldTab);
    await expect(oldTab.locator("#undo")).toBeEnabled();
    const confirmed = await oldTab.evaluate(() => S.snapshot);
    await openSection(oldTab, "Version and offline access");
    await oldTab.locator("#offline-install").click();
    await expect(offline(oldTab)).toContainText("Offline ready");
    await oldTab.evaluate(async () => {
      await navigator.serviceWorker.ready;
      if (!navigator.serviceWorker.controller)
        await new Promise(resolve => navigator.serviceWorker.addEventListener("controllerchange", resolve, { once: true }));
    });
    // Another tab installs and applies three updates, as a user would.
    const newTab = await context.newPage();
    newTab.on("dialog", dialog => dialog.accept());
    await newTab.goto(url);
    await ready(newTab, "ab000001");
    for (current of versions.slice(1)) {
      await openSection(newTab, "Version and offline access");
      await newTab.locator("#offline-check").click();
      await newTab.locator("#offline-update").click();
      await ready(newTab, current.build);  // after its reload
      expect(await build(newTab)).toBe(current.build);
      expect(await build(oldTab)).toBe("ab000001");
      expect(await oldTab.evaluate(() => S.snapshot)).toEqual(confirmed);
    }
    // Both tabs said what they run when the last version took over: it kept the one before it and the old tab's.
    const kept = await newTab.evaluate(() => caches.keys());
    expect(versions.map(({ name }) => kept.some(cache => cache.endsWith(`:${name}`)))).toEqual([true, false, true, true]);
    await disconnect(context, url, server, browserName);
    expect(await fetched(oldTab, "./worker.js?v=ab000001")).toContain("ab000001");
    await failEngine(oldTab);
    await oldTab.getByRole("button", { name: "Restart engine and restore last confirmed session", exact: true }).tap();
    await expect(status(oldTab)).toContainText("Engine restarted");
    expect(await oldTab.evaluate(() => S.snapshot)).toEqual(confirmed);
    expect(await build(oldTab)).toBe("ab000001");
    await expect(pieces(oldTab)).toHaveCount(1);
  });
});
