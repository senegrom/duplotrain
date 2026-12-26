// The static build: one stamp for all that the page runs, an exact list for the offline copy, a strict policy.
import assert from "node:assert/strict";
import { copyFileSync, cpSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { readText, sha256 } from "../../scripts/common.mjs";
import PAGE from "../../scripts/page-folder.cjs";
import { EDITOR_SCRIPTS, makeSite, POLICY, WEBAPP, writeSite } from "../../scripts/site.mjs";

const WORKER = ["boot.js", "worker.js", "service-worker.js"];

function temporary(t) {
  const folder = mkdtempSync(path.join(tmpdir(), "duplo-site-"));
  t.after(() => rmSync(folder, { recursive: true, force: true }));
  return folder;
}
/** A copy of the site's sources that a test may change, with a stand-in for the engine. */
function copyOfSources(t) {
  const folder = temporary(t);
  const from = { page: path.join(folder, "page"), webapp: path.join(folder, "webapp"), engine: path.join(folder, "engine.wasm") };
  cpSync(PAGE, from.page, { recursive: true });
  mkdirSync(from.webapp);
  for (const name of WORKER) copyFileSync(path.join(WEBAPP, name), path.join(from.webapp, name));
  writeFileSync(from.engine, "\0asm a stand-in");
  return from;
}
const change = (file, edit) => writeFileSync(file, edit(readFileSync(file, "utf8")));
const text = (site, name) => site.files.get(name).toString();
/** A site in short: its stamp and a digest of each file. Two sites as they are must not be compared: where they differ,
 *  node:assert describes the difference between a megabyte and another, and takes gigabytes for that. */
const digests = site => [site.stamp, ...[...site.files].map(([name, content]) => `${name} ${sha256(content)}`)];
const engines = site => [...site.files.keys()].filter(name => name.endsWith(".wasm"));
/** The offline copy's version and the list of what it serves, as the service worker holds them. */
function offline(site) {
  const source = text(site, "service-worker.js"), value = name => JSON.parse(source.match(new RegExp(`const ${name} = (.*);`))[1]);
  return { build: value("BUILD"), version: value("VERSION"), assets: value("ASSETS") };
}

for (const pages of [false, true]) test(`the ${pages ? "Pages" : "plain"} build takes the page's own files and adds only the worker's boot`, () => {
  const site = makeSite({ pages }), html = text(site, "index.html"), stamp = `?v=${site.stamp}"`;
  assert(!html.includes("<script>") && !html.includes("<style"));
  const scripts = [...html.matchAll(/<script src="([^"]+)" defer>/g)].map(match => match[1]);
  assert.deepEqual(scripts, ["boot.js", ...EDITOR_SCRIPTS].map(name => `./${name}?v=${site.stamp}`));
  assert(html.includes(`href="./editor.css${stamp}`));
  assert.equal(html.includes('http-equiv="Content-Security-Policy"'), pages);
  for (const name of [...EDITOR_SCRIPTS, "editor.css"]) assert(text(site, name) === readText(path.join(PAGE, name)), name);
  assert(text(site, "boot.js").includes(`window.duplotrainBuild = "${site.stamp}";`));
  assert(text(site, "worker.js").includes(`"./duplotrain-engine-${site.stamp}.wasm"`));
  assert(text(site, "engine-licence.txt").includes("MIT License"));
  for (const [name, content] of site.files) assert(!/__[A-Z]+__/.test(name.endsWith(".js") ? content.toString() : ""), name);
});

test("the page loads the scripts that the build knows, and one of them owns the state", () => {
  const names = [...readText(path.join(PAGE, "editor.html")).matchAll(/<script src="\.\/([^"?]+)" defer><\/script>/g)];
  assert.deepEqual(names.map(match => match[1]), EDITOR_SCRIPTS);
  const all = EDITOR_SCRIPTS.map(name => readText(path.join(PAGE, name))).join("");
  assert.equal(all.split("let S = null;").length, 2);
  assert.equal(all.split('document.addEventListener("DOMContentLoaded"').length, 2);
});

test("a second build of the same sources is the same site", t => {
  const from = copyOfSources(t);
  assert.deepEqual(digests(makeSite(from)), digests(makeSite(from)));
});

test("whatever the page runs changes the stamp, and with it the engine's name", t => {
  const from = copyOfSources(t), seen = new Set([makeSite(from).stamp]);
  const files = [...[...EDITOR_SCRIPTS, "editor.css", "editor.html"].map(name => path.join(from.page, name)),
    ...WORKER.map(name => path.join(from.webapp, name)), from.engine];
  for (const file of files) {
    change(file, content => `${content}\n`);
    const site = makeSite(from);
    assert(!seen.has(site.stamp), file);
    seen.add(site.stamp);
    assert.deepEqual(engines(site), [`duplotrain-engine-${site.stamp}.wasm`]);
    assert(offline(site).assets.every(asset => ![...seen].some(stamp => stamp !== site.stamp && asset.url.includes(stamp))));
  }
});

test("a byte that moves from one script to the next changes the stamp", t => {
  const from = copyOfSources(t), before = makeSite(from).stamp;
  const [first, second] = EDITOR_SCRIPTS.map(name => path.join(from.page, name)), last = readFileSync(first, "utf8").at(-1);
  change(first, content => content.slice(0, -1));
  change(second, content => last + content);
  assert.notEqual(makeSite(from).stamp, before);
});

test("the offline list holds every file the app needs, with its exact bytes", () => {
  const site = makeSite({ pages: true }), { build, version, assets } = offline(site), urls = assets.map(asset => asset.url);
  assert.equal(build, site.stamp);
  assert.equal(version, sha256(JSON.stringify(assets)).slice(0, 16));
  assert.equal(new Set(urls).size, urls.length);
  for (const { url, bytes, sha256: digest } of assets) {
    assert(!/^\/|^\w+:|\.\./.test(url), url);
    const content = site.files.get(url.split("?")[0]);
    assert.equal(Buffer.byteLength(content), bytes, url);
    assert.equal(sha256(content), digest, url);
  }
  for (const name of ["index.html", "manifest.webmanifest", `duplotrain-engine-${build}.wasm`]) assert(urls.includes(name), name);
  for (const name of [...EDITOR_SCRIPTS, "editor.css", "boot.js", "worker.js"]) assert(urls.includes(`${name}?v=${build}`), name);
  // An installed app offline still shows its icons: every one the build ships, and so every one that the page
  // and the web manifest name.
  const icons = readdirSync(path.join(PAGE, "icons")).map(name => `icons/${name}`);
  const named = [...JSON.parse(text(site, "manifest.webmanifest")).icons.map(icon => icon.src),
    ...[...text(site, "index.html").matchAll(/<link rel="(?:icon|apple-touch-icon)" href="([^"]+)"/g)].map(match => match[1])];
  assert(icons.length >= 9 && named.length >= 9);
  for (const name of [...icons, ...named]) assert(urls.includes(name.replace("./", "")), name);
  assert(!urls.some(url => url.includes("api/")));
});

test("icons that only the local editor serves stay out of the site", () => {
  const { files } = makeSite();
  for (const name of ["favicon.ico", "apple-touch-icon.png", "duplotrain-icon.svg", "editor.html"]) assert(!files.has(name), name);
});

test("a change that the stamp does not cover still names a new offline version", t => {
  const from = copyOfSources(t), before = makeSite({ ...from, pages: true });
  const plain = makeSite(from);
  change(path.join(from.page, "manifest.webmanifest"), content => content.replace("duplotrain", "duplotrain!"));
  const other = makeSite({ ...from, pages: true });
  assert.equal(new Set([before, plain, other].map(site => site.stamp)).size, 1);
  assert.equal(new Set([before, plain, other].map(site => offline(site).version)).size, 3);
});

test("a checkout with CRLF lines makes the same site", t => {
  const from = copyOfSources(t), before = makeSite(from);
  for (const folder of [from.page, from.webapp]) for (const name of readdirSync(folder))
    if (/\.(js|css|html|webmanifest)$/.test(name)) change(path.join(folder, name), content => content.replace(/\r?\n/g, "\r\n"));
  assert.deepEqual(digests(makeSite(from)), digests(before));
});

test("a marker lost from a source fails the build", t => {
  for (const [folder, name, marker] of [["page", "editor.html", "<!-- Worker boot"], ["webapp", "boot.js", "__BUILD__"],
    ["webapp", "worker.js", "__ENGINE__"], ["webapp", "service-worker.js", "__VERSION__"]]) {
    const from = copyOfSources(t);
    change(path.join(from[folder], name), content => content.replaceAll(marker, "gone"));
    assert.throws(() => makeSite(from), new RegExp(`${name} has lost its`));
  }
});

test("a file that is no engine fails before anything is written", t => {
  const from = copyOfSources(t);
  writeFileSync(from.engine, "version https://git-lfs.github.com/spec/v1");
  assert.throws(() => makeSite(from), /not a WebAssembly file/);
});

test("the folder holds the new site and nothing of an older one", t => {
  const dist = temporary(t), { files } = makeSite();
  const old = ["duplotrain-engine-00000000.wasm", "icons/duplotrain-app-64-v0.png", "pyodide-0.27.7/pyodide.js", "adapter.py", "index.html"];
  for (const name of old) {
    mkdirSync(path.dirname(path.join(dist, name)), { recursive: true });
    writeFileSync(path.join(dist, name), "old");
  }
  writeSite(files, dist);
  const found = readdirSync(dist, { recursive: true, withFileTypes: true }).filter(entry => entry.isFile())
    .map(entry => path.relative(dist, path.join(entry.parentPath, entry.name)).replaceAll("\\", "/"));
  assert.deepEqual(found.sort(), [...files.keys()].sort());
  for (const name of found) assert(readFileSync(path.join(dist, name)).equals(Buffer.from(files.get(name))), name);
  assert(!existsSync(path.join(dist, "pyodide-0.27.7")));
});

test("the policy allows nothing inline and nothing from elsewhere, and the page needs neither", () => {
  assert(!/unsafe-inline|data:|https?:|\*/.test(POLICY.join()));
  const site = makeSite({ pages: true }), inPage = text(site, "index.html").match(/Policy" content="([^"]+)"/)[1];
  assert(text(site, ".htaccess").includes(`Content-Security-Policy "${POLICY.join("; ")}"`));
  assert.equal(inPage, POLICY.filter(rule => rule !== "frame-ancestors 'none'").join("; "));  // no use in a page
  assert(!/\sstyle=|<style/.test(readText(path.join(PAGE, "editor.html"))));
});
