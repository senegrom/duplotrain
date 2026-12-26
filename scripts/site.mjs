// The static web app, made from the page, the worker's scripts and the compiled engine:
//
//     index.html                      the editor, with boot.js ahead of its own scripts
//     editor*.js, editor.css          the editor's scripts and style
//     boot.js, worker.js              the worker bridge and the engine's worker
//     duplotrain-engine-<stamp>.wasm  the track engine, engine/duplotrain.wasm
//     engine-licence.txt              the licence of the library compiled into it
//     service-worker.js               the opt-in offline copy
//     icons/, manifest.webmanifest    favicon and installed-app identity
//     .htaccess                       the policy and the caching rules, for Apache hosts
//
// Everything is self-hosted: the running app asks no third party for anything.
//
// Names that stay (html, js) are served `no-cache`: every visit asks whether they changed,
// a cheap 304 if not. The engine is kept forever, and so MUST carry a stamp of the content in
// its name: under a flat name that rule would pin a stale engine in returning visitors' browsers.
import { mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import path from "node:path";
import { digestOf, readText, sha256 } from "./common.mjs";
import PAGE from "./page-folder.cjs";

const ROOT = path.join(import.meta.dirname, "..");
export const WEBAPP = path.join(ROOT, "webapp"), DIST = path.join(WEBAPP, "dist");

export const EDITOR_SCRIPTS = [
  "editor.js", "editor-geometry.js", "editor-projects.js", "editor-train.js", "editor-search.js", "editor-offline.js",
];

/** The page's files that the site does not take as they are: index.html is made from editor.html,
 *  favicon.ico and apple-touch-icon.png only answer what browsers ask the local editor unprompted,
 *  and duplotrain-icon.svg is the source of the icons. */
const NOT_SHIPPED = ["editor.html", "favicon.ico", "apple-touch-icon.png", "duplotrain-icon.svg"];
const TEXT = /\.(js|css|webmanifest)$/;

/** What the page may do: load from its own site and compile the engine. No inline script or style. */
export const POLICY = [
  "default-src 'self'", "script-src 'self' 'wasm-unsafe-eval'", "style-src 'self'", "img-src 'self'", "font-src 'self'",
  "connect-src 'self'", "worker-src 'self'", "object-src 'none'", "base-uri 'self'", "form-action 'self'",
  "frame-ancestors 'none'", "manifest-src 'self'", "upgrade-insecure-requests",
];

const HTACCESS = `\
# duplotrain: the track engine needs 'wasm-unsafe-eval' to be compiled.
# Scripts and styles stay external and same-origin: no 'unsafe-inline' at all.
<IfModule mod_headers.c>
  Header always set Content-Security-Policy "${POLICY.join("; ")}"

  # Mutable names (the page, scripts) revalidate on every visit so
  # engine fixes actually reach returning visitors; 304s make this cheap.
  # NEVER serve a flat-named artifact as immutable: it would pin a stale
  # engine in browser caches.
  Header set Cache-Control "no-cache"

  # Content-stamped artifacts may cache forever: a new build gets a new name.
  <FilesMatch "^duplotrain-engine-[0-9a-f]{8}\\.wasm$">
    Header set Cache-Control "public, max-age=31536000, immutable"
  </FilesMatch>
</IfModule>

AddType application/wasm .wasm
`;

/** `text` with each of `changes`, [what, instead], made wherever it stands; it must stand somewhere. */
function fill(name, text, changes) {
  for (const [what, instead] of changes) {
    if (!text.includes(what)) throw new Error(`${name} has lost its ${what.trim()}`);
    text = text.replaceAll(what, () => instead);
  }
  return text;
}

function indexPage(html, stamp, pages) {
  const charset = '<meta charset="utf-8">\n';
  // Browsers ignore frame-ancestors in a page.
  const policy = POLICY.filter(rule => !rule.startsWith("frame-ancestors")).join("; ");
  return fill("editor.html", html, [
    ["<!-- Worker boot is inserted here by the static build. -->", `<script src="./boot.js?v=${stamp}" defer></script>`],
    ...[...EDITOR_SCRIPTS, "editor.css"].map(name => [`./${name}"`, `./${name}?v=${stamp}"`]),
    ["<title>duplotrain editor</title>", "<title>duplotrain — DUPLO track designer</title>\n" +
      '<meta name="description" content="Design LEGO DUPLO train track layouts and let an exact-arithmetic solver ' +
      'close the loop. Runs entirely in your browser."/>'],
    ...(pages ? [[charset, `${charset}<meta http-equiv="Content-Security-Policy" content="${policy}">\n`]] : []),
  ]);
}

/** The offline copy's worker, with an exact list of what it serves rather than an open-ended cache. */
function serviceWorker(source, stamp, urls, files) {
  const assets = JSON.stringify(urls.map(url => {
    const content = files.get(url.split("?")[0]);
    return { url, bytes: Buffer.byteLength(content), sha256: sha256(content) };
  }));
  // The offline version is named by what the list serves: a change that the stamp does not cover (the
  // page's policy or title, the web manifest, the icons) must still install as a new version.
  return fill("service-worker.js", source,
    [["__BUILD__", stamp], ["__VERSION__", sha256(assets).slice(0, 16)], ["__ASSETS__", assets]]);
}

/** The site's build stamp and its files by name. `pages` puts the policy into the page as well, for hosts
 *  that cannot send headers (GitHub Pages). The other options name other sources, for the tests. */
export function makeSite({
  pages = false, page = PAGE, webapp = WEBAPP, engine = path.join(ROOT, "engine/duplotrain.wasm"),
} = {}) {
  const wasm = readFileSync(engine);
  if (!wasm.subarray(0, 4).equals(Buffer.from("\0asm")))
    throw new Error(`${engine} is not a WebAssembly file; run scripts/build-engine.mjs`);
  const read = (folder, names) => new Map(names.map(name => [name, readText(path.join(folder, name))]));
  const editor = read(page, [...EDITOR_SCRIPTS, "editor.css", "editor.html"]);
  const worker = read(webapp, ["boot.js", "worker.js", "service-worker.js"]);
  // From the content alone: one commit has one stamp on every platform.
  const stamp = digestOf([["duplotrain.wasm", wasm], ...editor, ...worker]).slice(0, 8);
  const engineName = `duplotrain-engine-${stamp}.wasm`;

  const files = new Map();
  for (const entry of readdirSync(page, { recursive: true, withFileTypes: true })) {
    const source = path.join(entry.parentPath, entry.name), name = path.relative(page, source).replaceAll("\\", "/");
    if (entry.isFile() && !NOT_SHIPPED.includes(name))
      files.set(name, TEXT.test(name) ? readText(source) : readFileSync(source));
  }
  const icons = [...files.keys()].filter(name => name.startsWith("icons/")).sort();
  files.set("index.html", indexPage(editor.get("editor.html"), stamp, pages));
  files.set(".htaccess", HTACCESS);
  files.set(engineName, wasm);
  files.set("engine-licence.txt", readText(path.join(ROOT, "engine/LICENSE-blood.txt")));
  files.set("boot.js", fill("boot.js", worker.get("boot.js"), [["__BUILD__", stamp]]));
  files.set("worker.js", fill("worker.js", worker.get("worker.js"), [["__ENGINE__", `./${engineName}`]]));
  files.set("service-worker.js", serviceWorker(worker.get("service-worker.js"), stamp, [
    "index.html", "manifest.webmanifest", engineName,
    ...[...EDITOR_SCRIPTS, "editor.css", "boot.js", "worker.js"].map(name => `${name}?v=${stamp}`), ...icons,
  ], files));
  return { stamp, files };
}

/** Writes the files over what is there, since OneDrive and Windows can hold a folder for a while, and then
 *  takes away what an older build left. */
export function writeSite(files, dist = DIST) {
  for (const [name, content] of files) {
    mkdirSync(path.dirname(path.join(dist, name)), { recursive: true });
    writeFileSync(path.join(dist, name), content);
  }
  const names = [...files.keys()];
  for (const found of readdirSync(dist, { recursive: true }).map(name => name.replaceAll("\\", "/"))) {
    if (!names.some(name => name === found || name.startsWith(`${found}/`)))
      rmSync(path.join(dist, found), { recursive: true, force: true });
  }
}
