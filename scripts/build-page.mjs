// Writes desktop/page.blood: the page's files as data, so that the program on the desktop is one file.
// Run it after every change to the page (node scripts/build-page.mjs); tests/desktop/page.test.mjs tells when it was forgotten.
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import PAGE from "./page-folder.cjs";

const TARGET = new URL("../desktop/page.blood", import.meta.url);
const TYPES = {
  html: "text/html; charset=utf-8", js: "text/javascript; charset=utf-8", css: "text/css; charset=utf-8",
  webmanifest: "application/manifest+json", ico: "image/x-icon", png: "image/png",
};
// The program hands out these files and no others.
export const FILES = [
  "editor.html", "editor.js", "editor-geometry.js", "editor-projects.js", "editor-train.js", "editor-search.js",
  "editor-offline.js", "editor.css", "manifest.webmanifest", "favicon.ico", "apple-touch-icon.png",
  "icons/duplotrain-favicon-v1.ico",
  ...["tab-16", "tab-32", "apple-152", "apple-167", "apple-180", "app-192", "app-512", "maskable-512"]
    .map(name => `icons/duplotrain-${name}-v1.png`),
];
export const typeOf = name => TYPES[name.split(".").pop()];

/** A file as it is handed out: line ends do not depend on how the repository was checked out. */
export function content(name) {
  const bytes = readFileSync(join(PAGE, name));
  return /text|json/.test(typeOf(name)) ? Buffer.from(bytes.toString("utf8").replaceAll("\r\n", "\n")) : bytes;
}

export function source() {
  const names = new Map();  // equal files are kept once
  const lines = FILES.map(name => {
    const data = content(name).toString("base64");
    if (!names.has(data)) names.set(data, `FILE_${names.size + 1}`);
    const paths = name === "editor.html" ? '"/" | "/index.html"' : `"/${name}"`;
    return `        ${paths} => .Some(("${typeOf(name)}", ${names.get(data)}))\n`;
  });
  return `/// The page's files, written by scripts/build-page.mjs.
namespace duplotrain.page

/// The type of what is handed out for a path, and its bytes in base64.
pub fn file(path: str) -> Option<(str, str)> {
    match path {
${lines.join("")}        _ => .None
    }
}

${[...names].map(([data, name]) => `const ${name}: str = "${data}"\n`).join("")}`;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) writeFileSync(TARGET, source());
