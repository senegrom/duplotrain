// Export the icon's drawing, duplotrain-icon.svg, as the PNG and ICO files that browsers and home screens take:
// node scripts/export-icons.mjs [FOLDER], after `npm ci` and `npx playwright install chromium`.
// Without FOLDER they replace the committed ones beside the drawing. Nothing else needs this script.
import { chromium } from "@playwright/test";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import PAGE from "./page-folder.cjs";

/** Part of every icon's address, since browsers keep icons for long. A new drawing needs a new version here, in the page,
 *  in manifest.webmanifest and in the local editor's list of files. */
const VERSION = "v1";
const SIZES = { "tab-16": 16, "tab-32": 32, "apple-152": 152, "apple-167": 167, "apple-180": 180, "app-192": 192, "app-512": 512 };

const folder = process.argv[2] ?? PAGE, drawing = readFileSync(path.join(PAGE, "duplotrain-icon.svg"), "utf8");
const browser = await chromium.launch(), page = await browser.newPage();

/** The drawing as an opaque PNG of `size` times `size` pixels, with a margin in the green of its edge. */
async function picture(size, margin = 0) {
  await page.setViewportSize({ width: size, height: size });
  await page.setContent(`<style>body { margin: ${margin}px; background: #163e32 } svg { display: block; width: 100%; height: auto }</style>${drawing}`);
  return page.screenshot();
}
/** An ICO file: a head, an entry of 16 bytes for each PNG, and the PNGs. */
function ico(pictures) {
  let at = 6 + 16 * pictures.length;
  const entries = pictures.map(([size, png]) => {
    const entry = Buffer.from([size, size, 0, 0, 1, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    entry.writeUInt32LE(png.length, 8);
    entry.writeUInt32LE(at, 12);
    at += png.length;
    return entry;
  });
  return Buffer.concat([Buffer.from([0, 0, 1, 0, pictures.length, 0]), ...entries, ...pictures.map(([, png]) => png)]);
}
const save = (name, content) => writeFileSync(path.join(folder, name), content);

mkdirSync(path.join(folder, "icons"), { recursive: true });
for (const [name, size] of Object.entries(SIZES)) save(`icons/duplotrain-${name}-${VERSION}.png`, await picture(size));
// The system cuts a shape of its own out of this one. All of the drawing lies in the circle that every shape keeps,
// 80 % of the width: half its diagonal, 280 * sqrt(2) / 2, is less than 512 * 0.4.
save(`icons/duplotrain-maskable-512-${VERSION}.png`, await picture(512, 116));
const favicon = ico([[16, await picture(16)], [32, await picture(32)], [48, await picture(48)]]);
save(`icons/duplotrain-favicon-${VERSION}.ico`, favicon);
// The addresses that browsers try without being told to.
save("favicon.ico", favicon);
save("apple-touch-icon.png", await picture(180));
await browser.close();
console.log(`The icons are in ${folder}`);
