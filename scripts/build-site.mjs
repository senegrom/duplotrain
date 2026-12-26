// Build the static web app into webapp/dist/: node scripts/build-site.mjs [--pages]
// --pages puts the security policy into the page too, for hosts that cannot send headers (GitHub Pages).
import { parseArgs } from "node:util";
import { DIST, makeSite, writeSite } from "./site.mjs";

const { stamp, files } = makeSite(parseArgs({ options: { pages: { type: "boolean" } } }).values);
writeSite(files);
const bytes = [...files.values()].reduce((sum, content) => sum + Buffer.byteLength(content), 0);
console.log(`${DIST} is ready: build ${stamp}, ${files.size} files, ${(bytes / 1e6).toFixed(1)} MB`);
