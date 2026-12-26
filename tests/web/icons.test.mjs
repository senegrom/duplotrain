// The committed icons are what the page, the web manifest and scripts/export-icons.mjs say of them.
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import PAGE from "../../scripts/page-folder.cjs";

const read = name => readFileSync(path.join(PAGE, name));
/** Width, height, bits and colour type of a PNG: type 2 is colour without transparency. */
function header(png) {
  assert.equal(png.subarray(1, 4).toString(), "PNG");
  return [png.readUInt32BE(16), png.readUInt32BE(20), png[24], png[25]];
}

test("every picture has the size that its name says, and nothing to see through", () => {
  const pictures = readdirSync(path.join(PAGE, "icons")).filter(name => name.endsWith(".png"));
  assert.equal(pictures.length, 8);
  for (const name of pictures) {
    const size = Number(name.match(/-(\d+)-v\d+\.png$/)[1]);
    assert.deepEqual(header(read(`icons/${name}`)), [size, size, 8, 2], name);
  }
});

test("the favicon holds three sizes", () => {
  const icon = readdirSync(path.join(PAGE, "icons")).filter(name => name.endsWith(".ico")).map(name => read(`icons/${name}`));
  assert.equal(icon.length, 1);
  assert.deepEqual([...icon[0].subarray(0, 6)], [0, 0, 1, 0, 3, 0]);
  const sizes = [0, 1, 2].map(i => {
    const entry = icon[0].subarray(6 + 16 * i, 22 + 16 * i), at = entry.readUInt32LE(12), [size] = header(icon[0].subarray(at, at + entry.readUInt32LE(8)));
    assert.deepEqual([...entry.subarray(0, 2)], [size, size]);
    return size;
  });
  assert.deepEqual(sizes, [16, 32, 48]);
});

test("the page and the web manifest name icons that exist, each with its size", () => {
  const html = read("editor.html").toString(), links = [...html.matchAll(/<link rel="(?:icon|apple-touch-icon)"[^>]*>/g)].map(([link]) => link);
  const named = links.map(link => [link.match(/href="\.\/([^"]+)"/)[1], link.match(/sizes="([^"]+)"/)[1]]);
  named.push(...JSON.parse(read("manifest.webmanifest")).icons.map(({ src, sizes }) => [src.replace("./", ""), sizes]));
  assert.equal(named.length, 9);
  for (const [name, sizes] of named)
    if (name.endsWith(".png")) assert.equal(header(read(name)).slice(0, 2).join("x"), sizes, name);
    else assert.equal(sizes, "16x16 32x32 48x48");
});

test("the addresses that browsers try by themselves have the same icons", () => {
  const icons = readdirSync(path.join(PAGE, "icons")), find = part => read(`icons/${icons.find(name => name.includes(part))}`);
  assert(read("favicon.ico").equals(find("favicon")));
  assert(read("apple-touch-icon.png").equals(find("apple-180")));
});
