// The page's files stand in the program itself (desktop/page.blood): it hands out all of them as they are, and nothing else.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { after, before, test } from "node:test";
import { FILES, content, source, typeOf } from "../../scripts/build-page.mjs";
import { once, request, start } from "./program.mjs";

let program;
const get = path => once(program.port, request(program.port, "GET", path));
before(async () => { program = await start(); });
after(() => program.stop());

test("desktop/page.blood belongs to the page's files", () => {
  const written = readFileSync(new URL("../../desktop/page.blood", import.meta.url), "utf8").replaceAll("\r\n", "\n");
  assert.ok(written === source(), "the page has changed: run node scripts/build-page.mjs and build the program");
});

test("every file is handed out as it is", async () => {
  for (const name of FILES)
    for (const path of name === "editor.html" ? ["/", "/index.html", "//"] : [`/${name}`, `/${name}?v=1`, `//${name}`]) {
      const answer = await get(path);
      assert.deepEqual([path, answer.status, answer.headers["content-type"]], [path, 200, typeOf(name)]);
      const same = answer.body.equals(content(name)) || answer.body.toString().replaceAll("\r\n", "\n") === content(name).toString();
      assert.ok(answer.body.length > 0 && same, path);
    }
});

test("the page and its manifest name only files that there are", async () => {
  const { body } = await get("/");
  const named = [...body.toString().matchAll(/<(?:link[^>]*href|script[^>]*src)="\.\/([^"]+)"/g)].map(match => match[1]);
  assert.ok(named.includes("manifest.webmanifest"));
  named.push(...(JSON.parse((await get("/manifest.webmanifest")).body).icons.map(icon => icon.src.replace("./", ""))));
  assert.ok(named.length >= 10);
  for (const name of named) assert.ok(FILES.includes(name), name);
  // The names that browsers look for without being told are the same pictures.
  assert.ok(content("favicon.ico").equals(content("icons/duplotrain-favicon-v1.ico")));
  assert.ok(content("apple-touch-icon.png").equals(content("icons/duplotrain-apple-180-v1.png")));
});

for (const path of ["/icons/../editor.html", "/static/editor.html", "/editor.html", "/icons/duplotrain-app-192-v1.png/", "/ICONS/duplotrain-app-192-v1.png",
  "/icons/duplotrain-app-192-v2.png", "/duplotrain-icon.svg", "/duplotrain-icon.svg.bak", "/pyproject.toml", "/icons/duplotrain-app-192-v1.png/..", "/icons/", "/icons",
  "/%65ditor.js", "/?page", "/index.html?page", "/api/state", "editor.js", "/\xe9\xff"])
  test(`nothing else is: ${JSON.stringify(path)}`, async () => {
    const answer = await get(path);
    assert.deepEqual([answer.status, answer.headers["content-type"], answer.json.error], [404, "application/json", `no route ${path}`]);
  });
