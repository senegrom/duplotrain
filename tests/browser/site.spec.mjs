// The built site alone: its engine in a worker, under the policy of the real site and over HTTPS as there.
import { expect } from "@playwright/test";
import { site as test } from "./hosts.mjs";
import {
  apply, downloaded, exported, failEngine, importLayout, layouts, left, openSection, own, owned, placeStraight, status,
  suggestions, watchWorkers,
} from "./page.mjs";

test("a design and its box outlive a reload, a forced fit included", async ({ page, editor }) => {
  await editor.open(page);
  await placeStraight(page);
  await expect(page.locator("#undo")).toBeEnabled();
  await own(page, { straight: 17 });
  await expect(left(page, "straight")).toHaveText("16/");
  const saved = await exported(page);
  expect(saved.placements.map(placement => placement.piece)).toEqual(["straight"]);
  await page.reload();
  await expect(status(page)).toContainText("Engine ready");
  await expect(owned(page, "straight")).toHaveValue("17");
  await expect(left(page, "straight")).toHaveText("16/");
  expect(await exported(page)).toEqual(saved);
  const forced = { ...saved, links: [[0, 0, 0, 1]] };  // its two ends, 128 mm apart
  await importLayout(page, forced);
  await expect(status(page)).toContainText("not exactly closed");
  await expect(page.locator("#save-status")).toContainText("Autosaved");
  expect(await exported(page)).toEqual(forced);
  await page.reload();
  await expect(status(page)).toContainText("not exactly closed");
  expect(await exported(page)).toEqual(forced);
});

// Reversing loops stay allowed: without them the editor would answer a ring from a template, and not search.
for (const { name, layout, box, slop = 0, found, closed, links } of [
  { name: "a half circle", layout: "half circle", box: { curve: 12, straight: 4 }, found: 8, closed: { curve: 12 }, links: 12 },
  // Down from the ramp's height: over a crest, down the second ramp and round the six curves back.
  { name: "a climb", layout: "half circle and a ramp", box: { curve: 12, straight: 4 }, slop: 1, closed: { curve: 12, ramp: 2, span: 2 }, links: 16 },
  // Beyond what the exact tables of a search reach.
  { name: "a long hook", layout: "long hook", box: { curve: 16, straight: 12 }, slop: 1, closed: { curve: 16, straight: 4 }, links: 20 },
]) test(`the worker's search closes ${name} and leaves what was built`, async ({ page, editor }) => {
  const { placements } = layouts[layout], used = piece => placements.filter(placement => placement.piece === piece).length;
  await editor.open(page);
  await importLayout(page, layouts[layout]);
  await own(page, box);
  for (const [piece, count] of Object.entries(box)) await expect(left(page, piece)).toHaveText(`${count - used(piece)}/`);
  await openSection(page, "Search settings");
  await page.locator("#reversing").check();
  await page.locator("#slop").fill(String(slop));
  await page.locator("#solve").tap();
  await expect(status(page)).toContainText(`${found ?? ""} alternative(s) found`);
  if (found) await expect(suggestions(page)).toHaveCount(found);
  expect(await page.evaluate(() => visibleCandidates().every(({ preview }) => preview.format === "duplotrain-preview/1"))).toBe(true);
  await apply(page);
  await expect(status(page)).toContainText("Connectors closed");
  const result = await exported(page), counts = {};
  for (const { piece } of result.placements) counts[piece] = (counts[piece] ?? 0) + 1;
  expect(counts).toEqual(closed);
  expect(result.links).toHaveLength(links);
  expect(result.placements.slice(0, placements.length)).toEqual(placements);
});

test("a forced fit adds its gap to the one that was there", async ({ page, editor }) => {
  const base = layouts["two quarter circles, forced"];
  await editor.open(page);
  await importLayout(page, base);
  await expect(status(page)).toContainText("2 open end(s). Forced fit: 5.000 mm");
  await own(page, { curve: 12, straight: 4 });
  await openSection(page, "Search settings");
  await page.locator("#reversing").check();
  await page.locator("#slop").fill("5");
  await page.locator("#solve").tap();
  await expect(status(page)).toContainText("8 alternative(s) found");
  await expect(suggestions(page)).toHaveCount(8);
  await expect(suggestions(page).first()).toContainText("forced 5");
  await apply(page);
  await expect(status(page)).toContainText("Forced fit");
  const forced = await exported(page);
  expect([forced.placements.length, forced.links.length]).toEqual([12, 12]);
  expect(forced.placements.slice(0, 6)).toEqual(base.placements);
  const gaps = await page.evaluate(() => S.layout.joint_issues.map(joint => joint.gap_mm));
  expect(gaps).toHaveLength(2);
  expect(gaps[0] + gaps[1]).toBeCloseTo(10, 6);
});

test("an engine that fails hands out the last session and starts again with it", async ({ page, editor }) => {
  await watchWorkers(page);
  await editor.open(page);
  await importLayout(page, layouts["closed bridge"]);
  const confirmed = await page.evaluate(() => S.snapshot);
  await failEngine(page);
  const { text } = await downloaded(page, () =>
    page.getByRole("button", { name: "Download last confirmed session", exact: true }).tap());
  expect(JSON.parse(text)).toEqual(confirmed);
  await page.getByRole("button", { name: "Restart engine and restore last confirmed session", exact: true }).tap();
  await expect(status(page)).toContainText("Engine restarted");
  expect(await page.evaluate(() => S.snapshot)).toEqual(confirmed);
});
