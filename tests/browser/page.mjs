// What the browser tests do with the editor's page again and again. The built site forbids `eval`, which
// page.waitForFunction needs: whatever runs there too waits for what the page shows.
import { expect } from "@playwright/test";
import { readFileSync } from "node:fs";
import path from "node:path";

const data = (...names) => path.join(import.meta.dirname, ...names);
/** Saved layouts by name, and a bridge with a gap of 24 pieces, before and after it was closed. */
export const layouts = {
  ...JSON.parse(readFileSync(data("layouts.json"), "utf8")),
  "bridge with a gap": JSON.parse(readFileSync(data("../fixtures/bridge-gap.json"), "utf8")),
  "closed bridge": JSON.parse(readFileSync(data("../fixtures/bridge-completed.json"), "utf8")),
};
/** A layout of single pieces with nothing joined, each [piece, x, y, z, heading in steps of 15 degrees]. */
export const loose = (...placements) => ({
  format: "duplotrain-layout/1", links: [], accessories: [],
  placements: placements.map(([piece, x = "0", y = "0", z = "0", heading = 0]) =>
    ({ piece, frame: { x: [x, "0", "0", "0"], y: [y, "0", "0", "0"], z: [z, "0", "0", "0"], heading } })),
});

export const status = page => page.locator("#status");
/** The layout's pieces, as the page lists them for the keyboard. */
export const pieces = page => page.locator("#piece-select option");
export const suggestions = page => page.locator(".cand");
export const variant = (page, piece, label) => page.locator(`[data-piece-id="${piece}"]`).getByRole("button", { name: label });
/** A piece's number in the box: the field with how many are owned, and the text with how many are left. */
export const owned = (page, piece) => page.locator(`[data-piece-id="${piece}"] input`);
export const left = (page, piece) => page.locator(`[data-piece-id="${piece}"] .count`);

/** Says how many of each piece are in the box, one after the other: an edit is dropped while another is on its way. */
export async function own(page, counts) {
  for (const [piece, count] of Object.entries(counts)) {
    await owned(page, piece).fill(String(count));
    await owned(page, piece).press("Tab");
    await expect(page.locator("body")).not.toHaveClass(/busy/);
    await expect(owned(page, piece)).toHaveValue(String(count));
  }
}

/** Opens the sidebar's section of this title, unless it is open. */
export async function openSection(page, title) {
  const summary = page.locator("summary", { hasText: new RegExp(`^${title}$`) });
  if (await summary.locator("..").getAttribute("open") === null) await summary.click();
}

/** Taps the canvas where a point of the layout is drawn. */
export async function tapAt(page, x, y) {
  const [screenX, screenY] = await page.evaluate(([x, y]) => worldToScreen(x, y), [x, y]);
  await page.locator("#canvas").scrollIntoViewIfNeeded();
  const box = await page.locator("#canvas").boundingBox();
  await page.touchscreen.tap(box.x + screenX, box.y + screenY);
}

export async function placeStraight(page) {
  await variant(page, "straight", "ahead").tap();
  const { x, y, width, height } = await page.locator("#canvas").boundingBox();
  await page.touchscreen.tap(x + width / 2, y + height / 2);
  await expect(pieces(page)).toHaveCount(1);
}

/** Gives a file to one of the page's file inputs. */
export const choose = (page, input, name, content) =>
  page.locator(input).setInputFiles({ name, mimeType: "application/json", buffer: Buffer.from(JSON.stringify(content)) });

export async function importLayout(page, layout) {
  await choose(page, "#importfile", "layout.json", layout);
  await expect(pieces(page)).toHaveCount(layout.placements.length);
}

/** The name and the text of the file that the page hands out after `action`. */
export async function downloaded(page, action) {
  const [download] = await Promise.all([page.waitForEvent("download"), action()]);
  return { name: download.suggestedFilename(), text: readFileSync(await download.path(), "utf8") };
}
export const exported = async page => JSON.parse((await downloaded(page, () => page.locator("#export").tap())).text);

/** Applies the suggestion in this place of the page shown, which takes a preview first. */
export async function apply(page, place = 0) {
  const card = suggestions(page).nth(place);
  await card.getByRole("button", { name: "Preview", exact: true }).tap();
  await card.getByRole("button", { name: "Apply" }).tap();
}

/** Lets a test fail the page's engine: `failEngine` ends the worker as a crash would. */
export const watchWorkers = target => target.addInitScript(() => {
  const NativeWorker = window.Worker;
  window.Worker = class extends NativeWorker {
    constructor(...args) { super(...args); window.testWorker = this; }
  };
});
export const failEngine = page => page.evaluate(() => {
  window.testWorker.dispatchEvent(new ErrorEvent("error", { message: "test engine failure", cancelable: true }));
});
