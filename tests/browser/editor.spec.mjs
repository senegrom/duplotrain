// The local editor in a real browser: the page as the program serves it, on a phone-sized touch screen.
import { expect } from "@playwright/test";
import { local as test } from "./hosts.mjs";
import {
  apply, choose, downloaded, importLayout, layouts, left, loose, openSection, own, owned, pieces, placeStraight,
  status, suggestions, tapAt, variant,
} from "./page.mjs";

const straight = loose(["straight"]), curve = loose(["curve"]);

/** The half circle with curves enough to close it, and the search for that, which reversing loops would lengthen. */
async function halfCircle(page, editor) {
  await editor.set({ layout: layouts["half circle"], inventory: { curve: 12 } });
  await editor.open(page);
  await openSection(page, "Search settings");
  await page.locator("#reversing").uncheck();
}
/** Until a search is over and has published what it found: suggestions are shown while it still runs. */
const published = page => page.waitForFunction(() => document.querySelector(".cand") && !jobLoop && !apiBusy);

test("clear, undo, zoom and remove work by touch on a phone's screen", async ({ page, editor }) => {
  await editor.open(page);
  const { width, height } = await page.locator("#canvas").boundingBox();
  expect(width).toBeLessThanOrEqual(390);
  expect(height).toBeGreaterThanOrEqual(220);
  await placeStraight(page);
  await page.locator("#clear").tap();
  await expect(pieces(page)).toHaveCount(0);
  await expect(page.locator("#undo")).toBeEnabled();
  await page.locator("#undo").tap();
  await expect(pieces(page)).toHaveCount(1);
  const scale = await page.evaluate(() => view.scale);
  await page.locator("#zoom-in").tap();
  expect(await page.evaluate(() => view.scale)).toBeGreaterThan(scale);
  await page.locator("#fit").tap();
  await page.locator("#delete-tool").tap();
  await tapAt(page, ...await page.evaluate(() => S.layout.placements[0].mid));
  await expect(pieces(page)).toHaveCount(0);
});

test("clearing an empty floor keeps what can be redone", async ({ page, editor }) => {
  await editor.open(page);
  await placeStraight(page);
  await page.locator("#undo").tap();
  await expect(pieces(page)).toHaveCount(0);
  await expect(page.locator("#redo")).toBeEnabled();
  const { revision } = await editor.state();
  await page.locator("#clear").tap();
  await page.waitForFunction(() => !apiBusy);  // a tap while Clear is on its way is dropped
  await expect(page.locator("#redo")).toBeEnabled();
  await page.locator("#redo").tap();
  await expect(pieces(page)).toHaveCount(1);
  expect((await editor.state()).revision).toBe(revision + 1);
});

test("neither a right click nor a cancelled drag places the armed piece", async ({ page, editor }) => {
  await editor.open(page);
  await variant(page, "straight", "ahead").tap();
  await page.locator("#canvas").click({ button: "right" });
  expect(await editor.pieces()).toEqual([]);
  const { x, y } = await page.locator("#canvas").boundingBox();
  await page.mouse.move(x + 100, y + 150);
  await page.mouse.down();
  await page.evaluate(() => [...pointers.keys()].forEach(pointerId =>
    canvas.dispatchEvent(new PointerEvent("pointercancel", { pointerId }))));
  await page.mouse.up();
  expect(await editor.pieces()).toEqual([]);
});

test("a pinch zooms and places nothing", async ({ page, editor, browserName }) => {
  test.skip(browserName !== "chromium", "only Chromium's protocol sends two fingers");
  await editor.open(page);
  await variant(page, "straight", "ahead").tap();
  const scale = await page.evaluate(() => view.scale), client = await page.context().newCDPSession(page);
  for (const [type, ...at] of [["touchStart", 130, 230], ["touchMove", 90, 270], ["touchEnd"]])
    await client.send("Input.dispatchTouchEvent", { type, touchPoints: at.map(x => ({ x, y: 200 })) });
  expect(await page.evaluate(() => view.scale)).toBeGreaterThan(scale);
  expect(await editor.pieces()).toEqual([]);
});

test("sets and pieces stand at the top of the panel", async ({ page, editor }) => {
  await editor.open(page);
  const order = ["solve", "sets", "palette", "stones", "check-layout", "test-train", "save-project", "offline-install"];
  expect(await page.evaluate(ids => ids.filter((id, i) => i && !(document.getElementById(ids[i - 1])
    .compareDocumentPosition(document.getElementById(id)) & Node.DOCUMENT_POSITION_FOLLOWING)), order)).toEqual([]);
  // Nothing found and nothing running: no gap where a search's results go.
  await expect(page.locator("#search-results")).toBeHidden();
  await page.setViewportSize({ width: 1280, height: 800 });
  expect((await variant(page, "straight", "ahead").boundingBox()).y, "the first piece needs scrolling to").toBeLessThan(800);
  // A set's button says which set it is, and adds its pieces.
  await page.locator("summary", { hasText: "Your sets" }).click();
  await page.getByRole("button", { name: "+ Steam Train (10874)" }).click();
  await page.waitForFunction(() => S.inventory.owned.curve === 36 && !apiBusy);
});

test("a redraw keeps the controls, the focus and a count not yet sent", async ({ page, editor }) => {
  await editor.open(page);
  const field = owned(page, "straight");
  await field.focus();
  await field.fill("321");
  const kept = ["#sets button", "#stones button", "[data-piece-id=straight] input"];
  const same = () => page.evaluate(kept => kept.every((selector, i) => document.querySelector(selector) === window.kept[i]), kept);
  await page.evaluate(kept => {
    window.kept = kept.map(selector => document.querySelector(selector));
    S = JSON.parse(JSON.stringify(S));  // a round trip brings new objects though the catalogue is the same
    redraw();
  }, kept);
  await expect(field).toHaveValue("321");
  await expect(field).toBeFocused();
  expect(await same()).toBe(true);
  await field.press("Tab");
  await page.waitForFunction(() => S.inventory.owned.straight === 321 && !apiBusy);
  // Without limits the field is hidden, not taken away or made twice.
  await page.locator("#unlimited").check();
  await page.waitForFunction(() => S.inventory.unlimited && !apiBusy);
  await expect(field).toBeHidden();
  await page.locator("#unlimited").uncheck();
  await page.waitForFunction(() => !S.inventory.unlimited && !apiBusy);
  await expect(field).toBeVisible();
  await expect(field).toHaveValue("321");
  expect(await same()).toBe(true);
});

test.describe("autosave", () => {
  const saved = page => page.evaluate(() => localStorage.getItem(STORAGE_KEY));

  test("a reload brings the session into a program that has just started", async ({ page, editor }) => {
    await editor.open(page);
    await placeStraight(page);
    await own(page, { straight: 17 });
    await page.waitForFunction(() => S.inventory.owned.straight === 17 && !apiBusy);
    await page.locator("#unlimited").check();
    await page.waitForFunction(() => S.inventory.unlimited && !apiBusy);
    await page.evaluate(() => saveSession());
    const { snapshot } = JSON.parse(await saved(page));
    expect(snapshot.inventory.straight).toBe(17);
    await editor.restart();
    expect(await editor.pieces()).toEqual([]);
    await page.reload();
    await expect(pieces(page)).toHaveCount(1);
    await page.waitForFunction(() => S.inventory.unlimited && S.inventory.owned.straight === 17);
    expect(await page.evaluate(() => S.snapshot)).toEqual(snapshot);
    expect(await editor.snapshot()).toEqual(snapshot);
  });

  test("an older save does not replace the session of a program that still runs", async ({ page, editor }) => {
    await editor.open(page);
    await placeStraight(page);
    await editor.edit("/api/attach", { piece: "curve", entry: 0, at: [0, 1] });
    await page.reload();
    await expect(pieces(page)).toHaveCount(2);
  });

  test("a save that cannot be read stays until it is discarded on purpose", async ({ page, editor }) => {
    await editor.open(page);
    await page.evaluate(() => { autosaveReady = false; localStorage.setItem(STORAGE_KEY, "not json"); });
    await page.reload();
    await page.waitForFunction(() => recoveryAttempted && !apiBusy);
    await expect(page.locator("#save-status")).toContainText("Existing save kept");
    expect(await saved(page)).toBe("not json");
    await placeStraight(page);
    expect(await saved(page)).toBe("not json");
    expect(await downloaded(page, () => page.locator("#save-download").tap())).toEqual({ name: "session-kept.txt", text: "not json" });
    await expect(page.locator("#save-discard-confirm")).toBeHidden();
    await page.locator("#save-discard").tap();
    await page.locator("#save-discard-confirm").tap();
    await page.waitForFunction(() => autosaveReady);
    await expect(page.locator("#save-recovery")).toBeHidden();
    await expect.poll(async () => JSON.parse(await saved(page))?.snapshot.layout.placements.length).toBe(1);
  });

  test("the address with index.html uses the same saves", async ({ page, editor }) => {
    await editor.open(page, "index.html");
    expect(await page.evaluate(() => [STORAGE_KEY, PROJECT_PREFIX])).toEqual(["duplotrain-session/2:/", "duplotrain-project/1:/:"]);
  });

  test("a forced fit from a file is still named after a reload", async ({ page, editor }) => {
    await editor.open(page);
    await importLayout(page, { ...straight, links: [[0, 0, 0, 1]] });
    await expect(status(page)).toContainText("not exactly closed");
    await expect(status(page)).toContainText("128");
    await page.evaluate(() => saveSession());
    await page.reload();
    await expect(pieces(page)).toHaveCount(1);
    await expect(status(page)).toContainText("not exactly closed");
    await expect(status(page)).toContainText("Forced fit");
  });

  test("a tab left behind never writes over a newer save, not even when it closes", async ({ page, editor, context }) => {
    await editor.open(page);
    const newer = await context.newPage();
    await editor.open(newer);
    await placeStraight(newer);
    await newer.evaluate(() => saveSession());
    const checkpoint = await saved(newer);
    await page.waitForFunction(() => !autosaveReady);
    await expect(page.locator("#save-status")).toContainText("Another tab");
    await newer.close();
    await page.evaluate(() => window.dispatchEvent(new Event("pagehide")));
    await page.evaluate(() => saveSession());
    expect(await saved(page)).toBe(checkpoint);
    const observer = await context.newPage();
    await editor.open(observer);
    expect(await saved(observer)).toBe(checkpoint);
    await page.close();
    expect(await saved(observer)).toBe(checkpoint);
  });
});

test.describe("a tab whose state is out of date", () => {
  test("takes the new state and does not repeat its deletion there", async ({ page, editor, context }) => {
    await editor.edit("/api/attach", { piece: "straight", entry: 0, at: null });
    await editor.edit("/api/attach", { piece: "curve", entry: 0, at: [0, 1] });
    await editor.edit("/api/attach", { piece: "switch", entry: 0, at: [1, 1] });
    await editor.open(page);
    const other = await context.newPage();
    await editor.open(other);
    await other.evaluate(async () => { S = await api("/api/remove", { placement: 0 }); redraw(); });
    // This tab still shows the curve as piece 1. That number is now the switch's.
    expect(await page.evaluate(() => S.snapshot.layout.placements[1].piece)).toBe("curve");
    await page.locator("#delete-tool").tap();
    await tapAt(page, ...await page.evaluate(() => S.layout.placements[1].mid));
    await expect(pieces(page)).toHaveCount(2);
    const { revision, snapshot } = await editor.state();
    expect(snapshot.layout.placements.map(placement => placement.piece)).toEqual(["curve", "switch"]);
    expect(await page.evaluate(() => S.snapshot)).toEqual(snapshot);
    expect(await page.evaluate(() => [S.revision, deleting])).toEqual([revision, false]);
    await expect(status(page)).toContainText("not applied");
  });

  test("still exports the layout it shows, even with the program gone", async ({ page, editor, context }) => {
    await editor.edit("/api/attach", { piece: "straight", entry: 0, at: null });
    await editor.open(page);
    const displayed = await page.evaluate(() => S.snapshot.layout), other = await context.newPage();
    await editor.open(other);
    await other.locator("#clear").tap();
    await expect(pieces(other)).toHaveCount(0);
    await page.waitForFunction(() => !autosaveReady);
    await expect(pieces(page)).toHaveCount(1);
    await editor.stop();
    const { text } = await downloaded(page, () => page.locator("#export").tap());
    expect(JSON.parse(text)).toEqual(displayed);
  });

  test("takes back a switch that the program refused", async ({ page, editor }) => {
    await editor.open(page);
    const { revision } = await editor.edit("/api/attach", { piece: "straight", entry: 0, at: null });
    await page.locator("#unlimited").tap();
    await page.waitForFunction(revision => S.revision === revision && !apiBusy, revision);
    await expect(page.locator("#unlimited")).not.toBeChecked();
    expect(await page.evaluate(() => S.inventory.unlimited)).toBe(false);
    expect((await editor.snapshot()).unlimited).toBe(false);
    await expect(status(page)).toContainText("not applied");
  });
});

for (const meanwhile of ["another file", "an edit"]) test(`a file that is slow to read does not replace ${meanwhile} made meanwhile`, async ({ page, editor }) => {
  await editor.open(page);
  await page.evaluate(() => {
    window.reads = [];
    const text = File.prototype.text;
    File.prototype.text = function() {
      return new Promise((resolve, reject) => window.reads.push(() => text.call(this).then(resolve, reject)));
    };
  });
  await choose(page, "#importfile", "curve.json", curve);
  if (meanwhile === "another file") {
    await choose(page, "#importfile", "straight.json", straight);
    await page.evaluate(() => window.reads[1]());
    await expect(pieces(page)).toHaveCount(1);
  } else await placeStraight(page);
  await page.evaluate(() => window.reads[0]());
  await page.waitForFunction(() => !apiBusy);
  expect(await page.evaluate(() => S.snapshot.layout.placements.map(placement => placement.piece))).toEqual(["straight"]);
  expect(await editor.pieces()).toEqual(["straight"]);
  if (meanwhile === "an edit") await expect(status(page)).toContainText("not applied");
});

test.describe("suggestions", () => {
  test("one must be looked at before it can be applied, which the search need not have ended for", async ({ page, editor }) => {
    const card = suggestions(page).first();
    await halfCircle(page, editor);
    await page.locator("#solve").tap();
    await expect(card.getByRole("button", { name: "Apply" })).toBeDisabled();
    await card.getByRole("button", { name: "Preview", exact: true }).tap();
    expect(await page.evaluate(() => preview !== null)).toBe(true);
    await card.getByRole("button", { name: "Apply" }).tap();
    await expect(pieces(page)).toHaveCount(12);
    expect((await editor.state()).layout.closed).toBe(true);
  });

  test("choosing one keeps its card and its buttons", async ({ page, editor }) => {
    const card = suggestions(page).first();
    await halfCircle(page, editor);
    await page.locator("#solve").tap();
    await published(page);
    expect(await page.evaluate(() => visibleCandidates()[0].preview.format)).toBe("duplotrain-preview/1");
    await page.evaluate(() => {
      window.card = document.querySelector(".cand");
      window.button = window.card.querySelector("button");
    });
    const same = () => page.evaluate(() => document.querySelector(".cand") === window.card && document.querySelector(".cand button") === window.button);
    await card.getByRole("button", { name: "Preview", exact: true }).tap();
    expect(await same()).toBe(true);
    await expect(card.getByRole("button", { name: "Apply" })).toBeEnabled();
    await page.evaluate(() => redraw());
    expect(await same()).toBe(true);
    await expect(card.getByRole("button", { name: "Previewing" })).toHaveAttribute("aria-pressed", "true");
    await card.getByRole("button", { name: "Apply" }).tap();
    await expect(pieces(page)).toHaveCount(12);
    await expect(suggestions(page)).toHaveCount(0);
  });

  test("a change of the box takes them away", async ({ page, editor }) => {
    await halfCircle(page, editor);
    await page.locator("#solve").tap();
    await published(page);
    await own(page, { curve: 6 });
    await page.waitForFunction(() => S.inventory.owned.curve === 6 && !apiBusy);
    await expect(suggestions(page)).toHaveCount(0);
  });

  test("a search that stopped at its limit says so, and a harder one finds more", async ({ page, editor }) => {
    await editor.set({ layout: layouts["two straights far apart"], inventory: { straight: 34 } });
    await editor.open(page);
    await openSection(page, "Search settings");
    await page.locator("#reversing").uncheck();
    await page.evaluate(() => startInteractiveSearch([0, 1], [1, 0]));  // as two taps on arrows would
    await expect(status(page)).toContainText("may still exist");
    await expect(page.locator("#expand-search")).toBeVisible();
    await page.locator("#expand-search").tap();
    await published(page);
    const [{ preview }] = (await editor.state()).search_job.candidates;
    expect(preview.base_count + preview.placements.length).toBe(34);
  });

  test("a message of several lines is shown in full", async ({ page, editor }) => {
    await editor.set({ layout: layouts["half circle"] });
    await editor.open(page);
    await page.locator("#solve").tap();
    await published(page);
    const [height, bottom, end] = await page.evaluate(() => {
      const line = document.getElementById("status"), range = document.createRange();
      range.selectNodeContents(line);
      return [range.getBoundingClientRect().height, range.getBoundingClientRect().bottom, line.getBoundingClientRect().bottom];
    });
    expect(height, "the message fits one line: this checks nothing").toBeGreaterThan(24);
    expect(bottom, "the message runs over the line below").toBeLessThanOrEqual(end);
  });

  test("a preview that reaches beyond the view is framed", async ({ page, editor }) => {
    await editor.set({ layout: layouts["half circle"] });
    await editor.open(page);
    await page.locator("#solve").tap();
    await published(page);
    const shown = () => page.evaluate(() => {
      const bar = document.getElementById("toolbar"), points = previewPlacements(preview).flatMap(placement => placement.lines.flat());
      return points.every(([x, y]) => {
        const [sx, sy] = worldToScreen(x, y);
        return sx >= 0 && sx <= canvas.clientWidth && sy >= bar.offsetTop + bar.offsetHeight && sy <= canvas.clientHeight;
      });
    });
    const again = suggestions(page).getByRole("button", { name: "Previewing" });
    // The half circle was framed alone: its other half lies outside.
    await suggestions(page).getByRole("button", { name: "Preview", exact: true }).first().tap();
    expect(await shown()).toBe(true);
    // A preview that shows as a whole leaves the view as it is.
    await page.locator("#zoom-out").tap();
    const before = await page.evaluate(() => ({ ...view }));
    await again.tap();
    expect(await page.evaluate(() => ({ ...view }))).toEqual(before);
    expect(await shown()).toBe(true);
    // Zoomed into one corner, or with its top under the toolbar, it is framed again.
    for (const move of [
      () => { view = { x: 0, y: 0, scale: 3 }; draw(); },
      () => {
        const top = Math.min(...previewPlacements(preview).flatMap(placement => placement.lines.flat()).map(([x, y]) => worldToScreen(x, y)[1]));
        view = { ...view, y: view.y - (top - 40) / view.scale };
        draw();
      },
    ]) {
      await page.evaluate(move);
      expect(await shown()).toBe(false);
      await again.tap();
      expect(await shown()).toBe(true);
    }
  });

  test("pause and the downloads can be clicked while a search runs", async ({ page, editor }) => {
    await editor.set({ layout: layouts["half circle"], inventory: { curve: 12 } });
    const asked = [];
    page.on("request", request => asked.push(new URL(request.url()).pathname));
    // Every answer says that the search goes on: so it waits for the user.
    await page.route("**/api/search/tick", async route => {
      const response = await route.fetch();
      await route.fulfill({ response, json: { ...await response.json(), status: "running" } });
    });
    await editor.open(page);
    await openSection(page, "Search settings");
    await page.locator("#reversing").uncheck();
    await page.evaluate(() => { startInteractiveSearch(null, null); });
    await page.waitForFunction(() => jobLoop && document.body.classList.contains("busy"));
    const takesClicks = id => page.evaluate(id => getComputedStyle(document.getElementById(id)).pointerEvents !== "none", id);
    for (const id of ["pause-search", "route-pause", "train-pause", "export", "save-project", "save-download"])
      expect(await takesClicks(id), id).toBe(true);
    expect(await takesClicks("check-layout")).toBe(false);
    await page.locator("#pause-search").click();
    await page.waitForFunction(() => !jobLoop && !apiBusy);
    expect(asked).toContain("/api/search/pause");
  });

  test("the reported bridge is closed without a new overlap, and undo brings it back", async ({ page, editor }) => {
    const gap = layouts["bridge with a gap"];
    await editor.open(page);
    await importLayout(page, gap);
    await page.locator("#unlimited").check();
    await page.waitForFunction(() => S.inventory.unlimited && !apiBusy);
    await openSection(page, "Search settings");
    await page.locator("#reversing").uncheck();
    await page.locator("#solve").tap();
    await expect(status(page)).toContainText("8 alternative(s) found");
    await expect(suggestions(page)).toHaveCount(8);
    expect(await page.evaluate(() => visibleCandidates().map(({ preview }) => [preview.format, preview.base_count, preview.placements.length])))
      .toEqual(Array(8).fill(["duplotrain-preview/1", 59, 24]));
    await expect(page.locator("#expand-search")).toBeVisible();
    expect(await page.evaluate(() => interactiveJob.searched)).toBe(1948);
    await apply(page);
    await expect(pieces(page)).toHaveCount(83);
    const { layout, snapshot } = await editor.state(), report = await editor.edit("/api/check");
    expect(snapshot.layout.placements.slice(0, 59)).toEqual(gap.placements);
    expect([layout.closed, layout.joint_issues, report.overlaps]).toEqual([true, [], []]);
    await page.locator("#undo").tap();
    await expect(pieces(page)).toHaveCount(59);
    expect((await editor.snapshot()).layout).toEqual(gap);
  });

  test("published ones outlive an analysis of train routes, and the one chosen is the one applied", async ({ page, editor }) => {
    await editor.set({ layout: layouts["half circle"], inventory: { curve: 14, straight: 6, switch: 2, ramp: 2 } });
    const before = await editor.snapshot(), found = page.locator("#candidate-page"), first = suggestions(page).first();
    await editor.open(page);
    await openSection(page, "Search settings");
    await page.locator("#reversing").uncheck();
    await page.locator("#solve").tap();
    await expect(status(page)).toContainText("8 alternative(s) found");
    await page.locator("#find-more").tap();
    await expect(status(page)).toContainText("16 alternative(s) found");
    // The page was sent the eight it shows; the program keeps all sixteen.
    expect(await page.evaluate(() => [publishedPage === interactiveJob, visibleCandidates().length])).toEqual([true, 8]);
    expect((await editor.state()).search_job.found).toBe(16);
    await page.locator("#candidate-next").tap();
    await expect(found).toHaveText("Page 2 / 2");
    for (const title of ["Test train", "Find and analyse train routes"]) await openSection(page, title);
    await page.locator("#route-all").tap();
    await expect(page.locator("#route-report")).toContainText("12 / 12 runs");
    // The analysis took the search's place, not that of the pages it published.
    expect(await page.evaluate(() => interactiveJob)).toBe(null);
    await expect(found).toHaveText("Page 2 / 2");
    await expect(first).toHaveAttribute("data-candidate-index", "8");
    await page.locator("#candidate-prev").tap();
    await expect(found).toHaveText("Page 1 / 2");
    await expect(first).toHaveAttribute("data-candidate-index", "0");
    const { candidates } = await editor.edit("/api/search/page", { sort: "footprint" });
    expect(candidates[1].index, "this order must move the second card").not.toBe(1);
    await page.locator("#candidate-sort").selectOption("footprint");
    await expect(suggestions(page).nth(1)).toHaveAttribute("data-candidate-index", String(candidates[1].index));
    await apply(page, 1);
    const added = Object.values(candidates[1].added).reduce((sum, count) => sum + count, 0);
    await expect(pieces(page)).toHaveCount(6 + added);
    const { layout } = await editor.state();
    expect(layout.placements.slice(6).map(({ width, lines }) => ({ width, lines })))
      .toEqual(candidates[1].preview.placements.map(({ width, lines }) => ({ width, lines })));
    await page.locator("#undo").tap();
    await expect(pieces(page)).toHaveCount(6);
    expect(await editor.snapshot()).toEqual(before);
  });
});

test.describe("choosing an end", () => {
  test("closing the loop puts an armed stone away", async ({ page, editor }) => {
    await editor.edit("/api/attach", { piece: "switch", entry: 0, at: null });
    await editor.open(page);
    await page.locator("#stones button", { hasText: "Direction" }).tap();
    expect(await page.evaluate(() => armedStone)).not.toBe(null);
    await page.locator("#solve").tap();
    expect(await page.evaluate(() => [armedStone, pickMode.stage])).toEqual([null, "grow"]);
    const end = await page.evaluate(() => openEndScreenPos()[0]), { x, y } = await page.locator("#canvas").boundingBox();
    await page.touchscreen.tap(x + end.x, y + end.y);
    await page.waitForFunction(() => pickMode.stage === "close");
    expect((await editor.snapshot()).layout.accessories).toEqual([]);
  });

  test("an imported layout ends the choice, and the keyboard's list attaches a piece", async ({ page, editor }) => {
    await editor.edit("/api/attach", { piece: "switch", entry: 0, at: null });
    await editor.open(page);
    await page.locator("#solve").tap();
    await page.evaluate(() => activateEnd([0, 1]));
    expect(await page.evaluate(() => pickMode.grow)).toEqual([0, 1]);
    await choose(page, "#importfile", "replacement.json", curve);
    await page.waitForFunction(() => S.snapshot.layout.placements[0].piece === "curve" && !apiBusy);
    expect(await page.evaluate(() => pickMode)).toBe(null);
    await openSection(page, "Keyboard / precise selection");
    await variant(page, "straight", "ahead").tap();
    await page.locator("#end-select").selectOption("[0,1]");
    await page.locator("#use-end").tap();
    await expect(pieces(page)).toHaveCount(2);
    expect((await editor.snapshot()).layout.links).toEqual([[0, 1, 1, 0]]);
  });
});

test.describe("pieces and stones over each other", () => {
  test("a remove where two pieces lie asks which one is meant", async ({ page, editor }) => {
    const heights = async () => (await editor.snapshot()).layout.placements.map(({ frame }) => [frame.x[0], frame.z[0]]);
    await editor.set({ layout: loose(["straight", "0", "0", "200"], ["straight"], ["straight", "1000"]) });
    await editor.open(page);
    expect(await page.evaluate(() => placementAt(...worldToScreen(64, 0)))).toBe(0);
    await page.locator("#delete-tool").tap();
    await page.evaluate(() => removeAt(...worldToScreen(64, 0)));
    expect(await heights()).toHaveLength(3);
    await openSection(page, "Keyboard / precise selection");
    await page.locator("#piece-select").selectOption("2");
    await expect(page.locator("#overlap-picker")).toBeHidden();
    expect(await heights()).toHaveLength(3);
    await page.evaluate(() => removeAt(...worldToScreen(64, 0)));
    await page.locator("#overlap-picker select").selectOption("1");
    await page.getByRole("button", { name: "Remove highlighted piece" }).tap();
    await expect(pieces(page)).toHaveCount(2);
    expect(await heights()).toEqual([["0", "200"], ["1000", "0"]]);
    await page.locator("#undo").tap();
    await expect(pieces(page)).toHaveCount(3);
  });

  // A straight on the floor and one 153.6 mm above it, which cross in the middle.
  const lower = ["straight", "-64"], upper = ["straight", "0", "-64", "768/5", 6];
  for (const [order, track, below, above] of [["first", [lower, upper], 0, 1], ["last", [upper, lower], 1, 0]]) {
    const stones = page => page.waitForFunction(() => !apiBusy).then(() => page.evaluate(() => S.snapshot.layout.accessories));
    const picker = page => page.locator("#overlap-picker");

    test(`a stone over both asks for the height, the upper offered first (lower piece ${order})`, async ({ page, editor }) => {
      await editor.set({ layout: loose(...track), unlimited: true });
      await editor.open(page);
      const before = await editor.snapshot();
      await page.locator("#stones button", { hasText: /^Stop/ }).tap();
      await tapAt(page, 0, 0);
      await expect(picker(page)).toBeVisible();
      await expect(picker(page).locator("select option")).toHaveCount(2);
      expect(await page.evaluate(() => selectedPiece)).toBe(above);
      expect((await editor.snapshot()).layout.accessories).toEqual([]);
      await picker(page).getByRole("button", { name: "Place selected stone", exact: true }).tap();
      await expect.poll(() => stones(page)).toHaveLength(1);
      expect((await editor.snapshot()).layout.accessories[0].slice(0, 2)).toEqual([above, "stone_stop"]);
      await page.locator("#undo").tap();
      await expect.poll(() => stones(page)).toEqual([]);
      expect(await editor.snapshot()).toEqual(before);
    });

    test(`of two stones the upper is painted on top, and the one chosen is removed (lower piece ${order})`, async ({ page, editor }) => {
      await editor.set({ unlimited: true, layout: { ...loose(...track), accessories: [[below, "stone_stop"], [above, "stone_direction"]] } });
      await editor.open(page);
      const before = await editor.snapshot();
      expect(await page.evaluate(() => stoneMarkPositions().at(-1).placement)).toBe(above);  // painted last
      await page.locator("#delete-tool").tap();
      await tapAt(page, 0, 0);
      await expect(picker(page)).toBeVisible();
      expect(await page.evaluate(() => selectedPiece)).toBe(above);
      await picker(page).locator("select").selectOption({ index: 1 });
      expect(await page.evaluate(() => selectedPiece)).toBe(below);
      await picker(page).getByRole("button", { name: "Remove selected stone", exact: true }).tap();
      await expect.poll(() => stones(page)).toHaveLength(1);
      expect((await editor.snapshot()).layout.accessories[0].slice(0, 2)).toEqual([above, "stone_direction"]);
      await page.locator("#undo").tap();
      await expect.poll(() => stones(page)).toHaveLength(2);
      expect(await editor.snapshot()).toEqual(before);
    });
  }
});

for (const phase of ["STATUS", "ACTIVATE"]) test(`nothing can be edited while an update waits for its answer to ${phase}`, async ({ page, editor }) => {
  page.on("dialog", dialog => dialog.accept());
  await editor.open(page);
  const before = await editor.snapshot();
  // Only the service worker's answers are the test's own. The page, its lock, its requests and the program are real.
  await page.evaluate(phase => {
    const worker = Object.assign(new EventTarget(), { state: "activated" });
    offlineRegistration = { waiting: worker, active: {} };
    offlineMessage = async (_worker, type) => type !== phase ? { ready: true, activated: true } :
      new Promise((_resolve, reject) => { window.rejectUpdate = reject; });
    void applyOfflineUpdate();
  }, phase);
  await page.waitForFunction(() => apiBusy && typeof window.rejectUpdate === "function");
  await expect(page.locator("body")).toHaveClass(/busy/);
  await expect(page.locator("#place-first")).toHaveCSS("pointer-events", "none");
  for (const route of ["/api/attach", "/api/project/open", "/api/search/start"]) {
    const refused = await page.evaluate(route => api(route, { piece: "straight", entry: 0, at: null })
      .then(() => "accepted", error => error.message), route);
    expect(refused).toContain("action is still running");
  }
  expect(await editor.snapshot()).toEqual(before);
  const { text } = await downloaded(page, () => page.locator("#export").click());
  expect(JSON.parse(text)).toEqual(before.layout);
  await page.evaluate(() => window.rejectUpdate(new Error("the test ends the update")));
  await page.waitForFunction(() => !apiBusy && !offlineWorking);
  await expect(page.locator("body")).not.toHaveClass(/busy/);
  await page.evaluate(async () => { S = await api("/api/attach", { piece: "straight", entry: 0, at: null }); });
  expect(await editor.pieces()).toEqual(["straight"]);
});
