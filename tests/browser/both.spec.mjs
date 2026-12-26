// What must work the same on both hosts of the editor: the local program, and the built site with its engine in a
// worker and the policy of the real one.
import { expect } from "@playwright/test";
import { local, site } from "./hosts.mjs";
import {
  apply, choose, downloaded, importLayout, layouts, left, openSection, own, owned, pieces, status, suggestions,
} from "./page.mjs";

const PROJECT = {
  format: "duplotrain-project/1", name: "Portable circle",
  session: { format: "duplotrain-session/1", layout: layouts.circle, inventory: { curve: 15 }, stones: { stone_stop: 3 }, unlimited: false },
  preferences: { search: { max_pieces: 52, slop: 0, reversing: false } },
};

for (const [host, test] of [["local editor", local], ["built site", site]]) test.describe(host, () => {
  test.beforeEach(({ page, editor }) => editor.open(page));

  test("a project brings its settings, and undo and redo restore the counts too", async ({ page }) => {
    const report = page.locator("#diagnostics"), project = page.locator("#project-status");
    await choose(page, "#projectfile", "circle.project.json", PROJECT);
    await expect(pieces(page)).toHaveCount(12);
    await openSection(page, "Search settings");
    await expect(page.locator("#max-pieces")).toHaveValue("52");
    await expect(page.locator("#project-name")).toHaveValue("Portable circle");
    await own(page, { curve: 2 });
    await expect(left(page, "curve")).toHaveText("0/");
    await expect(project).toContainText("Changed since last project");
    await page.locator("#undo").tap();
    await expect(left(page, "curve")).toHaveText("3/");
    await expect(owned(page, "curve")).toHaveValue("15");
    await expect(project).toContainText("Unchanged since last project");
    await expect(pieces(page)).toHaveCount(12);
    await page.locator("#redo").tap();
    await expect(left(page, "curve")).toHaveText("0/");
    await expect(owned(page, "curve")).toHaveValue("2");
    await page.locator("#check-layout").tap();
    for (const line of ["Connectors: exactly closed", "Overlaps: 0", "10"]) await expect(report).toContainText(line);
    // A count that is refused gives way to the one in force.
    await owned(page, "curve").fill("-1");
    await owned(page, "curve").press("Tab");
    await expect(owned(page, "curve")).toHaveValue("2");
  });

  test("a project is saved to a file and to copies in the browser", async ({ page }) => {
    const copies = page.locator("#project-slots option");
    await choose(page, "#projectfile", "circle.project.json", PROJECT);
    await expect(pieces(page)).toHaveCount(12);
    await openSection(page, "Projects and backups");
    const saved = JSON.parse((await downloaded(page, () => page.locator("#save-project").tap())).text);
    expect(saved.session).toEqual(await page.evaluate(() => S.snapshot));
    expect(saved.preferences.search.max_pieces).toBe(52);
    for (const count of [1, 2]) {
      await page.locator("#save-local").tap();
      await expect(copies).toHaveCount(count);
    }
    const labels = await copies.allTextContents();
    expect(new Set(labels).size).toBe(2);
    for (const label of labels) expect(label).toContain("12 pieces");
    await expect(page.locator("#project-status")).toContainText("Unchanged since last project");
    await page.locator("#rename-local").tap();
    await page.getByLabel("New backup name", { exact: true }).fill("Circle backup renamed");
    await page.getByRole("button", { name: "Confirm rename", exact: true }).tap();
    await expect(page.locator("#project-slots option:checked")).toContainText("Circle backup renamed");
    await expect(page.locator("#project-name")).toHaveValue("Portable circle");
    await page.locator("#delete-local").tap();
    await page.getByRole("button", { name: "Cancel backup change", exact: true }).tap();
    await expect(copies).toHaveCount(2);
    await page.locator("#delete-local").tap();
    await page.getByRole("button", { name: "Confirm delete", exact: true }).tap();
    await expect(copies).toHaveCount(1);
    await expect(pieces(page)).toHaveCount(12);
    await page.locator("#clear").tap();
    await expect(pieces(page)).toHaveCount(0);
    await choose(page, "#projectfile", "saved.project.json", saved);
    await expect(pieces(page)).toHaveCount(12);
    expect(await page.evaluate(() => S.snapshot)).toEqual(saved.session);
    await page.locator("#undo").tap();
    await expect(pieces(page)).toHaveCount(0);
    await page.locator("#redo").tap();
    await expect(pieces(page)).toHaveCount(12);
  });

  test.describe("a test train", () => {
    const report = page => page.locator("#train-report");
    async function send(page, layout) {
      await importLayout(page, layout);
      await openSection(page, "Test train");
      await page.locator("#train-start").selectOption("[0,0]");
      await page.locator("#test-train").tap();
    }

    test("runs on a circle for ever, and can be followed step by step", async ({ page }) => {
      await send(page, layouts.circle);
      await expect(report(page)).toContainText("from this start: endless");
      await page.locator("#train-step").tap();
      await expect(report(page)).toContainText("Step 1/12");
      await page.locator("#train-play").tap();
      await page.locator("#train-pause").tap();
    });

    test("ends at a stop stone, where its last step stands", async ({ page }) => {
      await send(page, layouts["two straights with a stop"]);
      await expect(report(page)).toContainText("from this start: stopped");
      await expect(report(page)).toContainText("2 / 2 drivable pieces visited");
      await page.locator("#train-step").tap();
      await expect(report(page)).toContainText("Step 1/1: #1");
      await page.locator("#train-step").tap();
      await expect(report(page)).toContainText("Final event: #2");
      await expect(page.locator("#train-step")).toBeDisabled();
      expect(await page.evaluate(() => [trainTrace.steps.length, trainTrace.terminal.placement])).toEqual([1, 1]);
      await page.locator("#train-play").tap();
      await expect(report(page)).toContainText("Final event: #2");
    });

    test("shows what it never visits and what it repeats, and takes a switch the other way", async ({ page }) => {
      await send(page, layouts["closed bridge"]);
      await expect(report(page)).toContainText("41 / 83 drivable pieces visited");
      await expect(report(page)).toContainText("cycle 26 steps");
      await page.locator("#train-unvisited").check();
      await page.locator("#train-cycle").check();
      expect(await page.evaluate(() => [trainTrace.unvisited.length, trainTrace.cycle_pieces.length])).toEqual([42, 26]);
      await openSection(page, "Initial switch positions");
      await page.getByLabel("Initial switch #4", { exact: true }).selectOption("2");
      await expect(report(page)).toHaveText("");
      await expect(page.locator("#train-cycle")).not.toBeChecked();
      await expect(page.locator("#train-step")).toBeDisabled();
      await page.locator("#test-train").tap();
      await expect(report(page)).toContainText("Selected initial switches");
      // It now leaves switch #4 through port 2, not through port 1 as it did.
      expect(await page.evaluate(() => trainTrace.steps.find(step => step[0] === 3))).toEqual([3, 0, 2]);
    });

    test("finds the settings that visit the most track", async ({ page }) => {
      const found = page.locator("#route-report");
      await importLayout(page, layouts["closed bridge"]);
      for (const title of ["Test train", "Find and analyse train routes"]) await openSection(page, title);
      await page.locator("#train-start").selectOption("[0,0]");
      await page.locator("#route-best").click();
      for (const line of ["64 / 64 runs", "57 / 83 pieces ever visited", "26 visited in the repeating cycle"])
        await expect(found).toContainText(line);
      await page.locator("#route-witness").click();
      await expect(report(page)).toContainText("57 / 83 drivable pieces visited");
    });
  });

  test("a search goes on where it stopped, and a suggestion of the second page fits the unchanged bridge", async ({ page }) => {
    const gap = layouts["bridge with a gap"], layout = () => page.evaluate(() => S.snapshot.layout);
    await page.locator("#unlimited").check();
    await expect(left(page, "curve")).toHaveText("∞");
    await openSection(page, "Search settings");
    await page.locator("#reversing").uncheck();
    await importLayout(page, gap);
    await expect(status(page)).toContainText("imported 59 pieces.");
    await expect(page.locator("#end-select option")).toHaveCount(2);
    await page.locator("#solve").click();
    await expect(status(page)).toContainText("8 alternative(s) found");
    expect(await page.evaluate(() => interactiveJob.searched)).toBe(1948);
    await page.locator("#find-more").click();
    await expect(status(page)).toContainText("16 alternative(s) found");
    expect(await page.evaluate(() => interactiveJob.searched)).toBe(2031);
    await expect(suggestions(page)).toHaveCount(8);
    await page.locator("#candidate-next").click();
    await expect(page.locator("#candidate-page")).toHaveText("Page 2 / 2");
    await expect(suggestions(page).first()).toHaveAttribute("data-candidate-index", "8");
    await apply(page);
    await expect(status(page)).toContainText("83 pieces");
    expect((await layout()).placements.slice(0, 59)).toEqual(gap.placements);
    await page.locator("#undo").click();
    await expect(status(page)).toContainText("59 pieces");
    expect(await layout()).toEqual(gap);
  });

  test("all gaps are closed at once, and undone in one step", async ({ page }) => {
    const gaps = layouts["circle without two pieces"];
    await importLayout(page, gaps);
    await expect(page.locator("#end-select option")).toHaveCount(4);
    await openSection(page, "Search settings");
    await page.locator("#max-pieces").fill("2");
    // It plans exact joints and no reversing loops, whatever the settings of Close the loop say.
    await page.locator("#reversing").check();
    await page.locator("#slop").fill("5");
    await page.locator("#close-all").click();
    await expect(status(page)).toContainText("alternative(s) found");
    await apply(page);
    await expect(status(page)).toContainText("12 pieces");
    expect(await page.evaluate(() => S.open_ends)).toEqual([]);
    await page.locator("#undo").click();
    await expect(status(page)).toContainText("4 open end(s)");
    expect(await page.evaluate(() => S.snapshot.layout)).toEqual(gaps);
  });

  test("pixels and picks agree on flat track and on a ramp's height", async ({ page }) => {
    const seen = await page.evaluate(() => {
      const state = S, track = lines => ({ lines, width: 64 });
      const sample = (placements, x, y) => {
        ctx.clearRect(0, 0, canvas.width, canvas.height);
        drawLayout({ placements }, false);
        const at = worldToScreen(x, y).map(v => Math.floor(v * (window.devicePixelRatio || 1)));
        return [...ctx.getImageData(...at, 1, 1).data].join();
      };
      view = { x: 0, y: 0, scale: 0.8 };
      const flat = track([[[-128, 0, 0], [128, 0, 0]]]), ramp = track([[[-128, 0, 0], [128, 0, 120]]]);
      const detailed = track([Array.from({ length: 65 }, (_, i) => [-128 + i * 4, 0, 0])]);
      const level = track([[[-128, 0, 60], [128, 0, 60]]]);
      // Heights count from the lowest track: a piece on the floor far off keeps the colours those of the scene.
      const floor = track([[[4000, 4000, 0], [4128, 4000, 0]]]);
      const pixels = {
        flat: sample([flat], 12, 8), detailed: sample([detailed], 12, 8),
        low: sample([ramp, level], -80, 8), levelAlone: sample([level, floor], -80, 8),
        high: sample([ramp, level], 80, 8), rampAlone: sample([ramp], 80, 8),
      };
      S = { ...S, layout: { ...S.layout, placements: [ramp, level] } };
      const picks = [-80, 80].map(x => placementAt(...worldToScreen(x, 8)));
      S = state;
      return { ...pixels, picks, segments: [flat, ramp].map(piece => drawingSegments([piece]).length) };
    });
    expect(seen.detailed).toBe(seen.flat);
    expect(seen.low).toBe(seen.levelAlone);
    expect(seen.high).toBe(seen.rampAlone);
    expect(seen.low).not.toBe(seen.high);
    expect(seen.picks).toEqual([1, 0]);
    expect(seen.segments).toEqual([1, 32]);
  });

  test("the track kept as a picture is the track drawn anew, until the view moves", async ({ page }) => {
    await importLayout(page, layouts["closed bridge"]);
    const seen = await page.evaluate(() => {
      const { placements } = S.layout, ratio = window.devicePixelRatio || 1;
      const middles = placements.map(({ mid }) => worldToScreen(...mid).map(v => Math.floor(v * ratio)));
      const paint = draw => {
        ctx.clearRect(0, 0, canvas.width, canvas.height);
        draw();
        return middles.map(at => [...ctx.getImageData(...at, 1, 1).data].join());
      };
      drawBaseTrack({ placements });  // the picture is made once a frame repeats
      const direct = paint(() => drawLayout({ placements }, false)), kept = paint(() => drawBaseTrack({ placements }));
      const picture = baseRaster;
      drawBaseTrack({ placements });
      const reused = baseRaster === picture;
      view = { ...view, x: view.x + 64 };
      drawBaseTrack({ placements });
      return { direct, kept, reused, madeAnew: baseRaster !== picture };
    });
    expect(new Set(seen.direct).size, "one colour everywhere: this checks nothing").toBeGreaterThan(3);
    expect(seen.kept).toEqual(seen.direct);
    expect([seen.reused, seen.madeAnew]).toEqual([true, true]);
  });
});
