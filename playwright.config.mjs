// The browser tests: npx playwright test [--project=chromium | --project=webkit]. What they run on: tests/browser/hosts.mjs.
import { defineConfig } from "@playwright/test";

export default defineConfig({
  testDir: "tests/browser",
  workers: 1,
  timeout: 120_000,
  expect: { timeout: 30_000 },
  forbidOnly: Boolean(process.env.CI),
  reporter: "list",
  use: { viewport: { width: 390, height: 844 }, hasTouch: true },
  projects: ["chromium", "webkit"].map(browserName => ({ name: browserName, use: { browserName } })),
});
