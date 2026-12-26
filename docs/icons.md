# App icons

The editable source is [`duplotrain-icon.svg`](../page/duplotrain-icon.svg): a red
toy locomotive with a blue cab, golden wheels and a looping railway on an ivory tile.
Its green background and tile treatment share TheoreticalRacing's app-icon style; the
train artwork is specific to duplotrain.

Regenerate the committed PNG/ICO exports from the repository root, with Node and the
Chromium of the browser tests:

```sh
npm ci
npx playwright install chromium
node scripts/export-icons.mjs
```

Exports include 16/32 px tab PNGs, a 16/32/48 px ICO, Apple 152/167/180 px PNGs,
192/512 px app PNGs and a separate 512 px maskable icon. Every PNG is opaque RGB.
The source fills the square without pre-cut outer corners; the operating system
applies its own mask. The maskable export keeps the entire artwork inside the
central 80%-diameter safe circle.

The HTML explicitly links the icons and Apple standalone/title/status-bar metadata.
The manifest has an explicit `/duplotrain/` ID, distinct from `/TheoreticalRacing/`.
Manifest IDs resolve against the origin, not the manifest directory; `./` would
accidentally identify the shared site root. The ID is an identifier, not a launch
route. Relative scope, start URL and asset URLs keep the same files working on
GitHub Pages and at the local editor's root.
The manifest configures Home Screen launch; it does not add offline support.

The PNG/ICO exports are committed, in `page/icons/`. The static build copies them
into `webapp/dist/`, and the program has them built in. The export is only needed
when the artwork changes, not to build or use either. `tests/web/icons.test.mjs`
holds the committed files to the sizes above.

Icon URLs include `duplotrain` and a revision in their physical filenames. For future
artwork changes, bump `v1` together in `scripts/export-icons.mjs`,
`page/editor.html`, `page/manifest.webmanifest` and `scripts/build-page.mjs`, which
lists the files that the local editor serves, and run the last one afterwards.
Conventional `favicon.ico` and `apple-touch-icon.png` aliases are served only by the
local editor, for browsers' automatic requests; the static build leaves them out,
since the page links its icons under `icons/`. Neither host serves the SVG source. An
existing iOS Home Screen shortcut may need to be removed and re-added to refresh its
cached icon.
