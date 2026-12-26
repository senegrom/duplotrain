# The engine

Everything duplotrain knows about track: the pieces and what follows from their
shape, exact places, layouts and what overlaps in them, the search for loops and for
completions, what a train does, and the editor's state behind its page. It is written
in [Blood](https://blood-lang.org), a young systems language.

Two things are built from it. The editor in the browser asks one WebAssembly file,
`duplotrain.wasm` (1.3 MB, committed here); the page needs no server. And the program
in [`desktop/`](../desktop/README.md) uses it as a package: the command line and the
local editor.

duplotrain began as a Python program, whose recorded answers in
[`tests/data/`](../tests/data) the engine still gives, to the last digit and the last
word; that is why some sources here do things "as Python does".

## Where things are

| File | What it does |
|---|---|
| `pieces.blood` | a piece as the paths a train can take through it; its ports, samples and body; the ten built-in pieces |
| `catalogue.blood` | pieces described in files, every field of them checked |
| `symmetry.blood`, `kit.blood` | which ways to lay a piece are the same or mirror images; all that a search has to know about each piece |
| `pose.blood`, `exact.blood` | places on the 30 degree grid, places anywhere, exact numbers `a + b√2 + c√3 + d√6` |
| `layout.blood`, `collision.blood`, `files.blood` | pieces and joints; what overlaps; saved layouts |
| `search.blood`, `reach.blood`, `ground.blood` | the walk that lays piece after piece; the tables that tell when it cannot come home; the two kinds of places both work with |
| `signature.blood`, `loops.blood` | which layouts are the same; loops from nothing but a box of pieces |
| `jobs.blood`, `searchjob.blood` | the editor's completions: rings, bridges, stages from both ends, all gaps at once |
| `drive.blood`, `routes.blood` | what a train does; every train on a layout |
| `session.blood`, `answers.blood`, `web.blood` | the editor's state, its answers, and what the page calls |
| `sets.blood` | the boxed sets |
| `floats.blood`, `trig.blood`, `json.blood`, `out.blood`, `hidden.blood` | floats and JSON as Python has them; sines and cosines |
| `NAME_tests.blood` | the tests; `frozen_tests.blood` asks for the recorded pieces, layouts, searches and numbers again |

Why the searches lose nothing is in
[docs/search-correctness.md](../docs/search-correctness.md), and what makes them fast
in [docs/performance.md](../docs/performance.md).

What is worth knowing before a change:

- The order in which a search tries its moves depends on the last bits of floats.
  Sums and distances are therefore calculated as Python does, and sines and cosines
  are those of musl on every machine, not those of its own library.
- The tables of a search are paid for by the steps it has made. When a layer of them
  comes to be is part of what the search does, not only of how fast it is.
- Whole numbers trap on overflow, and a trap ends the program. Nothing that a user
  can type or load may lead there.
- The page's module has no clock, no chance and no other import. The page tells it
  the time with every request and gives it 16 random digits when it starts.

## Building the page's module

`node scripts/build-engine.mjs` with Blood 0.0.21 and the Clang and `wasm-ld` of
LLVM 21 (`BLOOD_CC` and `BLOOD_WASM_LD` name others than those on the PATH) writes
`duplotrain.wasm` and `duplotrain.json` (on a computer that has never built it,
`blood pkg fetch` comes first). Commit both files with the sources: a visitor of
the page, and whoever works on the page alone, needs no compiler. A test fails when
the three do not belong together, and CI builds the module again and compares every
byte; another LLVM makes other bytes.

After a change that is meant to change answers,
`node tests/web/engine-harness.cjs OLD.wasm` shows both answers wherever the new
module differs from an old one. How the recorded answers are renewed is in
[`tests/data/`](../tests/data/README.md).

Blood's standard library and its package `rational` are part of what is compiled, and
with them works of others. Some files follow FreeBSD's msun, Python and Unicode's data.
The licences and notices of all these are in `LICENSE-blood.txt`.
