# The web app's engine

The editor in the browser asks one WebAssembly file, `duplotrain.wasm` (1.2 MB). It is
written in [Blood](https://blood-lang.org), a young systems language, and replaces the
Python runtime that the page used to load: 14 MB, several seconds at every start, and
searches about fifty times slower.

**The Python package stays the reference.** The engine answers every request of the
editor's API with the same bytes: the same layouts found in the same order after the same
number of positions, the same numbers, the same refusals. `tests/test_engine.py` holds it
to that on every request that can be refused, on every kind of search and on random
editing sessions, so a change
to the editor's answers in `src/duplotrain` needs the same change here.

## Where things are

| File | What it does | Its Python side |
|---|---|---|
| `web.blood` | what the page calls: open a session, ask, fetch the answer | `tests/engine/adapter.py` |
| `session.blood`, `answers.blood`, `files.blood` | the editor's state, its answers, saved layouts | `editor.py`, `editor_tools.py`, `layout.py`, `validation.py` |
| `searchjob.blood`, `jobs.blood` | a search the user started; its stages, rings, bridges, all gaps at once | `editor_search.py`, `bridge_completion.py`, `editor.py` |
| `search.blood`, `reach.blood` | the walk that closes a gap, and the tables that tell when it cannot | `solver.py` |
| `ground.blood` | the two kinds of places a search works with: on the 30 degree grid, and anywhere | the two engines in `solver.py` |
| `drive.blood`, `routes.blood` | what a train does; every train on a layout | `drive.py`, `editor_routes.py` |
| `layout.blood`, `collision.blood` | pieces and joints; what overlaps | `layout.py`, `collision.py` |
| `pieces.blood`, `sets.blood` | the pieces and the boxed sets | `catalog.py`, `pieces.py`, `sets.py` |
| `pose.blood`, `exact.blood`, `floats.blood` | places, exact numbers, floats as Python rounds and prints them | `geometry.py`, `lattice.py`, `exact.py` |
| `json.blood`, `out.blood`, `hidden.blood` | JSON as Python reads and writes it | the standard library |

What is worth knowing before a change:

- The order in which a search tries its moves depends on the last bits of floats. Sums,
  distances, sines and cosines are therefore those of the reference (Python 3.14 on
  Windows; on Linux two sines have another last bit), not a library's.
- The tables of a search are paid for by the steps it has made. When a layer of them comes
  to be is part of what the search does, not only of how fast it is.
- The module has no clock, no chance and no other import. The page tells it the time with
  every request and gives it 16 random digits when it starts.

## Building it

`python scripts/build_engine.py --blood PATH` with Blood 0.0.21 writes `duplotrain.wasm`
and `duplotrain.json`. Commit both with the sources. Nobody else needs the compiler.

To see where two answers differ: `tests/engine/golden.py` with `FULL=1` and `ONLY=` a part
of the trace's name, then `tests/engine/play.mjs`.

Blood's standard library and its package `rational` are part of the compiled file, and
with them two works of others; their licences are in `LICENSE-blood.txt`.
