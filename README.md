# duplotrain

Model LEGO® DUPLO® train track and find every layout that **loops nicely** — given
the pieces you actually own. It is a program for the command line ([get
it](#download-build--use)) with a track editor of its own; the editor also runs [in
the browser](https://senegrom.github.io/duplotrain/), with nothing to install.

## The state law

The mathematics that grew out of it: how many distinct switch settings can a single
train ever visit on a layout of `N` lazy-point switches? Exactly

**f(N) = min(2^N, N + 4)**, for every `N`.

The `2^N` ceiling binds up to two switches (the teardrop and the dogbone visit all of
them); from three switches on the answer is `N + 4`, attained by an explicit
teardrop–chain–Gray layout. The whole law is machine-checked as a single Lean 4
theorem, [`GeneralN.state_law`](theory/lean/StateLaw.lean) — no Mathlib, no
`native_decide`, audited to exactly the three standard axioms.
[`theory/`](theory/README.md) is the guide.

## One starter box

```
duplotrain solve --curve 12 --straight 4 --use-all -o out
```

![Every exact loop from one starter box](docs/starter-shapes.png)

That picture is the *complete* answer for a starter box (12 curves + 4 straights): up
to rotation, reflection and starting point, exactly four closed layouts use the whole
box, and the solver proves it by exhaustion — in exact arithmetic, so "closed" means
*closed*, not "closed to within some epsilon". (Drop `--use-all` and the sub-loops
that leave straights in the box are reported too.)

## Why exact arithmetic

A DUPLO curve turns 30° with a 256 mm centreline radius, and one curve advances
exactly one straight length (128 mm) while kicking sideways by `256 − 128·√3` mm.
That `√3` means loop-closure positions are irrational: test them with floats and a
tolerance and you will eventually bless a layout that is millimetres open, or reject
one that is perfect. All geometry here lives in the field **ℚ(√2, √3)** (four exact
rational coefficients per coordinate), headings live on a 24-step lattice of 15°, and
a loop is closed if and only if the end pose *equals* the start pose.

Real DUPLO joints do have designed-in play (~1 mm each), and some classic builds rely
on it — the famous `R,R,L,L` lane-change is 4.59 mm short of its nominal length. Pass
`--slop 6` and the solver admits such **forced fits** too, always with the
millimetres that the joints must absorb, and never as exact.

## The pieces

Geometry for the modern light-grey system (2018+, sets 10874 / 10875 / 10882),
sourced from measured surveys
([Cailliau](https://www.cailliau.org/en/Alphabetical/L/Lego/Duplo/Train/Rails/Dimensions/),
[duplo-schienen.de](http://www.duplo-schienen.de/lego-duplo-schienen-geometrische-regeln.html),
[onemetre.net](https://www.onemetre.net/OtherTopics/Duplo/Track%20dims/DuploTrack.htm)),
the LDraw part files and BlueBrick's measured connection library, cross-checked
against part weights and photographs (BrickLink's stud dimensions for track parts are
wrong and are not used):

| id               | part    | geometry                                                  |
| ---------------- | ------- | --------------------------------------------------------- |
| `straight`       | 6377    | 128 mm (8 studs) connection pitch                          |
| `curve`          | 6378    | 30°, R = 256 mm; 12 make a circle of 576 mm outer diameter |
| `switch`         | 51943c01| left + right 30°/R256 branches off one stem (LDraw-exact); no straight route |
| `crossing`       | 6376    | two 128 mm straight runs crossing at their midpoints, 60°  |
| `level_crossing` | 6391    | one straight under a 160 × 160 mm road plate (16 mm end overhang — two of them refuse to mate) |
| `ramp`           | 6392    | 320 mm run rising 57.6 mm (3 bricks)                       |
| `span`           | 6393    | 192 mm arch rising a further 19.2 mm to the 76.8 mm crest  |
| `buffer`         | 35967   | 64 mm track-end bumper; its far face is sealed and can never mate |
| `slope`          | 35966   | 256 mm "slight slope" from 10875 (rise ~5.6 mm, unverified) |
| `offramp`        | 4785    | 96 mm off-ramp to the floor from 10425 and 10428; its floor side is sealed (length unverified) |

Connectors are genderless (a jigsaw tab **and** socket at every end), so any end
mates with any end and one physical curve serves as both the left and the right turn
— the model gets that for free by letting pieces be entered from either port. The
bridge is the exception: an arch's foot overlaps a ramp's top instead, so a ramp's
top carries only an arch's foot and an arch's foot rests only on a ramp's top. An
arch's crest takes the other arch, or a further ramp that climbs higher still.
Ordinary track can stand on DUPLO bricks as well (a straight has three brick tubes
under its middle, a curve two), so track raised on stacks may meet a crest or a
ramp's foot; a completion never sets track under the floor its base stands on ([how
the searches keep to both](docs/search-correctness.md#bridge-joints-and-the-floor)).

`duplotrain pieces` marks four as provisional: the slope and the off-ramp, and the
two of the bridge, whose vertical split is derived from brick-integer constraints and
part heights rather than a published figure. Override any piece — or add entirely new
ones — with a catalogue of your own in JSON, no code changes. This is
`my-measurements.json`:

```json
{ "pieces": [ { "id": "ramp",
    "name": "Bridge ramp (my callipers)", "category": "bridge", "width": 64,
    "paths": [ { "segments": [ { "type": "ramp", "run": 320, "rise": 60 } ] } ],
    "port_names": ["low", "high"], "port_kinds": ["track", "ramp_top"],
    "underpass": true } ] }
```

```
duplotrain solve --catalog my-measurements.json --curve 12 --straight 8 --ramp 2 --span 2 --use-all
```

An entry with a known id takes the place of the whole piece: without `port_kinds`
this ramp's top would join ordinary track, and without `underpass` no train could
pass below it. A new piece has no option of its own; count it in an `--inventory`
file. `check`, `classify` and `render` need the same `--catalog` for a layout with
such pieces. The editor has only the built-in ones.

- `paths` are the ways through the piece, each a list of `segments`:
  `{"type": "straight", "run": 128}`,
  `{"type": "arc", "radius": 256, "degrees": 30}` (a multiple of 15, negative to
  the right), or a `ramp` as above. A path begins at the piece's origin, or where its
  `"start": {"x": 0, "y": 0, "z": 0, "heading_deg": 0}` says.
- The ports are the ends of the paths, in the order in which the paths come to them;
  an end that two paths share is one port. `port_names` names them. `port_kinds` says
  what they join: `track` (the default) joins track, and `ramp_top` and `arch_foot`
  only each other. `sealed_ports` has the numbers, from 0 on, of those that nothing
  can join.
- `width` is 40 mm unless given (real track has 64), `end_overhang` is how far the
  body reaches past its ports, and `underpass` lets a train through where the piece
  is at least 42 mm higher.
- `name`, `category`, `part_numbers`, `notes` and `provisional` (its measures are not
  confirmed) are for people.

Lengths may be plain numbers or exact fractions (`"384/5"`), and those in `paths`
also field elements (`{"alg": [a, b, c, d]}` = `a + b√2 + c√3 + d√6`) or
arc chords (`{"chord": {"radius": 256, "degrees": 30}}`, a multiple of 30
degrees). A file is not trusted: [what it may
hold](docs/search-correctness.md#catalogue-files-have-limits).

## Download, build & use

`duplotrain` is one file that needs nothing installed beside it. The [release
page](https://github.com/senegrom/duplotrain/releases/latest) has it ready-made for
Windows, Linux and macOS, and says how to start it on each.

It is written in [Blood](https://blood-lang.org). To build it yourself, take [version
0.0.21](https://github.com/anomalyco/blood/releases/tag/v0.0.21) of the compiler,
which [needs](https://github.com/anomalyco/blood/blob/v0.0.21/README.md) Clang 16 or
later, and on Windows Visual Studio's C++ Build Tools as well. In the repository's
folder:

```
blood pkg fetch
blood build duplotrain.main --release -o duplotrain
```

The first line fetches the one package of Blood's that `package.lock` names; once on
a computer is enough. On Windows write `-o duplotrain.exe`.

```
duplotrain pieces                                        # the catalogue
duplotrain sets                                          # known boxed sets
duplotrain solve --set 10874 --set 10882 -o out          # "we own these boxes"
duplotrain solve --curve 12 --straight 4 --switch 2 -o out
duplotrain solve --inventory mybox.json -o out           # a file like {"curve": 12, "straight": 4}
duplotrain check out/loop_01.json                        # closure report
duplotrain classify out/loop_01.json                     # what trains do on it
duplotrain render out/loop_01.json -o picture.svg        # PNG, SVG or PDF
duplotrain networks --switch 2 --curve 4 --buffer 2      # track without a loose end, passing loops too
duplotrain perfect --set 10874 --set 10882 -o best       # where every train sweeps everything
duplotrain gui                                           # interactive designer
duplotrain demo                                          # the classic oval
```

`duplotrain COMMAND --help` lists the options of a command.

`solve` prints a ranked table: loops standing on the floor first (a column counts the
pieces on bricks), then by score, of 100 points at most: 40 for an exact fit, 25 for
using the whole box, 15 for dense track, 10 for a square floor plan and 10 for using
every kind of piece, less 3 for every dangling branch. A forced fit loses 8 for each
millimetre. `solve -o DIR` saves the top loops as `loop_01.json`, `loop_01.png` and
so on, replacing the `loop_NN` files an earlier run left in `DIR`. Layout JSON stores
places as exact coefficients, so a reloaded layout still passes the exact closure
test.

A loop that passes a switch leaves its other branch open. The table counts such
stubs, and a picture marks them with a red arrow:

![Oval with a switch worked in](docs/oval-with-switch.png)

The search finds the shortest loops first, lengthening them a piece at a time from
`--min-pieces` up to `--max-pieces` (by default the whole box), and ranks the first
`--max-results` it finds. With reversing loops on (below) it then looks for as many
teardrops, no longer than the loops it has come to, with the states that are left:
teardrops are longer than the shortest loops, which would otherwise take every place.
They need a switch and a straight for the stone; for a box without these `solve` says
that it looked for none.

`--set` knows the 2018 wave (10874 Steam Train, 10875 Cargo Train, 10872 Bridge &
Tracks, 10882 Track pack) and the 2025 sets (10425 Tunnel, 10426 Bridge expansion,
10427 Interactive Adventure Train, 10428 Big Interactive Community Train) with
per-set piece counts from the published inventories — repeat a flag to own a set
twice. Sets also contribute their **action stones** (below).

`duplotrain check` looks at the geometry of every recorded joint, not only at which
connectors are joined. It accepts a closed layout whose joints are all exact, and
with `--slop 5` also a forced fit: one with no open end, whose joints lie up to 5 mm
apart in **all**. A wrong height or heading, two road plates or the wrong parts of a
bridge never pass. Of open ends it lists the five closest pairs that could join, with
their gap on the floor plan and in height, those that meet but cannot join, and those
that no other open end could join. It checks no collisions away from the joints;
**Check layout** in the editor does. The editor measures the joints of a layout anew
whenever it loads one, so an exported forced fit cannot become an "exact" layout.

Every command ends with exit code 0 when it has done what was asked, also when a
search found nothing; with 1 when `check` does not accept the layout or a command
cannot do its work; and with 2 for wrong use, an unknown `--set` for example, or a
file that it cannot read.

## Action stones and reversing loops

The coloured inserts that clip onto a straight are modelled as accessories: red stop,
yellow horn, blue refuel, white lights, and — the interesting one — **green
direction-change**. A layout doesn't have to be a plain closed loop to run forever:

![Reversing teardrop](docs/teardrop.png)

With reversing loops enabled (`--reversing`, on automatically when your `--set`s
include the green stone; in the editor a checkbox, ticked at first if you own one)
the solver also proposes **teardrops**: the walk closes into the switch's *other
branch* instead of back on itself. On a *stem-tailed* teardrop the train always exits
through the stem, bounces off the direction stone on the tail, comes back in and
trails through the points — endless running from one switch, twelve curves and a
straight for the stone, as in the picture. Switch + 12 curves make exactly three
distinct teardrop shapes, one of them stem-tailed; the solver proves it.
`duplotrain solve` lists only the teardrops that bring the train back — stem-tailed,
with a straight on the tail — and saves each with the stone clipped onto that
straight; the editor also offers the others, such as the branch-tailed kind, which
[never returns the train](#driving-and-the-looping-ladder) to its tail.

In the editor, stones are armed from their own palette and clipped onto straights
with a click; buffers cap open ends (their bumper face draws as a bar and is not
clickable); layouts count as *closed* when every real connector is mated — a buffered
siding is finished, not dangling.

## The editor

The same editor runs in two places. **In the browser** it needs no server: its engine
is one WebAssembly file, built from the sources in [`engine/`](engine/README.md), and
nothing leaves the browser. It is published at
<https://senegrom.github.io/duplotrain/> from each push or manual run on `main` that
passes every check ([docs/editor.md](docs/editor.md#checks-and-deployment)).
`node scripts/build-site.mjs` makes the same static site in `webapp/dist/` for any
other host; its security policy is in an `.htaccess`, and with `--pages` in the page
as well, for hosts like GitHub Pages where one cannot set headers. **On the desktop**
`duplotrain gui` serves the editor from the program itself, on this computer alone,
and opens it in your browser.

The browser tab and Home Screen use the app's own toy-train icon. On iPhone or iPad,
use Safari's **Share → Add to Home Screen**. See [app icons](docs/icons.md) for the
editable source and exports.

Because DUPLO only ever connects on the exact lattice there is no freeform dragging:
arm a piece variant in the palette, click a red open-end arrow and it snaps on.
Junction stubs are clickable ends like any other, and piece counts come from your
editable inventory (a click adds a whole boxed set). **Close the loop**, above the
palette, hands the layout to the completion solver and lists what it finds, each with
its gap (exact or forced). Point at a suggestion to see it as a ghost; **Preview**
keeps the ghost, brings it into view and unlocks **Apply**. Any edit, of the
inventory too, withdraws the suggestions. Export/import round-trips the same
exact-geometry JSON the command line uses. On phones the canvas sits above the
scrolling controls: drag to pan, pinch or use +/− to zoom, and use the Remove tool to
delete a stone or piece.

Closing a layout keeps every placed piece where it is, grows from one open end, and
looks for the ways to reach the other — respecting collisions with the existing
track, the floor it stands on and the bridge's joints, and re-entering its open
switch branches when they help. That is also how to finish a layout from a file:
import it, and press **Close the loop**. A search is a resumable job that reports
whether it exhausted the inventory or stopped at its limits; one stopped at a limit
never proves that no layout exists. [docs/search-jobs.md](docs/search-jobs.md)
describes Find more and Search harder, and
[docs/bridge-completion.md](docs/bridge-completion.md) the stages.

Beyond closing loops, the editor keeps a bounded undo/redo history of track, owned
pieces and sandbox mode, checks a layout for open connectors, sampled overlaps and
stock shortages, saves and opens portable projects (the session plus view and search
settings) with append-only local copies, and traces a test train from a chosen start
through the drive model. [docs/editor.md](docs/editor.md) states those contracts;
[docs/performance.md](docs/performance.md) and
[docs/search-correctness.md](docs/search-correctness.md) describe how the searches
stay fast and why their pruning is sound.

## Driving, and the looping ladder

Geometry closing is necessary, not sufficient: switches have *state*. A train is
simulated with real points semantics — a **facing** move (in at the stem) follows the
tongue; a **trailing** move (in through a branch) pushes through and **forces the
tongue to the branch it came from**, like the real unsprung DUPLO points. Direction
stones bounce the train once per pass; stop stones park it; buffers and open ends end
the run. There are finitely many states, so every run ends or repeats itself, and
`duplotrain classify layout.json` decides, by exhaustive simulation over every
starting position, direction and initial tongue setting, where a layout sits on the
ladder:

| level | meaning |
| --- | --- |
| **locally looping** | some placement runs forever |
| **looping** | every placement runs forever |
| **completely looping** | …and every run covers the whole track |
| **perfectly looping** | …sweeping every tile in both directions, infinitely often |

It prints the verdict and, unless the layout is perfectly looping, a counterexample
start; it refuses a layout without drivable track, and one whose joints do not fit
exactly, which `duplotrain check` lists. The number of runs is known before the
first: above 100,000 (`--max-runs`) there is no verdict, not even a partial one, and
none either when a single run is not decided after 100,000 steps.

Findings the simulator proves about real DUPLO:

- Any reachable open end, or buffer without a direction stone at its face, admits a
  doomed start (run off the tip, or park against the bumper), so everything from
  *looping* up requires every end mated or guarded by such a reversing terminator.
  The open tail therefore keeps a teardrop *locally* looping — wonderful, but keep
  the toddler from placing the loco at the very tip.
- A plain loop is *completely* but never *perfectly* looping: runs are one-way. Clip
  one green direction stone mid-piece on a straight and it becomes **perfect** —
  every run ping-pongs, sweeping everything both ways. (A stone at a piece's end face
  only turns trains that run into that face: after that they go round one way for
  ever.)
- Teardrops come in two flavours: **stem-tailed** (the classic: every time round, the
  train trails the points, which turns the tongue, and goes round the other way next
  time) and **branch-tailed** (a one-way trap: the train goes round its circuit and
  never back to the tail). Only the first composes further.
- Join two stem-tailed teardrops through their tails and you get the **dogbone** —
  perfectly looping with *no stones at all*: the lobes themselves reverse the train.

![Dogbone](docs/dogbone.png)

## Networks and perfect track

Two layouts count as the same here when their track centrelines are congruent curves
in space (rotations, translations, reflections; `z` included, so bridges distinguish)
— which straight carries the stone, or whether a level crossing stands in for a plain
straight, doesn't change the curve. The comparison is exact and does not see where
one piece ends and the next begins
([why](docs/search-correctness.md#centreline-identity-is-independent-of-piece-boundaries)).
`solve`, on the other hand, tells loops apart by their pieces.

**Closed networks.** A loop is one walk round; a network may use all branches of its
switches. `duplotrain networks` finds the closed ones — every connector mated or
sealed, passing loops and capped sidings included — by going on, each time, at the
first open end. It shares the loop search's collision model, bridge underpasses
included.

**Perfect track.** `duplotrain perfect` lists perfectly looping track, with its
stones clipped on, and finds it in three ways:

- **rings**: a closed loop and one direction stone in the middle of a straight;
- **dogbones**, which need no stone: a stem-tailed teardrop and its loop once more,
  tail to tail, with up to two of the straights that are left between them;
- **networks** with a **reversing terminator** at every buffer: a direction stone at
  the face where the buffer is joined, so that every approach bounces off the wall
  (shuttles, capped teardrops). Besides these, none or one more in the middle of a
  straight is tried, not every combination of several. The teardrop with a buffer
  behind its tail has a search of its own, which finds it in a large box as well; the
  list calls it `teardrop`.

```
duplotrain perfect --curve 12 --straight 4 --use-all        # 4 rings: an oval, two parallelograms, a rounded square
duplotrain perfect --straight 3 --buffer 2 --stones 2       # shuttles
```

`--stones` counts the direction stones you own besides those of your sets; it is 1 if
you name no set. A stone needs a plain straight, and only layouts found perfect are
compared: one whose level crossing leaves no place for the stone never hides the same
curve with a straight there.

**Check whether the search finished.** `solve`, `networks` and `perfect` say when a
limit stopped them: `--max-nodes`, `--max-results`, or `--max-pieces`, which for
networks is 18 unless told otherwise or with `--use-all`, because every piece more
takes the search several times as long (the rings, teardrops and dogbones of
`perfect` have no such limit). Without such a line the box holds nothing else of the
kind that was looked for. With it, an empty list is no proof that there is nothing.
That a listed layout is perfect is proven in either case, by trying every train on
it; one with too many switches for that is counted, not listed. For larger boxes,
build a layout in the editor and let `duplotrain classify` judge it.

The switch dynamics yields a little theorem the machine confirms by exhaustion. A
capped arm **sends a train back** through the branch it came from and leaves the
tongue there, so of three capped arms on one switch a train only ever sees two
(looping, never completely). Only a lobe, track from branch to branch, turns the
tongue every time. Hence with one switch only the teardrop is perfect, its tail
ending at a stone, with two only the dogbone, and with three nothing is, however long
the track: `desktop/ceiling_tests.blood` tries every way to wire them.

## How the solver works

Depth-first search that walks track outward from an anchored origin, over the
geometrically distinct traversals of each piece type (a straight contributes one
move, a curve two — its left and right readings), trying homeward moves first so
small gaps close promptly. It runs in passes of growing length, each finding every
loop or completion of up to that many pieces, so the shortest come first and a broad
box cannot drown the search in long walks. It prunes, conservatively: headings that
the remaining pieces cannot swing back to the anchor's, positions they cannot reach
home from, placements that overlap existing track (respecting elevation, so a
sufficiently high bridge legitimately crosses over), joints where two overhanging
road plates would claim the same floor, and joints the bridge's parts cannot make, or
in a completion track under the floor ([bridge joints and the
floor](docs/search-correctness.md#bridge-joints-and-the-floor)). A box whose curves
cannot turn a full circle closes no exact loop, and a plain loop search says so at
once ([why](docs/search-correctness.md#a-fresh-loop-must-turn-a-full-circle)).
Switches and crossings leave *open stubs* which the walk may later enter —
figure-eights and re-joining branches emerge from that rule alone. Found loops are
deduplicated by a canonical signature invariant under rotation, reversal **and
reflection** — the mirror image is generated explicitly per piece from its geometry,
since walking a chiral loop backwards is not its mirror image.

The searches also work backward: exact reverse-reachability tables and, for longer
tails, exact linear bounds per arrival heading reject any branch whose remaining
traversals cannot reach the closing target (a fresh loop's origin face, a
completion's selected end; for a network, another open end or a junction the walk
places). In loops and completions a separate turn bound keeps a crossing from lending
a curve's turn. The pruning removes only branches without closures: exhaustive and
result-limited searches return the same solutions as without it, and the independent
collision audit still checks every returned candidate.
[docs/search-correctness.md](docs/search-correctness.md) gives the argument,
[docs/performance.md](docs/performance.md#reverse-reachability-tables) the horizon
and budgets, and [its benchmark](docs/performance.md#measuring) the measurements.

Elevation is modelled (ramps carry `z`; closure requires returning to the anchor's
height). Blanket collision clearance is 120 mm; underpass-enabled pieces add a
separate, provisional clearance rule near the bridge crest: from 42 mm up their deck
clears a train below. All searches apply the same rule.

Exactness doesn't cost fractions: every real piece turns in 30° steps and measures in
twentieths of a millimetre, so positions live in the scaled cyclotomic ring
(1/20)·ℤ[e^{iπ/6}], where rotation is an *integer* 4×4 map. A search runs on this
grid when all its track lies there, and falls back to the general ℚ(√2,√3) field,
which is several times slower, for anything off it — a catalogue's piece on the 45°
lattice, say ([the grid and exact
places](docs/search-correctness.md#the-grid-and-exact-places)).

**Current limits worth knowing:**

- `duplotrain solve` finds *driving loops* — one closed train circuit. A passing
  loop (both switch branch-pairs connected) is not a single circuit: `solve` shows
  its second track as two dangling stubs, while `duplotrain networks` finds such
  networks. (The editor will happily close a hand-built passing loop's siding, too.)
- With the measured crossing geometry, no figure-eight closes within 6 mm from up to
  16 curves and 4 straights: the solver instead uses the crossing straight-through
  with its other route dangling. Blame the lattice, not the box.
- Collision checking is sampled discs along centrelines: exact-touch parallel tracks
  are legal, sub-2 mm grazes may slip through. A level crossing's road plate is
  sampled across its width with discs of its 16 mm overhang, and its corners with
  smaller ones: it claims its 160 × 160 mm and no more, and a corner may lie some 5
  mm in another plate before the check sees it. Past its ends track claims 16 mm, a
  little more than a connector's 12.8 mm tab, across its whole width: other track may
  cross 14 mm in front of an open one (a switch's unused branch, a teardrop's tip),
  no nearer.

## Where things are

| Folder | What is in it |
| --- | --- |
| [`engine/`](engine/README.md) | everything about track, in Blood: pieces, exact places, layouts, the searches, trains and the editor's session; compiled into the program and into the page's module |
| [`desktop/`](desktop/README.md) | the program, in Blood: the command line, networks and perfect track, the looping ladder, pictures, and the server of the local editor |
| `page/` | the editor's page: HTML, CSS, JavaScript and icons, the same on both hosts; after a change `node scripts/build-page.mjs` puts them into the program |
| `webapp/` | what the static site adds to it: the engine's worker, its loader and the service worker for the offline copy |
| `scripts/` | the builds of the site, of the page's module and of the icons, and what puts the page into the program, in Node |
| `tests/`, `benchmarks/` | see [Tests](#tests) and [Measuring](docs/performance.md#measuring) |
| [`docs/`](docs/) | how the searches work and why they miss nothing, the [editor](docs/editor.md) and its [security](docs/security.md), pictures |
| [`theory/`](theory/README.md) | the state law and its proof in Lean |

## Tests

```sh
blood test                               # the engine and the program
node --test                              # the page, the builds, the recorded sessions, the program from outside
npm ci
npx playwright install chromium webkit
npx playwright test                      # the editor in real browsers, served by the program and as the site
```

The Blood tests stand beside the sources, as `NAME_tests.blood`. The others run on
Node (CI has version 24) and want the program in the repository's folder; `npm test`
runs those that need neither it nor a browser: the page, the builds and the recorded
sessions. [`tests/data/`](tests/data/README.md) keeps recorded answers that the
engine and the program have to repeat: on catalogues, layouts and searches, in whole
sessions of the editor, and on the command line. CI runs all of this on pull requests
and pushes to `main`, compiles the page's engine again and compares every byte, and
publishes the site only when everything has passed
([docs/editor.md](docs/editor.md#checks-and-deployment)); the Lean workflow checks
proof changes independently.

Among what they hold: the `L,R,R,L` snake equals four straights exactly, and
`R,R,L,L` misses by exactly `448 − 256√3` ≈ 4.59 mm; 12 curves make exactly one
circle, the starter box exactly four shapes with all its pieces, and 12 curves + 6
straights exactly 18 loops, those that leave pieces in the box included.

## Result galleries

What earlier searches found. Bridges have one colour in these pictures; today a
picture colours track by its height.

- [`perfect-gallery.png`](docs/perfect-gallery.png),
  [`perfect-gallery-2.png`](docs/perfect-gallery-2.png) and
  [`perfect-gallery-wild.png`](docs/perfect-gallery-wild.png): perfect track. Only
  the Serpent, a ring of curves alone, would not pass today, when a stone needs a
  straight.
- [`perfect-gallery-switches.png`](docs/perfect-gallery-switches.png): perfect track,
  and two yards with a third switch for a parking spur, which are looping but not
  perfect.
- [`crossing-gallery.png`](docs/crossing-gallery.png): perfect track that passes
  under its own bridges.
- [`topology-gallery.png`](docs/topology-gallery.png): two linked rings, and a knot.
- [`figure-eight.png`](docs/figure-eight.png): an eight through crossing 6376; 24
  curves and 2 straights close as a 9.2 mm forced fit.
- [`flyover-eight.png`](docs/flyover-eight.png): an eight over the bridge; 18 curves,
  8 straights, 2 ramps and 2 arches close exactly.

---

duplotrain is free software: you may use it, change it and pass it on under version 3,
and no other, of the [GNU Affero General Public License](LICENSE). It comes without any
warranty. What is compiled into the program has licences of its own: [Blood's library,
and what follows FreeBSD, Python and Unicode](engine/LICENSE-blood.txt), [the letters in
pictures](desktop/LICENSE-dejavu.txt), [how pictures are
painted](desktop/LICENSE-agg.txt), and [the help pages and
tables](desktop/LICENSE-terminal.txt). The ready-made programs also come with the
notices of what Blood's library has from others, and the one for Linux with that of its
C library, musl.

*Not affiliated with the LEGO Group. LEGO and DUPLO are trademarks of the LEGO
Group.*
