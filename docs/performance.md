# How the searches stay fast

A shortcut here may change how long a search takes, never what it finds: the same
layouts in the same order. [search-correctness.md](search-correctness.md) gives the
reasons. Tests hold the results and the number of nodes of every recorded search, not
its time. (A node is a place that a walk comes to; `solve` calls them states.)
Neither clock nor chance has a part in a search, so these numbers are the same on
every machine.

## Measuring

`node benchmarks/run.mjs` prints a line about the run and then one line of JSON for
each of its cases: the median time of `--repeats` runs (3 unless told otherwise) in
milliseconds, the nodes and what was found.

- `gap:` closes gaps as **Close the loop** does, in the page's module: four small
  ones, the reported bridge gap of 59 pieces from either end with a finite and an
  unlimited box, and the same gap beside 10 and 40 loose circles;
- `check:` runs Check layout and asks for the state on the closed bridge, alone and
  beside so many circles that there are 539 and 1,499 pieces;
- `state:` asks for the state with eight suggestions in it;
- `box:` runs `duplotrain solve` on five boxes, from the program's start to its end;
  `100 shortest teardrops` finds 100 loops first, and then the 13 teardrops that
  are no longer than those.

A part of a name chooses cases: `node benchmarks/run.mjs gap:`. The `box:` cases
need the program, `duplotrain` in the repository's folder or the one that `--program`
names; without it they are left out. `ENGINE=other.wasm` measures another build of
the page's module. Compare two builds on an otherwise quiet machine.

## Places are whole numbers

All built-in track lies on a grid
([which](search-correctness.md#the-grid-and-exact-places)). There a place is six
whole numbers, turning by 30 degrees only swaps and adds them, and laying a piece
costs a few additions. Off the grid the same search works with exact fractions, and
is several times slower.

What follows from a piece alone is worked out once (`Kit`): its distinct moves, where
it lies with each of its ports joined, its discs, its footprint at every heading, and
the lines it is drawn with. A search and an answer only turn them and move them into
place.

## Reverse reachability tables

A completion must bring its walk to the selected target, and a loop must bring it
back to where it began. Reverse breadth-first tables (`Reach`) hold every place on
the plan and, separately, every height from which that can be reached in at most k
traversals, for k up to ten (for heights up to thirteen), over the moves of every
piece in the box and every usable route of a junction that only the base has.
Reversing closures ask the same tables after a rigid motion.

The tables are paid for by the search: it gets the smaller of 4,096 steps of work and
an eighth of its limit on nodes at once, and earns 24 more with every node, up to
262,144. A layer that cannot be paid for yet says "maybe", and is asked for again
later. When a layer comes to be is therefore part of what a search does, and decides
how many nodes it takes.

A query asks the cheapest table first: the bounds for its heading, which reach to any
depth, then the heights, then the places. Beyond the layers that are built, up to
three moves deeper, it is decided exactly by a probe that goes forward from the
walk's place over the same moves and tests each level against the deepest layer, with
at most 1,024 places. For exact closures the bounds are on a place's own numbers, x,
y and the two diagonals, and for slippage on eight directions, including the (2, ±1)
and (1, ±2) axes. The last 4,096 decided answers are kept.

Slippage asks the same tables with physical distances. The places of a layer are
grouped by heading and sorted by their left edge: a query outside the box around its
group is rejected with four comparisons, and a binary search limits the rest.

Free transits through junctions lend traversals only when they are possible: a
junction still in the box must be placed and reached again by a return loop, whose
least length the tables prove, and a junction already placed must have a spare entry
within reach ([why](search-correctness.md#free-transits-need-a-reachable-entry)).
Turning is bounded separately from the number of traversals, and in a completion
without new junctions the longest pieces actually left bound the reach.

## One node

Each node works out its transit allowances, its reversing targets and what the rest
of the box can still turn once for all moves that start there. The moves are tried in
the order of a score: the distance of a move's end from a place one straight before
the target, or for a teardrop from an open stub if that is nearer, and what is left
to climb and to turn. So small gaps close promptly. A move that leads too far away is
rejected before the tables are asked, and one that the tables refuse before any disc
is compared.

An exact completion knows one way to lay a piece at its target for which there is
room. After its first 1,000 nodes it looks for another whenever a placement touches
that piece, and only then; a walk that leaves none is given up
([why](search-correctness.md#a-completion-keeps-room-for-a-piece-at-its-target)).

The walk keeps a stack of its own, so a search can rest at any node and go on from
there. The editor's jobs are made of that
([search-jobs.md](search-jobs.md#engine-continuation-and-limits)).

## Collision checks

Track is compared as clouds of discs whose centres lie 8 mm apart along it, or less.
A piece is tried against the boxes of all clouds that lie there, and against the
discs only of those that come near enough
([why](search-correctness.md#boxes-only-screen)); of its own discs only the ones near
the other's box are compared. A search tries a piece with the first cloud of its
body, and audits whole layouts only for its results: with larger bodies first, which
for plain track are one cloud in place of two, and with the bodies themselves only if
those overlap.

## Loops and networks

A fresh loop search skips right-handed moves until a turning move has been placed,
whenever every way to lay a piece of the box has a mirror twin
([why](search-correctness.md#loop-mode-explores-one-handedness)). The description
that stands for a loop is found element by element, going on only from the starts
that are still tied. A result's layout is put together from the places and joints of
the walk, without checking them again.

The search for networks prunes with the same tables: every open end of a closed
network must reach another open end or a spare port of a junction the walk placed, so
once no buffer or off-ramp is left in the box a node is cut when an end is stranded.
Each kind of piece has one turn to be the first, and is withdrawn after it, since
every network with it has been found by then.

Two networks are compared by their curves
([how](search-correctness.md#centreline-identity-is-independent-of-piece-boundaries)).
The 48 ways to lay a curve down are told apart by the headings of its runs and bends
first; only those that come first by that have their exact numbers worked out.

## Editor closings

The editor first tries templates: a run of ramps and arches, straights, curves of one
hand, straights and another such run. They are composed exactly and compared with the
target, without a search. The search stages, their order and node budgets are in
[bridge-completion.md](bridge-completion.md). Which end is the hard one is unknown in
advance, so each exact stage without teardrops runs one search from each end, in
turns that begin with 1,024 nodes and double, and the next stage starts from the end
that settled the previous one.

## Answers of the editor

An answer is written from the layout each time. Only the palette and the boxed sets,
which never change, are kept as text. A preview holds the drawing of the added pieces
alone ([compact previews](editor.md#compact-previews)). Check layout compares the
boxes of all pairs of pieces, and the discs only of those that come near each other.
Browser drawing and picking are described in
[editor.md](editor.md#drawing-and-picking).

## Representative times

On one of GitHub's Linux machines (four cores of an AMD EPYC 7763) with Node 24, the
fastest medians of five measurements. The nodes and what was found are the same on
every machine.

| Case | Pieces laid | Nodes | Found | Time |
| --- | ---: | ---: | ---: | ---: |
| `gap: half a circle` | 6 | 0 | 8 | 4.7 ms |
| `gap: two curves` | 2 | 133 | 8 | 4.2 ms |
| `gap: mixed` | 6 | 138 | 8 | 3.9 ms |
| `gap: half a bridge` | 7 | 0 | 8 | 2.8 ms |
| `gap: reported bridge, finite, forward` | 59 | 1,788 | 8 | 19 ms |
| `gap: reported bridge, finite, back` | 59 | 764 | 8 | 11 ms |
| `gap: reported bridge, unlimited, forward` | 59 | 1,948 | 8 | 18 ms |
| `gap: reported bridge, unlimited, back` | 59 | 924 | 8 | 11 ms |
| `gap: reported bridge beside 10 circles` | 179 | 1,948 | 8 | 20 ms |
| `gap: reported bridge beside 40 circles` | 539 | 1,948 | 8 | 27 ms |
| `check: closed bridge beside 0 circles`: Check layout | 83 | | | 0.1 ms |
| the same: state, 69 kB | 83 | | | 1.4 ms |
| `check: closed bridge beside 38 circles`: Check layout | 539 | | | 1.7 ms |
| the same: state, 408 kB | 539 | | | 8.4 ms |
| `check: closed bridge beside 118 circles`: Check layout | 1,499 | | | 10 ms |
| the same: state, 1,137 kB | 1,499 | | | 22 ms |
| `state: eight suggestions for the reported bridge`, 126 kB | 59 | | | 2.6 ms |
| `box: 12 curves, 6 straights, all loops` |  | 3,373 | 18 | 12 ms |
| `box: 100 shortest teardrops` |  | 8,560 | 113 | 29 ms |
| `box: at most 14 pieces with a crossing` |  | 2,948 | 100 | 17 ms |
| `box: steam train, bridge and track pack` |  | 2,694 | 25 | 13 ms |
| `box: every piece, one switch` |  | 11,488 | 0 | 14 ms |

## What the tests hold

`engine/frozen_tests.blood` asks every recorded search again and wants the same
results, in the same order, after the same number of nodes. In the recorded sessions
of the editor each reply of a search carries that number as `searched`, networks have
theirs in `desktop/networks_tests.blood`, and `tests/web/benchmarks.test.mjs` and
`tests/desktop/benchmarks.test.mjs` want those of the cases above. So a search that
takes one node more or less than it did fails a test, on any machine. Speed itself is
not tested.
