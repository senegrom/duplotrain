# Bridge-aware editor completion

**Close the loop** looks for ways from one open end to another in stages, the quick
ones first: the templates (skipped when reversing loops are allowed), ordinary curves
and straights, one complete standard bridge plus ordinary track, and finally the full
remaining inventory. A template is a run of ramps and arches, straights, curves of
one hand, straights and another such run, composed exactly and compared with the
target; that finds the common rings at once. The bridge stage is a heuristic, not a
proof of completeness. Other elevations and multiple bridges still use the general
search. Plain and bridge stages look for ordinary closures alone even when reversing
loops are allowed; the full-inventory fallback also searches reversing closures.
Collision and underpass thresholds are the general search's, and every stage keeps to
the bridge's joints and the floor
([search-correctness.md](search-correctness.md#bridge-joints-and-the-floor)).

Without reversing loops, two proofs can end a search before any stage, and the job
names them as its stage: the joint check, for a bridge end that no piece left and no
end meeting it could join, and then the height check, for ends further apart in
height than the pieces left could climb.

The bridge stage lays ramp, arch, arch and ramp in one move, as one piece with their
exact four segments and their sampled height profile. It needs two ramps and two
arches in the box and two ends on the floor. Reserving three extra piece slots
accounts for its four real components. Before it counts, every candidate is expanded
into its real pieces and checked for inventory, real-piece depth, exact joints among
the new pieces, and collisions against the actual joints. Action stones and all
existing pieces and joints are retained, so a base with a deliberate forced fit keeps
its candidates. No whole bridge appears in saved layouts.

A search starts with plain, bridge and full-inventory budgets of 25,000, 250,000 and
60,000 nodes. If curves and straights are already all the box a walk can place (a
buffer, an off-ramp or a ramp with no arch joins no walk), only the full-inventory
search runs. A job's `searched` count accumulates across stages instead of
restarting, and **Search harder** resumes the same job with larger budgets
([search-jobs.md](search-jobs.md)).

## Regression case

`tests/fixtures/bridge-gap.json` and `tests/fixtures/bridge-completed.json` are two
layouts. The former has 59 pieces and two open ends; the latter retains them and adds
16 curves, four straights, two ramps and two spans. The search is not told of that
one. The default request (`max_pieces` 26, `max_results` 8, no slop) finds eight
24-piece extensions from either end, with a finite and with an unlimited box; node
counts are in [performance.md](performance.md#representative-times).
`engine/jobs_tests.blood` wants the same eight from both ends, closed and free of
overlaps, after the same number of nodes, and `tests/web/benchmarks.test.mjs` asks
the page's module with both boxes. These are model-validated layouts, not
measurements of real bridge clearance.
