# Interactive completion and train analysis

The editor's interactive tools advance bounded engine jobs through short requests.
There is one job per session. It owns its starting layout, available inventory,
endpoints and settings; changing the content, restarting the engine or starting a
different job discards its old continuation. No job request edits the layout. A
search refuses a layout with a joint that is wrong in height, heading or kind, and a
train analysis one with any joint that does not fit exactly.

## Completion controls

**Close the loop** starts with eight alternatives. **Find more** raises that
allowance to 16, 32 and then 50 distinct layouts, retaining the current search's
suspended traversal. Alternatives are told apart by the track as built: which pieces
are added, where each lies, and which new joints it makes. A piece that lies the same
turned round (a straight, a level crossing, a crossing) counts once whichever end it
was laid by, and so do the same pieces found from the other end of the gap. **Search
harder** raises both the node allowance and the maximum added-piece count, up to 16
times the initial stage budget and 128 added pieces. Its result allowance also
increases. Pagination builds eight candidate cards at a time; sorting never changes
the underlying candidate identity used for Apply.

**Pause at next checkpoint** stops the engine at its next checkpoint, without
destroying its worker or undo history, and publishes the accepted suggestions.
**Resume** continues the stored job. A preview arriving while the search is running
is not directly applicable: the engine must first publish its candidate revision.

Publication sends the page shown, not every suggestion; the engine keeps them all
until the next edit or search. Applying a suggestion is one normal, undoable edit and
releases the old job. Starting a new search withdraws the suggestions published
before it, in every tab: one still showing them is refused the next page or Apply it
asks for and drops them.

Once the search is gone, because a train analysis replaced it or it expired, the
engine still pages and ranks its suggestions as the search did, so the cards, their
pages and the ranking stay; Find more, Resume and Search harder then need a new
search. A tab that did not run the search, one reloaded or a second one on the same
server, is told of the published suggestions with the state: it shows their first
page in discovery order, pages and ranks them like any other, and needs a new search
for more.

A request that fails on its way to a local server ends the search for the page while
the engine still holds it: the next page asked for publishes what the engine has
found, and the search is there again, paused if it was running; until that
publication has arrived the page shows what was published before.

Ranking choices are discovery order, added-piece count, footprint area, scarce stock
consumption, new junctions and new bridge parts. Exact candidates rank ahead of
forced fits. A ranking selects the best of the candidates found, not a globally
proved optimum. The scarce-stock score sums each added count divided by the
corresponding available count, with a denominator of at least one. Footprint ranking
uses the size of the layout that the editor shows; it is not a substitute for the
room check below.

Every request of a search carries the chosen ranking, so a ranking chosen while the
search runs applies from its next checkpoint, starting at the first page. One chosen
during the search's final publication, Check layout, Test train or a train analysis
is asked for once that ends, again from the first page; one chosen while Find more,
Resume or Search harder starts applies from the first page as well. One chosen during
any other request applies from the next page asked for.

Per-piece exclusion checkboxes, and the junction/bridge shortcuts, affect the next
new search's available pieces, not owned inventory or existing track. A paused search
retains its captured exclusions and room constraints. Its preview draws the captured
room and keep-out rectangles even when new values have been typed for the next
search. Sorting the current result sample is allowed.

### Room and keep-out rectangles

Enter `xmin, ymin, xmax, ymax` in centimetres; keep-out regions use one rectangle
per line. These opt-in restrictions apply to the whole layout, including its existing
track, at every elevation: they are floor-to-ceiling regions, not height-specific
obstacles. A base already outside the restrictions is rejected without moving or
discarding pieces. The existing track is checked once, when the search starts; each
candidate is then checked for the pieces it adds.

Checks use route samples at 4 mm intervals, half the track width, catalogue end
overhang and an additional half-sampling-interval guard. Segments are tested against
the expanded keep-out boxes. Borderline fits may be conservatively rejected. This is
a sampled model of the track footprint, not a certification of real-world furniture,
support or train clearance. The solver's independent joint, stock and collision
checks remain separate. Up to 32 keep-out rectangles are accepted; coordinates must
be finite and within 10,000,000 mm of the origin.

Optional restrictions and ranking are project preferences. They are not part of the
layout, session or autosave formats, and projects without them open with the
defaults.

## Closing all gaps

**Close all gaps** accepts two to ten open ends and always plans exact, non-reversing
joins; the slop and reversing settings belong to **Close the loop**. It chooses a
constrained end, tries possible mates and alternative completions, debits the shared
remaining stock, and backtracks when a choice prevents a later gap from closing.
Already matching, compatible ends are joined without adding pieces. Only a complete
plan reducing the open-end count to zero is offered, and only when it is small enough
to be saved and loaded again.

Ends that meet but cannot join (a straight against a ramp's top) are refused before
the search starts, naming their pieces. Track that already overlaps itself, apart
from ends that meet, is refused too, since no plan could then be overlap-free as a
whole. An open bridge end that no piece left and no end meeting it could join makes
every plan impossible, and the job says so at once. Forced fits already in the track
stay as they are. Each pair's addition is checked when that pair is solved: its
pieces for overlaps against all the track before them, its new joints, the stock left
and the remaining added-piece allowance.

The plan search tries at most eight distinct alternatives per pair, permits at most
128 added pieces across the whole plan, and has 335,000 nodes for all of them, as
many as the stages of one gap together. Each pair's search gets the job's search
effort, so Search harder raises its stage budgets as well as the depth and the shared
allowance. This is a bounded planner, not an exhaustive enumeration of all possible
networks. A limited or finished bounded search with no plan does not establish
impossibility. Pause/Resume retains its current backtracking stack. Search harder
starts a new bounded outer plan search while retaining prior accepted plans for
deduplication; it does not resume every outer decision. The search for a single gap
continues where it stopped.

## Engine continuation and limits

A search is a walk that keeps its own stack (`Walk` in `engine/search.blood`). It
runs to its next event: a pause after every 32 nodes, a layout that closes, a limit
it has reached, on nodes, results or added pieces, or its end. Whoever runs it
answers which layouts count, and may raise the limits; the walk then goes on exactly
where it was, with its stock, its collision field and its reverse tables.
`duplotrain solve` runs the same walk from its first node to its last (`Loops`).

Interactive single-pair jobs run the stages of
[bridge-completion.md](bridge-completion.md) in order. An exact ordinary stage
alternates endpoints ([performance.md](performance.md#editor-closings)); forced fits
and reversing closures are not direction-equivalent, so those stages grow from the
chosen end only and run until their own limits stop them. Stage node budgets are
shared across directions, not multiplied for each direction. Templates are made apart
from the search, and their bounded list is made again when a higher depth is
requested.

Every candidate has been checked for overlaps with its final pieces by whatever
produced it: the search, the templates, or the expansion of a whole bridge into its
parts. The base, stock, size, joint and room checks run there too, before it counts
as a result; the job then keeps one candidate per physical track and only those that
the editor could save and load again. A search that sets a closure aside for that
says so, and running out of search then proves nothing.

A direction that runs out of search settles the rest of its stage, since the reversed
problem has nothing more either; in the full-inventory stage it settles every stage,
since the others search subsets of its stock and moves. A walk too long to follow
([search-correctness.md](search-correctness.md#completion-paths-can-revisit-all-free-junction-ports))
stops its direction for good, and the search says so unless a settlement covers that
direction. Search harder cannot lift the cut: it is offered only while another stage
or direction can still go further.

One tick processes at most 32 events of a search, or 32 train runs. The engine looks
at no clock for that, so the same requests have the same answers in the browser and
from the local server. This is not a hard execution deadline: preprocessing, a bridge
expansion, validation or one train run can take longer.

The editor keeps its controls busy for the whole job rather than per request, so they
do not flicker between ticks, and it refuses any other engine request until the job
pauses or finishes: an edit, a check or a train run between two ticks would change
the session under the job or take the engine from its next tick. Request IDs, job
IDs, revisions and client generations prevent results from an old problem from being
applied to new content. Jobs expire after 20 minutes without a request, checked on
the next access, and are released on content changes or when another job starts.

## Finding and checking train routes

**Best settings for this start** tries all initial switch assignments for the
selected inward start, and **Best route / check all starts and settings** does so for
every valid inward start, within the chosen budget. Choose maximum lifetime coverage
or maximum repeating-cycle coverage. The report identifies the checked scope,
completed runs, required runs, best witness and a counterexample where applicable. A
counterexample breaks the weakest property that failed, as `duplotrain classify`
reports it: a run that does not loop if there is one, else an endless run that misses
some track, else one whose repeating cycle does not traverse every piece both ways.
**Load and trace best route** and **Load counterexample** fill the existing
start/switch controls and run the normal trace without changing track geometry. A
request that fails ends the analysis.

The analyser drives the same trains as Test train and `duplotrain classify`
(`Drive`), not a second simulator. It separately counts drivable pieces visited at
least once and drivable pieces in the eventual repeating cycle. A transiently visited
bridge is not necessarily part of the repeating circuit. Default run allowance is
20,000, adjustable from 1 to 100,000; each run has at most 10,000 steps and the job
has a shared allowance of 10 million traversal steps. Work is chunked between runs
and can be paused and resumed. Run or step limits produce an incomplete report, never
a universal verdict. Optimality and the looping classification appear only after
every run in the explicitly requested scope produced a verdict.

A completed analysis concerns that unchanged layout and this model's switch and stone
rules. It says nothing about different topology, later stone additions, physical
obstructions or external intervention during a run. Initial switch witnesses remain
per-run settings, not persistent layout geometry.

## Shared API

Interactive completion uses `/api/search/start`, then `tick`, `page`, `pause`,
`resume`, `continue` (Find more, and with `harder: true` Search harder) and
`publish`; subsequent requests carry the job ID and current revision. Every job reply
names the ranking (`sort`) its page was built with. A state never lists every
suggestion: while some are published (see Completion controls) it names them by one
page in `search_job`, the job's own reply in the state `publish` returns and
otherwise their first page in discovery order, with `status: "published"`, `found`,
`page`, `sort` and `candidates`. A `page` request that does not name the search the
engine holds, because that is gone or the tab never ran it, is answered in that same
form from what was published. Train analysis uses `/api/routes/start`, `tick`,
`pause` and `resume`.
