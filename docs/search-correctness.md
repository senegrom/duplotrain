# Search correctness and input boundaries

What a search leaves out without looking holds no result, and what comes from a file,
a page or a command line is checked before it counts. This page gives the reasons.
The searches, the pieces and the editor's session are in
[`engine/`](../engine/README.md#where-things-are); networks, curves and the looping
ladder are in [`desktop/`](../desktop/README.md#where-things-are).

Tests keep it so. `engine/reach_tests.blood` asks the same searches with their tables
and without them, on the grid and with exact places, and wants the same results from
all. `tests/data/` holds recorded answers: `engine/frozen_tests.blood` wants the same
results of every recorded search, in the same order and after the same number of
nodes (a node is a place that a walk comes to), and the same facts about pieces and
layouts; `tests/web/engine-sessions.test.cjs` wants the same answers in whole
sessions of the editor. What is in `desktop/` has its tests beside it.

## Joints, floor and bodies

### Bridge joints and the floor

The bridge's joint ([the pieces](../README.md#the-pieces); `Kind.mates`) is checked
wherever a walk makes a joint: a piece's entry against the connector the walk stands
on, a transit or a reversing closure into an open stub, and the closing joint, which
in a fresh loop is the first piece's entry. A fresh teardrop's tail ends where the
walk began, and never at an arch's foot, which would stand on nothing.

A piece of the box that cannot be joined at both ends, whichever way it is laid, is
left out of the search (`usable`): a buffer is, and so is a ramp with no arch to take
its top. It could be joined to the connectors of the box's other pieces, to those of
another of its own kind where the box holds two, and, in a completion, to the two
ends in question and the open ports of junctions the walk may pass; never to a sealed
face or to another open end of the base.

The first piece of a fresh teardrop needs a partner at its exit only, since its entry
is the tail's open tip; a ramp with no arch can lie there. A walk has one tip, so it
places one such piece, and none where the lobe would have no junction to close into:
one on the way with a third port to join, or the piece at the tip itself. To the
others a piece at the tip offers less than a joined one: its exit to the entry of the
piece after it, and a port to close into to the exit of the lobe's last. So which
pieces join a walk and which stand at its tip is settled together, as the largest
sets in which each piece has its place. The rest are left out as well, and using
every piece does not ask for them.

The reverse tables, the queries for later junctions and the collision exemptions
ignore the kinds of connectors, which only enlarges what they allow: two ends that
meet touch as joined ones do, whether or not they could join. The search for networks
checks the rule at its joins and attachments; `Layout.attach` and `Layout.join`
refuse such a joint, forced or not; the editor's templates try only the runs of ramps
and arches that the joints allow; and `Layout.joint_issues` names one recorded in an
imported layout, as Check layout does two ends that meet but cannot join.

A completion keeps every piece it adds, all of its track and not only its connectors,
at or above the floor its base stands on (`Layout.floor`): the base's lowest track,
and under an open connector of a bridge as deep as the piece reaches that goes there.
So an open arch foot, which rests on a ramp's top, stands a ramp's rise above the
floor. A piece's lowest point (`Piece.lowest`) is exact, since straights and arcs are
level and ramps climb evenly from end to end. A piece that would set any of its track
under the floor, such as one from a catalogue that dips between its ends or carries a
lower route the walk does not take, is never placed, and the templates drop such a
closure. A fresh loop has no floor, only heights relative to one another, so pictures
and the editor measure them from its lowest track.

### Track claims a stud of floor past its ends

Track is sampled as discs at most 8 mm apart along its centreline, with half its
width for their radius, so the disc at the end of a path would claim as much floor
past it as to each side. No track of the piece lies there: past an open end at most
the connector's tab, which is 12.8 mm long (LDraw part 6377), past a sealed face (a
buffer's bumper) nothing, and past a joined end the neighbour, whose own body claims
that floor. So a body reaches `TAB_REACH`, one stud or 16 mm, past each of its ends,
or its own overhang where that is longer. The samples whose discs would reach
farther, those nearer along the track to an end than the two radii differ, are left
out, and each has a row of discs of that reach across the track instead, no farther
apart than their radius: the second cloud of `Piece.body`. To the sides the body
reaches as far as it does anywhere, and past the end a stud across its whole width,
the two far corners of that band left round as rows of discs leave them. A body whose
discs are no larger than that reach has nothing to leave out: a road plate, sampled
with its overhang, and track no wider than two studs. The sample nearest a path's
middle always stays, which only a path shorter than its width less two studs would
lose: such a piece claims more than a stud past its ends.

The body is the piece's own, the same whatever is joined to it, in a search, its
audit and Check layout alike. Track may cross 14 mm in front of an end, with the 2 mm
that touching takes (`TOUCH`), and passing aslant may cut a far corner of the band by
some 9 mm of its diagonal: twelve curves and two switches close a teardrop whose
second switch ends its unused branch 11 mm from a curve, 5 mm² of the band's corner
in it, and it is listed. A bridge may go on from a raised straight's end over floor
track 14 mm in front of that end: the arch joined there lets track pass beneath it,
and the straight claims no more for being joined.

An audit exempts the pieces a piece is joined to, Check layout also those whose ends
meet its own. Over a base an audit checks the pieces a search added; contact inside
the base was there before. So over a base free of overlaps a search offers nothing in
which Check layout would find one.

A search tries a piece it would lay with the first cloud of its body only, against
every cloud of the track it starts from and the first of each piece laid since, and
leaves the small discs, like the fill of a road plate's corners, to the final audit
of each result (`Layout.overlaps`), which drops what the whole body refuses. That
audit asks larger bodies first (`Piece.swept`): discs of half the width at every
sample of the centreline, for a road plate its own body. Every disc of a body lies
inside one of those, at its height, so a layout clear of them is clear, and only one
that is not is settled by the bodies themselves, as Check layout settles each pair.

### A road plate claims its own floor

A body that overhangs its connectors by less than half its width, the level
crossing's 160 mm road plate over 128 mm of track, would with the centreline's discs
claim 64 mm of floor past each end that it does not cover, and two crossings with one
piece between them, 96 mm of floor between their plates, would be refused as
overlapping. Such a body is sampled across its width instead (`Piece.plate`): rows of
discs with the overhang for their radius, no farther apart than that radius, from one
side to the other, each row at the centreline's own samples. To the sides the body
reaches as far as its width, and past its ends as far as its overhang, its edges
scalloped by less than a seventh of the radius. Rows leave each corner round, 6.6 mm
of the plate's diagonal, and real track lays a second plate there: after eighteen
pieces its corner lies a 10 mm square into the first. Three discs of a quarter of the
radius fill each corner, inside the body: its second cloud. Every overlap audit
checks them with the rows; a search tries a plate with the rows alone and leaves a
corner to its final audit, which drops the layout. What an audit still passes at a
corner is the 2 mm that touching takes, the fill's own rounding and the scallops
between discs: over every pose on a millimetre grid, a corner up to 5.4 mm into
another plate and 3.7 mm into a straight, where the rows alone would pass 11.8 and
8.7 mm.

An overhang under 8 mm keeps the centreline's discs, since rows sampled where the
centreline is need discs of that size to cover a body, and so does a body more than
eighteen overhangs wide: a row costs what the centreline costs to sample, and
seventeen are the most a body is given. Two plates never mate (`Layout.join`).

### Potential joints are exact, not distance-based

Pieces do not move once they are laid. Two of them can become joined later only when
an open, unsealed connector on each already mates exactly (position, height and
opposite heading), or in a search with slippage lies off by no more than the play
that is left. While it lays pieces, a search therefore exempts from its collision
check the neighbour a piece is joined to and those possible later neighbours. The
final audit exempts only actual joints. Both exempt the whole neighbour, whatever the
piece's width. Checks remain sampled and inherit the catalogue's geometry and
underpass assumptions.

### Boxes only screen

Every cloud of discs has a box around its centres (`Hull`). Two discs can only
overlap when their centres are nearer on the plan than their radii together less the
touching margin, and their heights differ by less than the clearance. Two clouds
whose boxes are farther apart than that in x, in y or in height hold no such pair,
and are not compared disc by disc. The underpass rule only exempts further pairs.

### Completion paths can revisit all free junction ports

A crossing can meet its target on the route that a walk uses only after it comes back
to it. So the ports compared with the closing target and with the open stubs of
junctions are all the open, unsealed ones of a piece about to be laid, not only its
exit. These possible neighbours are exempt while the walk goes on; the final audit
still requires actual joints. Sealed ports, a second road plate and unrelated
obstacles receive no such exemption. Forced fits use only the play that is left.

A completion may consist only of joints and transits through junctions that lie there
already: the search begins with the round of no new pieces, even with an empty box,
but never offers an empty fresh loop. The limits on nodes and results apply to it as
to any other.

A walk is followed through at most 800 placements and transits (`MOST_LEGS`), and
laid with at most 400 pieces of the box (`MOST_PIECES`). A search that had to cut a
walk short does not say that it has seen everything: `duplotrain solve` tells of a
piece limit, and the editor that some walks were not followed.

## When a walk is given up

### Exact reverse reachability is an overapproximation

Reverse breadth-first tables (`Reach`) hold every place on the plan, with its
heading, and separately every height from which at most k traversals lead to the
anchor, the pose at which the walk has to arrive. Places on the grid and off it are
exact alike ([the grid and exact places](#the-grid-and-exact-places)). Keeping plan
and height apart avoids multiplying states for bridge routes: each may admit a
different route, which enlarges the allowed set. Stock counts, connector kinds, the
pieces' bodies and collisions are also ignored. Absence from either table proves a
tail impossible; a closure still requires actual coupled 3D geometry, the pieces,
exact joints and the final audit.

A transit consumes two compatible free ports of one junction and no new piece. Each
junction contributes at most half the number of its free ports that have a free route
partner. Summing that bound over the junctions, and adding a conservative bound for
those still in the box, prevents lone stubs on separate switches from being counted
as transits. No matching or collision assumption can undercount routes.

Reversing targets use the same tables after an exact rigid motion moves the target
onto the anchor. A junction still in the box must first be placed, then the walk must
reach one of its spare ports within the remaining traversals. Queries worked out
beforehand cover every geometrically distinct way to lay it and every spare port,
ignoring what precedes it. Distance and heading to the original end cannot prune a
walk while such a junction could supply another target: a teardrop is found even
where the end the walk was meant for lies 100 m away.

Plan, height and the bounds below share one allowance of work
([performance.md](performance.md#reverse-reachability-tables)). A layer is built
whole or not at all, and one that cannot be paid for yet rejects nothing: the search
goes on as it would without it, and finds the same unless its limit on nodes ends it
first.

### Forward probes are exact

Let `L_d` be the complete layer of depth `d`: every place that reaches the anchor in
at most `d` traversals. A place lies in `L_{d+g}` if and only if some place reached
from it by at most `g` forward moves lies in `L_d`. If a route of length at most
`d + g` exists, either it has at least `g` moves, and its place after `g` moves has
at most `d` moves left, or it is shorter and ends at the anchor, which every layer
contains, after fewer than `g` moves. Conversely a place in `L_d` reached after
`i <= g` moves gives a route of at most `i + d` moves. The probe therefore goes
forward level by level, over the same moves the layers use, and tests each level
against `L_d`; heights are checked separately against their own exact layer at the
queried depth. Slippage translates the remainder of a route at its forced joints,
never the walk's own first moves, so the same argument holds with the near test at
depth `d`. A probe that would exceed its cap leaves the query undecided, exactly like
a layer that cannot be paid for.

### Longer tails use linear bounds for each heading

Beyond the exact tables, each heading has the least and the largest value of the
place's exact coordinates, its height, and of cardinal and diagonal linear
projections (`Bounds`). At a fixed heading every move adds a fixed vector.
Translating intervals by that vector and taking the bounds of their union therefore
contains every predecessor. Each layer also includes the previous layer, so it bounds
**at most** that many traversals. Independent intervals may describe different walks;
this admits extra possibilities and cannot remove a real one.

The projections use rational weights that resemble physical axes: on the grid, 26/15
stands for √3. These are exact integer linear forms of the coordinates, not rounded
positions. Applying the same form to every displacement and query makes any such
weights sound. Off the grid the forms are rational in the same way, and all four
coefficients of the height have bounds of their own. No floating tolerance enters
these bounds.

A layer that changes nothing any more serves every greater depth, so a box without
moves and a huge one cannot allocate endless identical layers.

### Loop searches share the tables

A fresh loop closes when the walk's end returns to the origin face exactly (or within
the slop budget), which is the same condition a completion imposes on its selected
end: the anchor of the tables is the closing pose, the moves are every traversal of
every piece in the box, and free transits, open stubs and reversing targets are
handled as there. The traversals a loop has left are its remaining placements plus
the transits its stubs and later junctions can lend, exactly as for a completion's
tail, so a place absent from the tables cannot close and what lies behind it contains
no loop. An exhaustive or result-limited search returns what it would without the
tables, in the same order, and a node-limited one can only return more.

### Slippage uses physical distances and one remaining budget

A small physical displacement need not have small exact coefficients: large rational
and radical terms can nearly cancel. Expanding the bounds on coefficients by a number
of millimetres would therefore discard valid forced fits. Slippage instead uses
physical x/y projections, with eight directions bounding longer tails. Each direction
is widened by its Euclidean norm times the remaining slop. Heights and headings
retain their exact constraints. Exactness is decided on exact places: ends apart by
less than float resolution make a forced fit with the smallest positive gap, never an
exact fit and never a missed one.

Physical projections are enclosed by whole numbers of 10⁻⁹ mm. √2, √3 and √6 lie
between two neighbouring multiples of 10⁻⁹, and multiplication by signed
coefficients, outward division and interval addition preserve containment. A further
outward margin, relative to the size of the numbers, covers the floats in which
distances are measured. Rounding can only increase the search space; these intervals
never decide whether a solution is exact. The final joint checks and the overlap
audit remain authoritative.

The layers with exact places keep a physical box of each, grouped by heading and
sorted by its left edge. A binary search restricts which of them are compared, with
the widest box included in its window, so that overlapping or unusually wide ones
cannot be skipped; the least distance between two boxes must fit the remaining
budget. Before that, a query that lies farther than the budget from the box around
the whole group is rejected, which no member of the group could change.

Every forced transit translates the remaining path without changing its heading or
height. By the triangle inequality the accumulated displacement is at most the sum of
those joint gaps. The bound therefore uses the slop less what the walk has used of
it, once for the entire tail, including the final joint. Rigid motions onto the
anchor preserve that budget for existing and later reversing targets.

### Answers do not depend on the state of the search

The tables remember their answers. A question consists of the full exact place,
including height and heading, the number of traversals left, and any remaining slop.
The anchor and the moves are fixed for the tables' lifetime and a finished layer
never changes, so both yes and no can be used again. An answer that needs a layer not
yet built is permissive and is never remembered: the allowance may pay for that layer
later, and the question is asked again. Nothing remembered contains stock, free
ports, collisions or candidate layouts, and it ends with the search.

Each node works out its transit allowances and reversing targets once; the nodes
behind it work out their own after pieces and ports are spent. A node's values remain
valid when the walk comes back to it, since backtracking restores its state.

### Traversal count and turning capacity are separate bounds

The tables pool all available route types. Counting a free crossing transit as
another traversal is necessary for distance, but must not grant it a curve's turning
capacity. Before it asks the tables, a search also bounds the total heading change
available to the tail, in exact 15-degree steps.

For `k` pieces that may still be laid, new pieces contribute at most the smaller of
`k` times the largest turn and the sum of the turns of all that is left in the box.
Existing free transits contribute their own piece's largest route turn times their
transit allowance. Later free transits contribute at most the smaller of the
allowance for `k` junctions and the sum over the remaining box. These bounds may
select incompatible routes or kinds, but only overestimate capacity. The circular
distance between headings cannot exceed the sum of route turns, so a larger required
heading change rules out that target.

The anchor and every existing reversing target are checked separately. For a later
target, the junction that creates it consumes one placement and its own turn before
the tail begins. Ignoring all earlier placements only enlarges the remaining
resources. What is remembered about later targets is kept by this turn budget as well
as by traversals and remaining slop; walks of equal length can have different curves
left. Slippage changes position, never heading, so it cannot enlarge the turn
allowance.

### Stock-aware reach and base routes

For a completion without new junctions in its box, the remaining reach of a tail is
bounded by the longest pieces that are left and still fit this round, with the piece
about to be laid subtracted before what it leads to is checked, so one spent bridge
cannot make every later move look able to span a bridge's length. This early check
applies only without open stubs and reversing loops; a box with junctions keeps the
plain rules, because a junction may later supply free transits. The tables pool every
traversal of the box and only the usable routes of junctions that lie in the base
alone: both route ports must be open on the same piece, and sealed, joined and
selected ports serve no transit. No base piece is ignored as an obstacle, and free
ports of the base only disappear as the walk goes on, so the first set of routes
stays an overapproximation throughout backtracking.

### Free transits need a reachable entry

A free transit passes through a junction without spending a piece, so each possible
transit adds one traversal to what the tables are asked. Two exact conditions gate
that allowance.

A junction still in the box can only be transited by a tail that first places it and
then loops back to one of its spare ports that still has a route partner. For each
kind of junction the search holds the return queries: from the exit of every route,
the reversed pose of every such port, moved onto the anchor exactly like reversing
targets. `Reach.lowest_loop` reports the depth of the largest complete layer in which
no return query appears, so a return loop needs more traversals than that; with
slippage the near test with the whole budget is used, and heights are checked
exactly. The allowance is granted only when the pieces that remain after the junction
itself, plus the free transits already available to shorten the loop, exceed that
depth. A junction about to be laid is placed by its own move, so its loop must fit
the pieces left after it. The depth only grows as layers are built and becomes final
at the first layer that contains a return query, so it can never overstate the loop.

A junction already placed can only be transited after the walk reaches one of its
spare entries. Each node asks the tables, with the loosest traversal count and the
remaining slop, whether any such entry can be reached; a junction whose entries are
all out of reach lends no traversal and no turn. What lies one move on can reach no
more than the node itself, so the answer covers all its moves.

### A completion keeps room for a piece at its target

Every exact completion joins its target, and unless a junction of the base already
meets that end it is a piece of the box that comes to lie there. The search knows
each way to lay one: every piece by every distinct entry whose connector mates, with
the first cloud of its body. A placement that overlaps such a piece rules it out,
since the final audit would refuse the two side by side, unless they would be joined:
the placement has a connector open, the walk's own end or a stub, from which the
piece would be laid. A walk that has ruled out every one cannot close, whatever it
goes on to lay, and is given up there; where nothing fits at the target to begin
with, no step is searched at all. A piece the walk itself lays at the target needs no
other, and the walk may come back to it through a junction. Forced fits, whose last
joint is off the target, and reversing loops, which may leave it open, are searched
without the rule, and a search's first thousand nodes (`ROOM_NODES`) as well: a short
one gains nothing by it.

It removes only walks without closures, so a search that runs to its end lists the
same results. An ordinary gap shows what it is for: beside the closing end of a
circle that lacks one curve there is room for a curve that turns the other way, and
beyond it for thousands of walks that can never come back into the gap.

### A fresh loop must turn a full circle

Exact joints match headings, so a closed loop's centreline, seen from above, is a
closed curve without corners, and such a curve turns through at least a full circle
in all (Fenchel's theorem), figure-eights included. A walk passes a piece at most
once per pair of its connectors, each pass along one route, so a piece contributes at
most its largest route turn (the sum of its arcs' angles) times half its connector
count. When the box's pieces together fall short of 360 degrees, a fresh plain loop
search goes nowhere and reports a complete search that found nothing. Completions are
left alone, since their base may do the turning, and so are searches with slop, whose
forced fit leaves a gap, and teardrops, which close into their switch's other branch
at an angle.

### A search for teardrops alone has no anchor to return to

`duplotrain solve` lists teardrops beside its loops and looks for them in a search
of their own (`Wish` with `reversing` and without `plain`). A teardrop closes into
the open stub of a junction its walk placed, never onto the walk's start, so that
search takes the anchor out of every question of whether a walk can still close: the
distance and the turn left to cover count to the nearest open stub, a walk with no
open stub and no junction left in the box is cut, and the tables are asked for the
stubs there are and for those a junction still in the box would bring, not for the
anchor. A walk that comes back to its start gives nothing and ends there, as it ends
in any search. What is cut could only have closed a plain loop, which the search for
both kinds finds and this one has no use for: the teardrops, their order and the
round each is found in are the same.

### Loop mode explores one handedness

A loop built from moves `m1 ... mn` has a mirror image built from their mirror
twins, which has the same description
([below](#one-description-stands-for-a-layout)). While a loop search has not yet
placed a turning move (a move whose heading change or lateral offset is nonzero),
right-handed moves are skipped; every loop they would lead to is the mirror of a loop
the left-handed walk finds, with the same straight beginning. The rule is applied
only when every traversal of the box has a mirror twin, because a single-handed piece
would make the twin loop unbuildable and its description distinct, and never in a
completion, where the base fixes the handedness. Reversing closures and transits are
unaffected: both are mirror-symmetric. A result-limited search may therefore return
the left-handed loop of a pair where one that walks both ways would return the
right-handed one.

## When two layouts are the same

### One description stands for a layout

A loop is described by its pieces in the order of the walk, each with the ports the
walk came in and went out by (`signature`). It can be driven from any piece on, both
ways round, and laid as its mirror image: the smallest of all these descriptions,
compared element by element, stands for it, and two loops with the same one are the
same layout. After k elements only the walks whose first k elements equal the
smallest beginning can still win; the search for the smallest keeps exactly those and
extends them by one element, each with its own numbering of the pieces by first
appearance, and those left after the last element all have the smallest description.
A completion's walk is described as it is, from its base's numbered pieces: neither
the start nor the hand is free there.

The mirror image is laid piece by piece from the pieces' geometry, since a chiral
loop walked backwards is not its mirror image. Which ways to lay a piece put the same
track in the same place, and which lay its mirror image, is found by comparing where
the track lies (`Piece.ways`), never by the piece's name.

### A reversing lobe driven either way round

A reversing closure ends at a junction the walk placed or passed: the walk enters it,
leaves by one branch, goes round the lobe and closes into the other branch, the stub.
Entering the same way, the walk can leave by the stub instead and drive the lobe
backwards to close into the first branch. When the closure is exact both walks build
the same layout, so its description is the smaller of both walks' (and of their
mirror images' in a fresh search); a forced fit keeps its misfit at the closing
joint, so its two walks are different layouts with descriptions of their own. In a
fresh search a walk that starts at a junction may as well start by another of its
open ports routed to the same exit, so those starts are compared too; and a walk that
closes into its own first piece by a port routed to the one it left by builds a plain
loop with a stub where it started, which the search finds as a loop, so it is no
reversing result.

The closing joint names a port of the junction closed into, and each walk names it as
it numbers that junction: a symmetric piece described by the first of its equal ways
has its ports in another order, and the mirror image lays the junction by its mirror
way, which for the crossing is the other route, so a diagonal port lands on a
straight one. Both orders come from the placed geometry.

### Centreline identity is independent of piece boundaries

For networks and perfect loops two layouts are the same when their centrelines are
the same curve in space, moved, turned, or turned over. `Curve` takes a layout's
track apart into runs and bends. Touching and overlapping collinear 3D segments
become one run, while arcs use the union of fixed 15-degree sectors on each circle. A
single 256 mm straight and two 128 mm straights therefore make the same curve. The
same holds for uneven splits, ramps of equal grade, split arcs and routes that lie on
each other.

`Curve.form` lays that curve down in all 48 ways, 24 headings and both hands, and
takes the one that comes first: by how many runs and bends have which heading, and
then by the numbers of its parts as seen from the first of its points. Curves that
can be laid onto each other have the same 48 pictures and so the same first one, and
curves with equal forms are the same. All of it is exact, without samples or
rounding. No other turns than those by 15 degrees need a look, since every heading of
track is a multiple of that. Heights count: a bridge and the same plan on the floor
are different curves.

### Length includes the entire centreline union

A layout's length (`Curve.length`), in `duplotrain check` and in the score's
compactness, is that of the same union, not just of the first path of each piece. A
crossing contributes 256 mm, and a switch both curved branches. Shared collinear
sections and circular sectors are counted only once, including partially overlapping
or differently divided routes. Intersections at isolated points remove no length;
parallel tracks at different heights remain distinct. It is a length of track, not of
a particular train's way.

## Networks

### Open ends must stay mutually reachable

Let the current partial network have open ends `O`, and let a closed network extend
it by new pieces `N`, none of which has a sealed port or a connectable port that no
route serves. Start a walk at any `e` in `O`: `e` is mated to a port of some piece in
`N` (or directly to another end of `O`, a walk of length zero). Traverse a route of
that piece and continue through whatever the exit port is mated to. Stop when the
walk arrives at an end of `O`, or when it enters a piece it has traversed before
through a port its earlier traversals did not use (a spare port of a junction). No
walk can pass the same joint twice before one of these happens: passing a joint twice
in the same direction means a piece was left twice through one port, so it was
entered through two different ports, and the second entry was through a port unused
before; passing it twice in opposite directions means an earlier joint repeated
first. So the walk ends after at most `|N|` traversals, each piece traversed once, at
the reversed pose of another end of `O` or at a spare port of a junction it placed.
The first case is a question for the loop search's tables after the rigid motion that
moves the target onto the anchor, over at most the remaining pieces; the second is
the query for a later junction, which depends only on its kind and the remaining
pieces less one. A piece with a sealed or route-less port can end a walk without
mating anything, and two walks can trail into one new junction whose third port a
single such cap then closes, so while any cap remains in the box no end is provably
stranded; with none left, a node is rejected when some end has no reachable target.
Collisions and stock counts are ignored, which only enlarges the allowed set; direct
joins are the case of no traversal.

### A turn may withdraw the kinds that went first before it

Every kind of piece has one turn to be a network's first piece. The turn of kind `t`
enumerates, exhaustively within the piece bound, every closed network that contains a
piece of kind `t`: any such network can be assembled from any of its pieces by going
on, each time, at the first open end. The search only reaches a later turn when every
earlier one ran to its end, because a result or node limit stops the whole
enumeration. So when the turn of `u` starts, every network containing an earlier kind
is already recorded or was rejected, and a network's acceptance does not depend on
its first piece: laid from another one it is the same track, with the same places for
stones, and trains do the same on it. Withdrawing the earlier kinds therefore removes
only walks whose closed networks were all duplicates, and the rest are visited in the
same order. One theoretical difference remains: the sampled overlap audit works in
floating point, so a network exactly on its threshold could in principle be rejected
in one position and pass in another. Where every piece must be used, no later turn
can use the whole box, so the first is the only one.

## The editor's completions

### Joint audits of an extension

A candidate keeps every piece of its base at its number and every joint, so every
joint not among the base's is new. Acceptance audits only those new joints and holds
them to the candidate's claim: an exact candidate may have no fault, and a forced fit
only planar gaps totalling at most its reported gap, so a base's own forced fits
never block a candidate.

### Failed searches leave the editor unchanged

A search or train analysis that is refused at its start changes nothing: the active
job, the published suggestions and the revision stay as they were. An already-mating
pair is offered as a joint without pieces. Publishing a job's suggestions, including
none, is one new revision, so old candidate numbers cannot be used again.

### Remove the selected stone, not the last stone of that colour

The page carries `at_port` from each drawn marker through `/api/stone`: `null`
selects the midpoint and an integer selects that connector face. Toggling matches
type and position together. The Remove tool also sends `remove: true`, so a missing
marker is an error rather than a request to add a new stone. Invalid positions or
modes leave the session and revision untouched.

## Trains

### Reversals start another ordered pass

A face stone is silent only when departing from that face. Returning toward it after
a mid-piece reversal encounters it normally. A face direction stone starts a fresh
inward pass on the same piece, without following its external joint; the midpoint and
next connector are then encountered in order. Stop stones take precedence over
direction stones at the same position. The ordinary check for repeated states also
detects oscillations entirely inside one piece, including two guarded faces, without
falsely claiming coverage of other track.

A run (`Drive.run`) records each pass as the piece, the port it departs from and the
port it reaches: a face turnaround and its return are separate passes, and a
mid-piece bounce reaches its own departure port. Steps and periods count passes, not
travel time. What stopped a run (stop stone, buffer, open end or dead route) is told
beside the passes and adds none; endless runs have no such ending.

### Classification never reports a budget-limited verdict

Before any simulation, `duplotrain classify` compares the number of starts times the
product of switch choices with its run budget (see the
[README](../README.md#driving-and-the-looping-ladder)), and it goes from one switch
setting to the next without listing them, so it neither holds an exponential list nor
treats an unfinished check as a proof. A run that is not decided after 100,000 passes
ends it without a verdict as well.

## What comes from outside

### Validate counts before adding them

Piece counts are whole numbers from 0 to 10,000 wherever they are given: command-line
flags, inventory files and the editor. Those of a file are checked before they are
added to flags and boxed sets, and the sums before any search. Fractions, floats
(including `12.0`), booleans, negatives, unknown pieces and files that hold no object
are refused rather than truncated or silently left out. Only the editor also takes a
count as the digits that were typed.

### Catalogue files have limits

The fields of a [catalogue file](../README.md#the-pieces) are checked rather than
coerced, and a file that breaks a rule is refused as a whole. Every file that a
command reads takes at most 2 MB and 64 levels of nesting. In a catalogue a number
written as text takes at most 64 characters, any decimal exponent is at most 64 in
size, every numerator and denominator at most 512 bits, and the coefficients of an
`alg` or chord length are at most 1,000,000 in size. A piece has at most 16 paths of
at most 64 segments each and 128 segments in all. A path is at most 10,000 mm long
and starts within 10,000 mm of the piece's origin along each axis, and the places
along it keep to 512 bits too: fractions without a common denominator grow with every
sum. Every segment has a positive run or radius, an arc turns less than a full
circle, and no two connectors of a piece share a point. A piece is 8 to 1,000 mm
wide, with an end overhang of at most 1,000 mm. Its id is one line of 1 to 40
characters, not blank, and its texts hold no control characters but tabs and
newlines, and no unpaired surrogates.

### Angles and numbers are read exactly

Arc angles and start headings must be exact multiples of 15, and chord angles of 30,
before anything is made a whole number: 30.9 degrees is refused rather than changed
into a 30-degree curve, and 30.0000000001 rather than snapped to 30. An angle written
as `30.0` or `"30"` is a whole number like any other. A saved layout holds fractions,
never floats, so what is loaded is the very same place, and still passes the exact
closure test.

### The grid and exact places

A piece whose turns are multiples of 30 degrees and whose lengths are whole
twentieths of a millimetre, as all built-in pieces are, stays on a grid when it is
laid from a place on it (`Spot`): four whole numbers for the plan, one for the height
and one for the heading. Equal places have equal numbers, so the grid loses nothing.
A search runs there when its ends, the ports of the base's junctions and every piece
lie on the grid, within some 53 km of the origin, so that no sum leaves its 64 bits.
Any other, with a piece that turns by 45 degrees, say, or from a base imported at an
odd angle, runs with exact places (`Place`: four fractions for each coordinate). It
is the same search with other arithmetic, and several times slower.
