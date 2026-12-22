"""Completions must respect the base layout: no candidate may overlap existing
tiles, and a gap whose only closure is physically blocked must report NO way."""

import math
from dataclasses import replace
from fractions import Fraction

import pytest

from duplotrain.catalog import default_catalog
from duplotrain.collision import UNDERPASS_MIN
from duplotrain.geometry import ORIGIN, Pose
from duplotrain.gui import Session
from duplotrain.layout import Layout, build_chain
from duplotrain.pieces import parse_piece
from duplotrain.solver import SolverConfig, _solution_overlaps, solve
from tests.editor_support import complete, layout_key
from tests.test_completion import crossing_completion


def strict_overlap_pairs(layout):
    """Independent all-pairs audit: linked neighbours exempt, everything else must
    keep centreline clearance (same rules the engine's CollisionField enforces,
    including the arch-underpass exemption)."""
    clouds = []
    for placement in layout:
        pts = [p for line in placement.centrelines(8.0) for p in line]
        clouds.append((pts, placement.piece.width / 2.0, placement.piece.underpass))
    linked = {tuple(sorted((a[0], b[0]))) for a, b in layout.links.items()}
    bad = []
    for i in range(len(clouds)):
        pa, ha, ua = clouds[i]
        for j in range(i + 1, len(clouds)):
            if (i, j) in linked:
                continue
            pb, hb, ub = clouds[j]
            limit = ha + hb - 2.0
            for x, y, z in pa:
                hit = False
                for px, py, pz in pb:
                    if abs(z - pz) >= 120.0:
                        continue
                    if ua and z - pz >= UNDERPASS_MIN:
                        continue
                    if ub and pz - z >= UNDERPASS_MIN:
                        continue
                    if (x - px) ** 2 + (y - py) ** 2 < limit * limit:
                        bad.append((i, j, math.hypot(x - px, y - py)))
                        hit = True
                        break
                if hit:
                    break
    return bad


def blocked_circle(catalog):
    """11 curves of a circle, with a floating straight laid across the corridor
    where the 12th curve would go."""
    curve, straight = catalog["curve"], catalog["straight"]
    layout = Layout()
    layout, first = layout.with_piece(curve, curve.frame_for(0, ORIGIN))
    cursor = (first, 1)
    for _ in range(10):
        layout, idx = layout.attach(curve, 0, cursor)
        cursor = (idx, 1)
    blocker = Pose.make(-64, -64, 0, 6)  # heading 90 deg, crossing the gap arc
    layout, b = layout.with_piece(straight, straight.frame_for(0, blocker))
    assert strict_overlap_pairs(layout) == []  # the base itself is clean
    opens = [end for end in layout.connectable_ends() if end[0] != b]
    return layout, opens


@pytest.mark.parametrize("engine", ["lattice", "field"])
def test_blocked_gap_is_not_closed_through_existing_track(catalog, engine):
    layout, opens = blocked_circle(catalog)
    result = solve(
        {"curve": 12, "straight": 8},
        catalog,
        SolverConfig(min_pieces=1, max_pieces=26, max_nodes=30_000, engine=engine),
        base=layout,
        grow_from=opens[1],
        close_onto=opens[0],
    )
    assert result.solutions == [] and result.stats.complete
    # No piece fits at the closing end but through the blocker: that takes no search.
    assert result.stats.nodes == result.stats.dropped_overlap == 0


@pytest.mark.parametrize("engine", ["lattice", "field"])
@pytest.mark.parametrize("turned", [False, True])
def test_a_walk_that_leaves_no_room_at_its_target_is_given_up(catalog, engine, turned):
    # A circle that lacks one curve. A curve that turns out of the gap instead fits beside
    # the closing end, but then nothing fits at that end any more: such a walk ends there,
    # and the search is soon over however many pieces it may lay.
    curve = catalog["curve"]
    base = build_chain([(curve, 0, 1)] * 11)
    grow, close = ((0, 0), (10, 1)) if turned else ((10, 1), (0, 0))
    out, _ = base.attach(curve, 0 if turned else 1, grow)
    assert not _solution_overlaps(out, len(base), 120.0, 8.0)
    result = solve({"curve": 20, "straight": 20}, catalog,
                   SolverConfig(min_pieces=0, max_pieces=26, max_nodes=10_000, engine=engine),
                   base=base, grow_from=grow, close_onto=close)
    assert [s.layout.piece_counts for s in result.solutions] == [{"curve": 12}]
    assert result.stats.stop_reason == "piece_limit" and result.stats.nodes < 2_000


def test_the_room_at_a_target_is_kept_for_whatever_may_join_it(catalog, monkeypatch):
    # Every way to fill 256 mm between two straights: the last piece touches the one before
    # it, a road plate even past their joint, which blocks nothing. (Short searches do not
    # watch that room of themselves.)
    monkeypatch.setattr("duplotrain.solver._ROOM_NODES", -1)
    straight, plate = catalog["straight"], catalog["level_crossing"]
    base, _ = Layout().with_piece(straight, ORIGIN)
    base, far = base.with_piece(straight, Pose.make(x=128 + 256))
    found = solve({"straight": 2, "level_crossing": 1}, catalog, SolverConfig(min_pieces=1),
                  base=base, grow_from=(0, 1), close_onto=(far, 0))
    assert found.stats.complete and sorted(
        tuple(p.piece.id for p in s.layout.placements[2:]) for s in found.solutions) == [
        ("level_crossing", "straight"), ("straight", "level_crossing"), ("straight", "straight")]
    # Two plates cannot meet: onto one of the base's only the other order is left.
    base, _ = Layout().with_piece(straight, ORIGIN)
    base, far = base.with_piece(plate, Pose.make(x=128 + 256))
    found = solve({"straight": 1, "level_crossing": 1}, catalog, SolverConfig(min_pieces=1),
                  base=base, grow_from=(0, 1), close_onto=(far, 0))
    assert found.stats.complete and [
        tuple(p.piece.id for p in s.layout.placements[2:]) for s in found.solutions] == [
        ("level_crossing", "straight")]
    alone = solve({"level_crossing": 1}, catalog, SolverConfig(min_pieces=1), base=base,
                  grow_from=(0, 1), close_onto=(far, 0))
    assert alone.stats.complete and alone.stats.nodes == len(alone.solutions) == 0
    # An arch's foot takes a ramp alone: without one in stock nothing can close, and with
    # one the search starts.
    arch = catalog["span"]
    base, _ = Layout().with_piece(straight, ORIGIN)
    base, up = base.with_piece(arch, Pose.make(x=128 + 320, z=Fraction(288, 5)))
    for stock, closes in (({"straight": 9}, False), ({"straight": 9, "ramp": 1}, True)):
        found = solve(stock, catalog, SolverConfig(min_pieces=1), base=base,
                      grow_from=(0, 1), close_onto=(up, 0))
        assert found.stats.complete and len(found.solutions) == closes
        assert bool(found.stats.nodes) is closes


def figure_eight(near, far):
    """A closed eight on a crossing, *near* and *far* straights along the arms to its lobes.

    Arms of 64 mm and those straights take custom lobes of that length times sqrt(3).
    """
    catalog = dict(default_catalog())
    for pid, straights, degrees in (("near", near, 150), ("far", far, -150)):
        catalog[pid] = parse_piece({"id": pid, "width": 64, "paths": [{"segments": [{
            "type": "arc", "radius": {"alg": [0, 0, 64 + 128 * straights, 0]},
            "degrees": degrees}]}]})
    eight, crossing = Layout().with_piece(catalog["crossing"], ORIGIN)
    for pid, straights, leave, enter in (("far", far, 1, 2), ("near", near, 3, 0)):
        end = (crossing, leave)
        for piece in ["straight"] * straights + [pid] * 2 + ["straight"] * straights:
            eight, index = eight.attach(catalog[piece], 0, end)
            end = (index, 1)
        eight = eight.join(end, (crossing, enter))
    assert eight.is_closed and not _solution_overlaps(eight, 0, 120.0, 8.0)
    return catalog, eight


@pytest.mark.parametrize("engine", ["field", "lattice"])
@pytest.mark.parametrize("arms, taken, beside, grow, close", [
    # The near lobe alone lies on the floor. The walk lays the crossing, goes round the far
    # lobe and leaves the crossing by the arm it had left open, with a straight to the target.
    ((1, 1), (0, 1, 2, 3, 4, 5, 8), None, (0, 0), (1, 1)),
    # The same with track along the target: only later does a lobe touch the piece the
    # search had in mind there, and the crossing is no longer the walk's end.
    ((1, 0), (0, 1, 2, 3, 6), Pose.make(x=-128, y=66), (0, 0), (1, 1)),
    # The crossing lies on the floor, and the last straight starts from its open arm.
    ((2, 1), (2, 4, 5), None, (3, 0), (2, 1)),
])
def test_the_last_piece_may_touch_the_junction_it_is_laid_from(
        engine, arms, taken, beside, grow, close, monkeypatch):
    monkeypatch.setattr("duplotrain.solver._ROOM_NODES", -1)  # in a short search too
    catalog, eight = figure_eight(*arms)
    base, stock = eight, {}
    for index in sorted(taken, reverse=True):
        pid = base.placements[index].piece.id
        stock[pid] = stock.get(pid, 0) + 1
        base = base.remove(index)
    if beside is not None:
        base, _ = base.with_piece(catalog["straight"], beside)
    result = solve(stock, catalog, SolverConfig(min_pieces=0, max_nodes=5_000, engine=engine),
                   base=base, grow_from=grow, close_onto=close)
    assert result.stats.complete and len(result.solutions) == 1
    (closed,) = (solution.layout for solution in result.solutions)
    last, _port = closed.links[close]
    before = {other for (piece, _), (other, _) in closed.links.items() if piece == last}
    assert closed.placements[last].piece.id == "straight"
    assert "crossing" in {closed.placements[index].piece.id for index in before}
    assert not closed.joint_issues() and not _solution_overlaps(closed, 0, 120.0, 8.0)


@pytest.mark.parametrize("engine", ["field", "lattice"])
@pytest.mark.parametrize("first, beside, closures", [
    # A piece refused because it leaves no room leaves nothing behind for the next walks.
    ("crossing", False, 4),
    # With track along the target a single way is left to join it, a switch by its stem,
    # and the plate before it comes to the second of its branches.
    ("level_crossing", True, 1),
])
def test_keeping_room_at_the_target_loses_no_closure(
        catalog, monkeypatch, engine, first, beside, closures):
    monkeypatch.setattr("duplotrain.solver._ROOM_NODES", -1)  # in a short search too
    straight = catalog["straight"]
    base, _ = Layout().with_piece(straight, ORIGIN)
    end = Pose.make(x=256).then(*catalog["switch"].exit_delta(2, 0))
    base, far = base.with_piece(straight, straight.frame_for(0, end))
    if beside:
        base, _ = base.with_piece(straight, end.then(-32, -96, 0, 0))
    found = solve({first: 1, "switch": 1}, catalog,
                  SolverConfig(min_pieces=1, engine=engine, completion_lookahead=0),
                  base=base, grow_from=(0, 1), close_onto=(far, 0))
    assert found.stats.complete and len(found.solutions) == closures
    assert all(s.layout.piece_counts["switch"] == 1 for s in found.solutions)


@pytest.mark.parametrize("engine", ["field", "lattice"])
def test_future_joint_exemption_does_not_ignore_unrelated_obstacle(engine):
    # The obstacle lies across the crossing's far arm; a straight in stock would fit at
    # the closing end, so the search does not know beforehand that nothing closes.
    catalog, base, grow, close, witness = crossing_completion()
    beside = Pose.make(x=140, y=-160, heading=6)
    base, _ = base.with_piece(catalog["straight"], beside)
    blocked, _ = witness.with_piece(catalog["straight"], beside)
    assert _solution_overlaps(blocked, 0, 120, 8) and not _solution_overlaps(base, 0, 120, 8)
    result = solve(
        {"crossing": 1, "lower": 1, "straight": 1}, catalog,
        SolverConfig(min_pieces=1, engine=engine, max_nodes=100_000),
        base=base, grow_from=grow, close_onto=close,
    )
    assert not result.solutions
    assert result.stats.complete and result.stats.pruned_collision


@pytest.mark.parametrize("engine", ["field", "lattice"])
def test_sealed_crossing_branch_is_not_a_future_joint(engine, monkeypatch):
    # Placed at the gap, the crossing touches the closing end's piece where one
    # of its second route's ports would mate it. Open, that port is a future
    # joint and the search exempts the closing piece from collision with the
    # crossing; with both of those ports sealed nothing can ever mate there, so
    # nothing is exempt and the touching crossing is refused.
    from duplotrain.collision import CollisionField

    exempted = []
    place = CollisionField.place

    def recorded(field, placement, points, offset, half_width, bounds, ignore, underpass=False):
        exempted.append(set(ignore))
        return place(field, placement, points, offset, half_width, bounds, ignore, underpass)

    monkeypatch.setattr(CollisionField, "place", recorded)
    results = {}
    for sealed in (False, True):
        catalog, base, grow, close, _ = crossing_completion()
        if sealed:
            catalog["crossing"] = replace(catalog["crossing"], sealed=frozenset({2, 3}))
        exempted.clear()
        # Without the reachability lookahead the search reaches the crossing:
        # with it, a sealed crossing is pruned before any collision rule applies.
        result = solve(
            {"crossing": 1, "lower": 1}, catalog,
            SolverConfig(min_pieces=1, engine=engine, max_nodes=100_000,
                         completion_lookahead=0),
            base=base, grow_from=grow, close_onto=close,
        )
        results[sealed] = result, any(close[0] in ignore for ignore in exempted)
    (open_result, open_exempt), (sealed_result, sealed_exempt) = results[False], results[True]
    assert open_result.solutions and open_exempt
    assert not sealed_result.solutions and sealed_result.stats.complete
    assert not sealed_exempt and sealed_result.stats.pruned_collision


def test_gui_completions_never_overlap_the_base():
    """A ring containing a switch with a dangling spur, closed by the editor's
    search: every candidate must pass an independent overlap audit against the base."""
    session = Session()
    session.attach("switch", 1, None)
    session.attach("straight", 0, (0, 2))  # spur on the spare branch
    cursor = (0, 0)
    for _ in range(8):
        session.attach("curve", 0, cursor)
        cursor = (len(session.layout) - 1, 1)
    base = session.layout
    pre = {(i, j) for i, j, _d in strict_overlap_pairs(base)}
    opens = base.connectable_ends()
    grow = next(end for end in opens if end[0] == len(base) - 1)
    close = next(end for end in opens if end[0] == 0)

    job = complete(session, grow, close, max_results=6)
    assert job.solutions
    for solution in session.candidates:
        fresh = [
            hit
            for hit in strict_overlap_pairs(solution.layout)
            if (hit[0], hit[1]) not in pre
        ]
        assert fresh == [], f"candidate overlaps the base: {fresh}"
    # The plain-track stage found them; the same search refuses overlapping
    # pieces as it places them, so its final audit has nothing left to drop.
    assert job.stage == "plain track"
    stock = {pid: n for pid, n in session.remaining().items()
             if pid in ("curve", "straight") and n}
    result = solve(stock, session.catalog, SolverConfig(min_pieces=0, max_results=6),
                   base=base, grow_from=grow, close_onto=close)
    assert {layout_key(s.layout) for s in result.solutions} == {
        layout_key(s.layout) for s in job.solutions}
    assert result.stats.pruned_collision and not result.stats.dropped_overlap


def bridge_with_ground_track(catalog, cross_x):
    """The 4-piece bridge along +x from the origin, plus a floating ground-level
    straight crossing beneath it at ``cross_x``, heading 90 degrees."""
    layout = Layout()
    ramp, span, straight = catalog["ramp"], catalog["span"], catalog["straight"]
    layout, idx = layout.with_piece(ramp, ramp.frame_for(0, ORIGIN))
    cursor = (idx, 1)
    for piece, entry in ((span, 0), (span, 1), (ramp, 1)):
        layout, idx = layout.attach(piece, entry, cursor)
        cursor = (idx, 1 - entry)
    under = Pose.make(cross_x, -64, 0, 6)
    layout, _b = layout.with_piece(straight, straight.frame_for(0, under))
    return layout


def test_ground_track_passes_under_the_high_bridge(catalog):
    """The user's observations: a train fits beneath the mid-arch, beneath the
    spans generally, and grazing under the ramp's highest portion is fine."""

    for cross_x in (512.0, 384.0, 304.0):  # crest, span low half, ramp top
        layout = bridge_with_ground_track(catalog, cross_x=cross_x)
        assert strict_overlap_pairs(layout) == [], cross_x
        assert not _solution_overlaps(layout, 0, 120.0, 8.0), cross_x


def test_ground_track_never_passes_under_the_lower_ramp(catalog):
    for cross_x in (60.0, 160.0):  # ramp foot and mid-ramp stay solid
        layout = bridge_with_ground_track(catalog, cross_x=cross_x)
        assert strict_overlap_pairs(layout) != [], cross_x
        assert _solution_overlaps(layout, 0, 120.0, 8.0), cross_x


def clouds_beyond_the_base(audit):
    return sum(len(placement.swept_clouds(8.0)) for placement, _links in audit.pushed)


def test_shared_overlap_audit_matches_the_standalone_audit_and_restores_its_field():
    from duplotrain import build_chain
    from duplotrain.solver import _OverlapAudit

    catalog = default_catalog()
    base = build_chain([(catalog["curve"], 0, 1)] * 6 + [(catalog["ramp"], 0, 1)])
    audit = _OverlapAudit(base, 120.0, 8.0)
    assert len(audit.field._clouds) == len(base)  # one cloud of discs for each placement
    result = solve({"curve": 6, "straight": 4, "ramp": 1, "span": 2}, catalog,
                   SolverConfig(min_pieces=0, max_results=8), base=base)
    candidates = [s.layout for s in result.solutions]
    # Layouts that overlap: fold the closing track back through the base and
    # through a fresh piece laid on top of an earlier one.
    clash = build_chain([(catalog["curve"], 0, 1)] * 6)
    clash, index = clash.attach(catalog["straight"], 0, (5, 1))
    clash, _ = clash.attach(catalog["straight"], 1, (index, 1))
    onto_base = Layout(base.placements + (base.placements[2],), dict(base.links))
    candidates += [clash, onto_base, base, Layout()]
    verdicts = set()
    for layout in candidates:
        n_base = len(base) if layout.placements[:len(base)] == base.placements else 0
        expected = _solution_overlaps(layout, n_base, 120.0, 8.0)
        assert audit.overlaps(layout) is expected
        # The field is the base and the kept prefix.
        assert len(audit.field._clouds) == len(base) + clouds_beyond_the_base(audit)
        verdicts.add(expected)
    assert verdicts == {True, False}
    # A layout over another base is audited standalone, and the loop-mode
    # auditor without a base behaves like the plain function.
    empty = _OverlapAudit(None, 120.0, 8.0)
    for layout in candidates:
        assert empty.overlaps(layout) is _solution_overlaps(layout, 0, 120.0, 8.0)
        assert len(empty.field._clouds) == clouds_beyond_the_base(empty)


def test_shared_overlap_audit_asks_for_the_bodies_only_where_the_larger_ones_meet(monkeypatch):
    # Discs of half the width reach 32 mm past an end, the body 16: track across a base's
    # open end, 20 mm in front of it, meets the first and not the second.
    from duplotrain import solver
    from duplotrain.layout import Placement

    straight = default_catalog()["straight"]
    base = Layout((Placement(straight, Pose.make()),))
    asked = []
    monkeypatch.setattr(solver, "_solution_overlaps", lambda layout, *rest: asked.append(
        layout) or _solution_overlaps(layout, *rest))
    audit = solver._OverlapAudit(base, 120.0, 8.0)
    for past, overlap, settled in ((31, False, 0), (29, False, 1), (20, False, 1), (13, True, 1)):
        across = Placement(straight, Pose.make(x=128 + 32 + past, y=-64, heading=6))
        layout = Layout((*base.placements, across))
        for _ in range(2):
            asked.clear()
            assert audit.overlaps(layout) is overlap
            assert len(asked) == settled, past


def test_shared_overlap_audit_accepts_equal_copies_of_the_base_and_shorter_layouts():
    from duplotrain import build_chain
    from duplotrain.layout import Placement
    from duplotrain.solver import _OverlapAudit

    catalog = default_catalog()
    base = build_chain([(catalog["curve"], 0, 1)] * 6 + [(catalog["ramp"], 0, 1)])
    audit = _OverlapAudit(base, 120.0, 8.0)
    # Equal frames in fresh objects: not the base's placements, but the same base.
    copies = tuple(Placement(p.piece, Pose.make(p.frame.x, p.frame.y, p.frame.z, p.frame.heading))
                   for p in base.placements)
    assert all(c is not p and c == p for c, p in zip(copies, base.placements, strict=True))
    extra = Placement(catalog["straight"], base.pose_of(base.connectable_ends()[-1]))
    onto_base = Layout(base.placements + (base.placements[2],), dict(base.links))
    # Whatever the prefix, the verdict is the standalone audit's over this base:
    # equal copies take the shared path, anything else falls back to it.
    for layout in (Layout(copies + (extra,), dict(base.links)), onto_base,
                   Layout(copies[:3], {}), Layout(), base):
        assert audit.overlaps(layout) is _solution_overlaps(layout, len(base), 120.0, 8.0)
        assert len(audit.field._clouds) == len(base) + clouds_beyond_the_base(audit)


def test_shared_overlap_audit_keeps_a_prefix_only_with_the_same_links():
    """Consecutive loop solutions share placements; transits and closings change
    which earlier placements a kept piece is linked to, so a kept prefix must carry
    the same link sets, and every verdict must equal the standalone audit's."""
    import random

    from duplotrain.layout import Placement
    from duplotrain.solver import _OverlapAudit

    catalog = default_catalog()
    result = solve({"curve": 12, "straight": 4, "switch": 2}, catalog,
                   SolverConfig(max_results=60, reversing_loops=True, max_nodes=60_000))
    layouts = [s.layout for s in result.solutions]
    assert len(layouts) == 60
    # Overlapping variants: a piece laid twice, and the same track without its
    # links, whose neighbours then count as overlaps.
    for layout in layouts[:20]:
        doubled = layout.placements + (Placement(layout.placements[3].piece,
                                                 layout.placements[3].frame),)
        layouts.append(Layout(doubled, dict(layout.links), layout.accessories))
        layouts.append(Layout(layout.placements, {}, layout.accessories))
    rng = random.Random(11)
    orders = [layouts, layouts[::-1], rng.sample(layouts, len(layouts))]
    for order in orders:
        audit = _OverlapAudit(None, 120.0, 8.0)
        kept = 0
        for layout in order:
            before = list(audit.pushed)
            expected = _solution_overlaps(layout, 0, 120.0, 8.0)
            assert audit.overlaps(layout) is expected
            assert len(audit.field._clouds) == clouds_beyond_the_base(audit)
            # Every kept entry is the same object, checked under the same links.
            shared = sum(1 for a, b in zip(before, audit.pushed, strict=False) if a is b)
            kept += shared
            for index, (placement, links) in enumerate(audit.pushed):
                current = layout.placements[index]  # a kept entry is an earlier object
                assert placement is current or (placement.piece is current.piece
                                                and placement.frame is current.frame)
                assert links == {b[0] for a, b in layout.links.items() if a[0] == index}
        assert kept > 0


def test_shared_overlap_audit_checks_a_piece_anew_under_other_links():
    # A kept placement has been checked against those before it, but for the ones it is
    # linked to. Links name any two ends here: an audit takes a layout's links as they are.
    from duplotrain.layout import Placement
    from duplotrain.solver import _OverlapAudit

    straight = default_catalog()["straight"]
    first = Placement(straight, Pose.make())
    second = Placement(straight, Pose.make(x=128))
    upon = Placement(straight, Pose.make(x=-64, y=10))  # lies on the first, clear of the second
    away = Placement(straight, Pose.make(y=1000))

    def layout(*pairs):
        return Layout((first, second, upon, away),
                      {end: other for a, b in pairs for end, other in ((a, b), (b, a))})

    # The same four placements, the third linked to the first or to the second: next to
    # the second it overlaps the first.
    to_first = layout(((0, 1), (1, 0)), ((2, 0), (0, 0)), ((3, 0), (1, 1)))
    to_second = layout(((0, 1), (1, 0)), ((2, 0), (1, 1)), ((3, 0), (0, 0)))
    audit = _OverlapAudit(None, 120.0, 8.0)
    for candidate, verdict in ((to_first, False), (to_second, True), (to_first, False),
                               (to_second, True), (to_second, True), (to_first, False)):
        assert _solution_overlaps(candidate, 0, 120.0, 8.0) is verdict
        assert audit.overlaps(candidate) is verdict


@pytest.mark.parametrize("past, clear", [
    (46, True), (50, True), (61, True), (62, True), (45, False),
])
def test_a_bridge_goes_on_from_a_raised_end_over_track_on_the_floor(past, clear):
    # A straight at a bridge's crest, raised on bricks, its far end open, and track on the
    # floor across it, 14 mm or more in front of that end: clear of it. An arch and a ramp
    # from there pass over the floor track, which an arch allows, and joining them claims no
    # more floor for the raised straight than it had: the closure is offered, and Check
    # layout finds nothing in it.
    from duplotrain import build_chain
    from duplotrain.editor_tools import check_session

    catalog = default_catalog()
    ramp, span, straight = catalog["ramp"], catalog["span"], catalog["straight"]
    base = build_chain([(ramp, 0, 1), (span, 0, 1), (straight, 0, 1)])
    assert (float(base.pose_of((2, 1)).x), float(base.pose_of((2, 1)).z)) == (640.0, 76.8)
    base, across = base.with_piece(straight, Pose.make(x=640 + past, y=-64, heading=6))
    base, landing = base.with_piece(straight, Pose.make(x=640 + 192 + 320))
    pairs = [] if clear else [[2, across]]
    assert check_session(Session(history=[base]))["overlaps"] == pairs
    found = solve({"span": 1, "ramp": 1}, catalog, SolverConfig(min_pieces=1),
                  base=base, grow_from=(2, 1), close_onto=(landing, 0))
    (closed,) = (solution.layout for solution in found.solutions)
    assert closed.piece_counts == {"ramp": 2, "span": 2, "straight": 3}
    # An overlap in the base is the caller's business, before the closure and after it.
    assert _solution_overlaps(closed, 0, 120.0, 8.0) is not clear
    assert check_session(Session(history=[closed]))["overlaps"] == pairs


def test_an_audit_takes_a_link_that_names_no_placement_for_joining_nothing():
    # A layout built by hand may hold links to placements it has not.
    from duplotrain.layout import Placement
    from duplotrain.solver import _OverlapAudit

    straight = default_catalog()["straight"]
    first = Placement(straight, Pose.make())
    odd = {(5, 0): (0, 1), (-1, 1): (0, 0), (0, -1): (1, 0), (1, 0): (7, 0)}
    for past, overlap in ((20, False), (10, True)):
        across = Placement(straight, Pose.make(x=128 + 32 + past, y=-64, heading=6))
        layout = Layout((first, across), odd)
        assert _solution_overlaps(layout, 1, 120.0, 8.0) is overlap
        assert _OverlapAudit(None, 120.0, 8.0).overlaps(layout) is overlap
        assert _OverlapAudit(Layout((first,)), 120.0, 8.0).overlaps(layout) is overlap


def test_contact_inside_the_base_stays_the_callers_business():
    # Whatever is joined to a piece of the base, what that piece overlaps in it was there.
    from duplotrain.layout import Placement
    from duplotrain.solver import _OverlapAudit

    straight = default_catalog()["straight"]
    over = Placement(straight, Pose.make(x=64, y=-64, heading=6))
    aside = Placement(straight, Pose.make(x=164, y=200))
    for others in ((over,), (over, aside), (aside, over), (aside,), ()):
        base = Layout((Placement(straight, ORIGIN), *others))
        assert _solution_overlaps(base, 0, 120.0, 8.0) is (over in others)
        grown, _ = base.attach(straight, 0, (0, 1))
        audit = _OverlapAudit(base, 120.0, 8.0)
        assert _solution_overlaps(grown, len(base), 120.0, 8.0) is audit.overlaps(grown) is False
        assert _solution_overlaps(grown, 0, 120.0, 8.0) is (over in others)
