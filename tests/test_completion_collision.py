"""Completions must respect the base layout: no candidate may overlap existing
tiles, and a gap whose only closure is physically blocked must report NO way."""

import math
from dataclasses import replace

import pytest

from duplotrain.catalog import default_catalog
from duplotrain.collision import UNDERPASS_MIN
from duplotrain.geometry import ORIGIN, Pose
from duplotrain.gui import Session
from duplotrain.layout import Layout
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
    # Refused by the search as pieces reach the blocker, not by the audit of
    # closures already found through it.
    assert result.stats.pruned_collision and not result.stats.dropped_overlap


@pytest.mark.parametrize("engine", ["field", "lattice"])
def test_future_joint_exemption_does_not_ignore_unrelated_obstacle(engine):
    catalog, base, grow, close, witness = crossing_completion()
    base, _ = base.with_piece(catalog["straight"], ORIGIN)
    blocked, _ = witness.with_piece(catalog["straight"], ORIGIN)
    assert _solution_overlaps(blocked, 0, 120, 8)
    result = solve(
        {"crossing": 1, "lower": 1}, catalog,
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
    near = CollisionField.near

    def recorded(field, bounds, half_width, ignore):
        exempted.append(set(ignore))
        return near(field, bounds, half_width, ignore)

    monkeypatch.setattr(CollisionField, "near", recorded)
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


def test_shared_overlap_audit_matches_the_standalone_audit_and_restores_its_field():
    from duplotrain import build_chain
    from duplotrain.solver import _OverlapAudit

    catalog = default_catalog()
    base = build_chain([(catalog["curve"], 0, 1)] * 6 + [(catalog["ramp"], 0, 1)])
    audit = _OverlapAudit(base, 120.0, 8.0)
    # A cloud of discs for each placement, and one more for each of the base's two
    # open ends, where the body reaches as far as a tab.
    base_open = base.open_ports()
    assert [sorted(ports) for ports in base_open] == [[0]] + [[]] * 5 + [[1]]
    in_base = sum(len(p.body_clouds(8.0, ports)) for p, ports in zip(base, base_open, strict=True))
    assert len(audit.field._clouds) == in_base == len(base) + 2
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
        # The field is the base and the kept prefix: the base's placements whose open
        # ends the layout joins, as they then are, and the layout's own.
        assert len(audit.field._clouds) == in_base + sum(entry[4] for entry in audit.pushed)
        joins = [index for index, ports in enumerate(base_open)
                 if any((index, port) in layout.links for port in ports)]
        if layout.placements[:len(base)] == base.placements:
            again = [entry for entry in audit.pushed if entry[0] < len(base)]
            assert [entry[0] for entry in again] == joins and audit.pushed[:len(again)] == again
            assert all(entry[3] == layout.open_ports()[entry[0]] for entry in again)
            # Each has an added piece joined to it: it was checked like one, against all
            # that lay there before it but itself and the placements the base joins it
            # to. The added pieces come after it, whichever they are.
            for index, _placement, unchecked, _ports, _clouds in again:
                beside = {b[0] for a, b in layout.links.items() if a[0] == index}
                assert max(beside) >= len(base)
                assert unchecked == {other for other in beside if other < len(base)} | {index}
        verdicts.add(expected)
    assert verdicts == {True, False}
    # A layout over another base is audited standalone, and the loop-mode
    # auditor without a base behaves like the plain function.
    empty = _OverlapAudit(None, 120.0, 8.0)
    for layout in candidates:
        assert empty.overlaps(layout) is _solution_overlaps(layout, 0, 120.0, 8.0)
        assert len(empty.field._clouds) == sum(entry[4] for entry in empty.pushed)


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
    in_base = len(audit.field._clouds)
    for layout in (Layout(copies + (extra,), dict(base.links)), onto_base,
                   Layout(copies[:3], {}), Layout(), base):
        assert audit.overlaps(layout) is _solution_overlaps(layout, len(base), 120.0, 8.0)
        assert len(audit.field._clouds) == in_base + sum(entry[4] for entry in audit.pushed)


def test_shared_overlap_audit_keeps_a_prefix_only_with_the_same_links():
    """Consecutive loop solutions share placements; transits and closings change
    which earlier placements a kept piece is linked to and which of its connectors
    stay open, so a kept prefix must carry the same link sets and open connectors,
    and every verdict must equal the standalone audit's."""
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
            assert len(audit.field._clouds) == sum(entry[4] for entry in audit.pushed)
            # Every kept entry is the same object, checked under the same links.
            shared = sum(1 for a, b in zip(before, audit.pushed, strict=False) if a is b)
            kept += shared
            open_ports = layout.open_ports()
            for position, (index, placement, links, ports, clouds) in enumerate(audit.pushed):
                assert index == position  # over no base: the layout's placements, in order
                current = layout.placements[index]  # a kept entry is an earlier object
                assert placement is current or (placement.piece is current.piece
                                                and placement.frame is current.frame)
                assert links == {b[0] for a, b in layout.links.items() if a[0] == index}
                assert ports == open_ports[index]
                assert clouds == len(placement.body_clouds(8.0, ports))
        assert kept > 0


def test_shared_overlap_audit_checks_a_piece_anew_under_other_links_or_with_other_ends_open():
    # A kept placement has been checked against those before it, but for the ones it is
    # linked to, with the body its open connectors leave it. Links name any two ends
    # here: an audit takes a layout's links as they are.
    from duplotrain.layout import Placement
    from duplotrain.solver import _OverlapAudit

    straight = default_catalog()["straight"]
    first = Placement(straight, Pose.make())
    second = Placement(straight, Pose.make(x=128))
    upon = Placement(straight, Pose.make(x=-64, y=10))  # lies on the first, clear of the second
    away = Placement(straight, Pose.make(y=1000))

    def layout(placements, *pairs):
        return Layout(placements, {end: other for a, b in pairs for end, other in ((a, b), (b, a))})

    # The same four placements, each with the same connectors open, and the third linked
    # to the first or to the second: next to the second it overlaps the first.
    four = (first, second, upon, away)
    to_first = layout(four, ((0, 1), (1, 0)), ((2, 0), (0, 0)), ((3, 0), (1, 1)))
    to_second = layout(four, ((0, 1), (1, 0)), ((2, 0), (1, 1)), ((3, 0), (0, 0)))
    assert to_first.open_ports() == to_second.open_ports()
    audit = _OverlapAudit(None, 120.0, 8.0)
    for candidate, verdict in ((to_first, False), (to_second, True), (to_first, False),
                               (to_second, True), (to_second, True), (to_first, False)):
        assert _solution_overlaps(candidate, 0, 120.0, 8.0) is verdict
        assert audit.overlaps(candidate) is verdict
    # The same three placements under the same links by index, the first one's far end
    # open or joined: 20 mm in front of it track is clear of a tab, not of half a width.
    across = Placement(straight, Pose.make(x=128 + 32 + 20, y=-64, heading=6))
    three = (first, upon, across)
    far_open = layout(three, ((1, 0), (0, 0)))
    far_joined = layout(three, ((1, 0), (0, 0)), ((1, 1), (0, 1)))
    assert [sorted(ports) for ports in far_open.open_ports()] == [[1], [1], [0, 1]]
    assert [sorted(ports) for ports in far_joined.open_ports()] == [[], [], [0, 1]]
    audit = _OverlapAudit(None, 120.0, 8.0)
    for candidate, verdict in ((far_open, False), (far_joined, True), (far_open, False),
                               (far_open, False), (far_joined, True), (far_joined, True)):
        assert _solution_overlaps(candidate, 0, 120.0, 8.0) is verdict
        assert audit.overlaps(candidate) is verdict


def test_shared_overlap_audit_goes_by_the_layouts_links_where_they_are_not_the_bases():
    # The audit holds its base as the base's links leave it. A layout over the same
    # placements that lacks one of those links has smaller bodies there than the field,
    # and one that joins two of the base's ends to each other larger ones: both are
    # audited standalone, and what the field keeps of earlier candidates stays.
    from duplotrain.layout import Placement
    from duplotrain.solver import _OverlapAudit

    straight = default_catalog()["straight"]
    first = Placement(straight, Pose.make())
    other = Placement(straight, Pose.make(y=1000))
    across = Placement(straight, Pose.make(x=128 + 32 + 20, y=-64, heading=6))
    linked = {(0, 1): (1, 0), (1, 0): (0, 1)}  # the first one's far end, to a piece elsewhere
    base = Layout((first, other), linked)
    audit = _OverlapAudit(base, 120.0, 8.0)
    clear = Layout((first, other, Placement(straight, Pose.make(y=-1000))), linked)
    kept = Layout((first, other, across), linked)
    lacking = Layout((first, other, across), {})
    rewired = Layout((first, other, across), {(0, 1): (1, 1), (1, 1): (0, 1)})
    more = Layout((first, other, across), {**linked, (0, 0): (1, 1), (1, 1): (0, 0)})
    beside = Placement(straight, Pose.make(x=-32 - 20, y=-64, heading=6))
    near_end = Layout((first, other, beside), linked)  # 20 mm in front of its open near end
    near_joined = Layout((first, other, beside), {**linked, (0, 0): (1, 1), (1, 1): (0, 0)})
    for candidate, verdict, standalone in (
            (clear, False, False), (kept, True, False), (clear, False, False),
            (lacking, False, True), (more, True, True), (rewired, True, True),
            (near_end, False, False), (near_joined, True, True), (clear, False, False),
            (lacking, False, True)):
        assert _solution_overlaps(candidate, 2, 120.0, 8.0) is verdict
        before = list(audit.pushed)
        assert audit.overlaps(candidate) is verdict
        if standalone:
            assert audit.pushed == before != []
        else:
            assert len(audit.pushed) == (not verdict)


def test_a_base_piece_an_added_one_is_joined_to_is_audited_with_the_body_it_then_has():
    # A straight at a bridge's crest, raised on bricks, its far end open, and track on the
    # floor across, 50 mm past that end: clear of the end's tab. An arch and a ramp from
    # there would pass over the floor track, which an arch allows. The raised straight,
    # once joined, has its half disc back, 32 mm past its end and solid down to the
    # floor, and overlaps the floor track with it. Over a base free of overlaps a search
    # offers nothing that is not: Check layout would name the two.
    from duplotrain import build_chain
    from duplotrain.editor_tools import check_session
    from duplotrain.solver import _OverlapAudit

    catalog = default_catalog()
    ramp, span, straight = catalog["ramp"], catalog["span"], catalog["straight"]
    found = {}
    for past in (50, 62):
        base = build_chain([(ramp, 0, 1), (span, 0, 1), (straight, 0, 1)])
        assert (float(base.pose_of((2, 1)).x), float(base.pose_of((2, 1)).z)) == (640.0, 76.8)
        base, across = base.with_piece(straight, Pose.make(x=640 + past, y=-64, heading=6))
        base, landing = base.with_piece(straight, Pose.make(x=640 + 192 + 320))
        assert not _solution_overlaps(base, 0, 120.0, 8.0)
        assert check_session(Session(history=[base]))["overlaps"] == []
        found[past] = solve({"span": 1, "ramp": 1}, catalog, SolverConfig(min_pieces=1),
                            base=base, grow_from=(2, 1), close_onto=(landing, 0))
        # The one closure there is, built by hand: an arch, a ramp, onto the landing.
        closed, arch = base.attach(span, 1, (2, 1))
        closed, down = closed.attach(ramp, 1, (arch, 0))
        closed = closed.join((down, 0), (landing, 0))
        overlaps = past == 50
        assert _solution_overlaps(closed, 0, 120.0, 8.0) is overlaps
        assert _solution_overlaps(closed, len(base), 120.0, 8.0) is overlaps
        audit = _OverlapAudit(base, 120.0, 8.0)
        assert audit.overlaps(closed) is overlaps and audit.overlaps(closed) is overlaps
        assert check_session(Session(history=[closed]))["overlaps"] == (
            [[2, across]] if overlaps else [])
    assert [len(found[past].solutions) for past in (50, 62)] == [0, 1]
    assert [found[past].stats.dropped_overlap for past in (50, 62)] == [1, 0]
    assert found[62].solutions[0].layout.piece_counts == {"ramp": 2, "span": 2, "straight": 3}


def test_an_audit_takes_a_link_that_names_no_placement_for_joining_nothing():
    # A layout built by hand may hold links to placements it has not: they join nothing,
    # and the ends they name stay as open as they were.
    from duplotrain.layout import Placement
    from duplotrain.solver import _OverlapAudit

    straight = default_catalog()["straight"]
    first = Placement(straight, Pose.make())
    across = Placement(straight, Pose.make(x=128 + 32 + 20, y=-64, heading=6))
    odd = {(5, 0): (0, 1), (-1, 1): (0, 0), (0, -1): (1, 0)}
    layout = Layout((first, across), odd)
    assert layout.open_ports() == (frozenset({0, 1}), frozenset({0, 1}))
    assert _solution_overlaps(layout, 0, 120.0, 8.0) is False
    assert _solution_overlaps(layout, 1, 120.0, 8.0) is False
    assert _OverlapAudit(None, 120.0, 8.0).overlaps(layout) is False
    assert _OverlapAudit(Layout((first,)), 120.0, 8.0).overlaps(layout) is False
    # A link from an end of the base to a placement there is not leaves that end joined,
    # to nothing that was added: over the two as a base, they stay the base's business.
    dangling = Layout((first, across, Placement(straight, Pose.make(y=1000))), {(0, 1): (7, 0)})
    assert dangling.open_ports()[0] == frozenset({0})
    over_two = _OverlapAudit(Layout((first, across)), 120.0, 8.0)
    assert over_two.overlaps(dangling) is _solution_overlaps(dangling, 2, 120.0, 8.0) is False
    assert over_two.pushed == [] and _solution_overlaps(dangling, 0, 120.0, 8.0) is True


def test_contact_inside_the_base_stays_the_callers_business_pair_by_pair():
    # A base piece that an added piece is joined to is audited again, but not against what
    # it overlaps in the base already: that pair was there before. A pair that its regrown
    # end brings is new, whatever else the piece overlaps.
    from duplotrain.layout import Placement
    from duplotrain.solver import _OverlapAudit

    straight = default_catalog()["straight"]
    wide = replace(straight, id="wide", width=100.0)
    thin = replace(straight, id="thin", width=32.0)
    over = Placement(straight, Pose.make(x=64, y=-64, heading=6))  # across the wide piece
    beside = Placement(straight, Pose.make(x=164, y=60))  # 36 mm past its far end, to one side
    for others, verdict in (((over,), False), ((over, beside), True), ((beside, over), True),
                            ((beside,), True), ((), False)):
        base = Layout((Placement(wide, ORIGIN), *others))
        assert _solution_overlaps(base, 0, 120.0, 8.0) is (over in others)
        grown, _ = base.attach(thin, 0, (0, 1))
        assert _solution_overlaps(grown, len(base), 120.0, 8.0) is verdict
        audit = _OverlapAudit(base, 120.0, 8.0)
        assert audit.base_exempt[0] == {0} | ({1 + others.index(over)} if over in others else set())
        assert audit.overlaps(grown) is verdict and audit.overlaps(grown) is verdict
        assert _solution_overlaps(grown, 0, 120.0, 8.0) is (verdict or over in others)


def test_shared_overlap_audit_takes_a_link_from_a_face_nothing_joins_as_the_standalone_does():
    # A buffer whose one connector is joined has no end an added piece could be joined
    # to. A layout built by hand that links its bumper all the same is audited standalone.
    from duplotrain.layout import Placement
    from duplotrain.solver import _OverlapAudit

    catalog = default_catalog()
    base, _ = Layout().with_piece(catalog["buffer"], ORIGIN)
    base, _ = base.attach(catalog["straight"], 0, (0, 0))
    assert base.open_ports() == (frozenset(), frozenset({1}))
    audit = _OverlapAudit(base, 120.0, 8.0)
    assert sorted(audit.base_exempt) == [1]
    across = Placement(catalog["straight"], Pose.make(x=64 + 32 + 20, y=-64, heading=6))
    linked = Layout(base.placements + (across,), {**base.links, (0, 1): (2, 0), (2, 0): (0, 1)})
    loose = Layout(base.placements + (across,), dict(base.links))
    for layout in (linked, loose, linked):
        assert audit.overlaps(layout) is _solution_overlaps(layout, 2, 120.0, 8.0) is False
    assert [entry[0] for entry in audit.pushed] == [2]  # the loose one's, kept
