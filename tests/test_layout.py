"""Layout assembly, the classic identities, and serialisation."""

import math
import random
from dataclasses import replace
from fractions import Fraction

import pytest

from duplotrain.catalog import default_catalog
from duplotrain.editor_tools import check_session
from duplotrain.exact import Alg
from duplotrain.geometry import DEGREES_PER_STEP, ORIGIN, Pose
from duplotrain.gui import Session
from duplotrain.layout import Layout, Placement, build_chain, layout_from_dict, layout_to_dict
from duplotrain.pieces import Arc, Straight, parse_piece
from duplotrain.validation import check_layout_json
from tests.test_congruence import built, track, transform


def chain_end(layout: Layout) -> tuple:
    """(pose of the last piece's open exit)."""
    open_ends = layout.connectable_ends()
    # build_chain leaves exactly the first entry and last exit open.
    return layout.pose_of(open_ends[-1])


LEFT = (0, 1)  # enter a curve at port a: turn left
RIGHT = (1, 0)  # enter at port b: turn right


def test_twelve_curves_close_a_circle(catalog):
    curve = catalog["curve"]
    layout = build_chain([(curve, *LEFT)] * 12)
    end = chain_end(layout)
    assert end == ORIGIN  # back at the anchor, exactly
    closed = layout.join(layout.connectable_ends()[1], layout.connectable_ends()[0])
    assert closed.is_closed
    # Outer diameter of the circle: centreline square of 512 plus one track width.
    width, height = closed.size()
    assert width == pytest.approx(512 + 64, abs=1.0)
    assert height == pytest.approx(512 + 64, abs=1.0)


def test_classic_starter_oval_closes_exactly(catalog):
    """12 curves + 4 straights: the layout in every DUPLO starter set."""
    curve, straight = catalog["curve"], catalog["straight"]
    pieces = (
        [(straight, 0, 1)] * 2
        + [(curve, *LEFT)] * 6
        + [(straight, 0, 1)] * 2
        + [(curve, *LEFT)] * 6
    )
    layout = build_chain(pieces)
    assert chain_end(layout) == ORIGIN
    closed = layout.join(layout.connectable_ends()[1], layout.connectable_ends()[0])
    assert closed.is_closed
    width, height = closed.size()
    # 832 x 576 mm outer envelope, from the research dossier's arithmetic.
    assert sorted((round(width), round(height))) == [576, 832]


def test_lane_change_identity(catalog):
    """L+R is a lane change: ahead two straights' worth, sideways 2R(1-cos30)."""
    curve = catalog["curve"]
    layout = build_chain([(curve, *LEFT), (curve, *RIGHT)])
    end = chain_end(layout)
    assert end.heading == 0
    assert end.x == Alg(256)
    assert end.y == Alg(512, 0, -256, 0)  # 2 * (256 - 128*sqrt3) ~ 68.6 mm
    assert float(end.y) == pytest.approx(68.595, abs=1e-3)


def test_lrrl_snake_equals_four_straights(catalog):
    """L,R,R,L advances exactly 4 straights with zero net offset."""
    curve = catalog["curve"]
    layout = build_chain(
        [(curve, *LEFT), (curve, *RIGHT), (curve, *RIGHT), (curve, *LEFT)]
    )
    end = chain_end(layout)
    assert end == ORIGIN.then(512, 0, 0, 0)


def test_rrll_is_a_documented_near_miss(catalog):
    """R,R,L,L ('Regel 3') is famously 4.59 mm short of 3.5 straights' advance."""
    curve = catalog["curve"]
    layout = build_chain(
        [(curve, *RIGHT), (curve, *RIGHT), (curve, *LEFT), (curve, *LEFT)]
    )
    end = chain_end(layout)
    assert end.heading == 0
    assert end.x == Alg(0, 0, 256, 0)  # 256*sqrt3 exactly
    assert 3.5 * 128 - float(end.x) == pytest.approx(4.59, abs=0.01)


def test_bridge_chain_returns_to_ground(catalog):
    """Ramp up, arch up to the crest, arch down, ramp down: 1024 mm, back at z=0."""
    ramp, span = catalog["ramp"], catalog["span"]
    layout = build_chain(
        [(ramp, 0, 1), (span, 0, 1), (span, 1, 0), (ramp, 1, 0)]
    )
    end = chain_end(layout)
    assert end == ORIGIN.then(1024, 0, 0, 0)  # 8 straights of run, back at z=0
    # Ramp top sits at 3 bricks; the crest between the two arches at 4 bricks.
    ramp_top = layout.placements[1].port_pose(0)
    assert float(ramp_top.z) == pytest.approx(57.6)
    crest = layout.placements[1].port_pose(1)
    assert float(crest.z) == pytest.approx(76.8)


def test_level_crossing_reports_its_plate_footprint(catalog):
    """Bounds grow perpendicular to travel plus the declared end overhang: the level
    crossing is a 160 x 160 plate, not 288 x 160."""
    lc = build_chain([(catalog["level_crossing"], 0, 1)])
    width, height = lc.size()
    assert (round(width), round(height)) == (160, 160)


def test_track_is_sampled_along_its_centreline_and_a_road_plate_across_its_width(catalog):
    # Track is its centreline swept by a disc of half its width: every piece but the
    # level crossing is sampled exactly there, as its drawing is, up to a sealed face
    # (a buffer's bumper, an off-ramp's foot), which nothing ever joins.
    for piece in catalog.values():
        centreline = tuple(point for line in piece.all_centrelines(8.0) for point in line)
        if piece.end_overhang:
            assert piece.id == "level_crossing" and piece.body_points(8.0) != centreline
        elif piece.sealed:
            assert piece.id in ("buffer", "offramp")
            assert piece.body_points(8.0) == centreline[:-2]
            assert piece.body_radius == piece.width / 2
        else:
            assert piece.body_points(8.0) == centreline
            assert piece.body_radius == piece.width / 2
    # The plate's discs have its overhang for their radius, in nine rows across it:
    # together they end where the plate does, 16 mm past each connector and 80 mm to
    # either side, and nowhere reach farther from the track than half its width.
    plate = catalog["level_crossing"]
    centres = plate.body_points(8.0)
    assert plate.body_radius == 16 and len(centres) == 9 * 17
    assert {y for _x, y, _z in centres} == {16.0 * row for row in range(-4, 5)}
    assert {x for x, _y, _z in centres} == {8.0 * step for step in range(17)}
    assert {z for _x, _y, z in centres} == {0.0}
    # Along the track the rows take the centreline's own samples, so every disc of
    # theirs lies inside the one the centreline had there; sampled more coarsely than
    # their radius, they keep to a radius apart.
    middle = [point for point in centres if point[1] == 0.0]
    assert middle == [point for line in plate.all_centrelines(8.0) for point in line]
    assert {x for x, _y, _z in plate.body_points(32.0)} == {16.0 * step for step in range(9)}
    # A body overhanging by its half width or more keeps the centreline's discs. So
    # does one overhanging by too little for discs of that size to cover it, and one
    # more than eighteen such discs wide: rows without end would cost more to sample
    # than a piece's paths are allowed to.
    for overhang in (4, 6, 8, 80, 200):
        other = replace(plate, end_overhang=float(overhang))
        assert other.body_radius == 80 and other.body_points(8.0) == tuple(
            point for line in other.all_centrelines(8.0) for point in line)
        assert len(other.body_clouds(8.0)) == 1
    assert replace(plate, end_overhang=10.0).body_radius == 10
    assert replace(plate, width=100.0, end_overhang=7.0).body_radius == 50  # under 8 mm
    narrow = replace(plate, width=144.0, end_overhang=8.0)  # eighteen discs wide
    assert narrow.body_radius == 8 and len(narrow.body_points(8.0)) == 17 * 17
    assert replace(plate, width=145.0, end_overhang=8.0).body_radius == 72.5
    # Rows follow the track round a bend, a quarter turn to its left and right.
    bend = parse_piece({"id": "bend", "width": 96, "end_overhang": 16, "paths": [
        {"segments": [{"type": "arc", "radius": 256, "degrees": 90}]}]})
    radii = sorted({round(math.hypot(x, y - 256), 6) for x, y, _z in bend.body_points(8.0)})
    assert bend.body_radius == 16 and radii == [224, 240, 256, 272, 288]


@pytest.mark.parametrize("between, overlap", [
    (["straight"], False), (["curve"], False), (["curve", "curve"], False),
])
def test_road_plates_a_piece_apart_stand_clear_of_each_other(catalog, between, overlap):
    # Two plates with one piece between them are 96 mm apart at the least: the plate
    # ends 16 mm past its connector, not half its width past it.
    from duplotrain.solver import _solution_overlaps

    plate = catalog["level_crossing"]
    chain = build_chain([(plate, 0, 1)] + [(catalog[pid], 0, 1) for pid in between]
                        + [(plate, 0, 1)])
    assert _solution_overlaps(chain, 0, 120, 8) is overlap


@pytest.mark.parametrize("pose, overlap", [
    # Beside the plate: 80 mm of plate, 32 mm of track, less the 2 mm that touching takes.
    (Pose.make(y=109), True), (Pose.make(y=110), False), (Pose.make(y=-110), False),
    # Across the track beyond the plate's ends, 16 mm before its start and 144 mm after:
    # clear from 30 mm off them.
    (Pose.make(x=172, y=-64, heading=6), True), (Pose.make(x=176, y=-64, heading=6), False),
    (Pose.make(x=-48, y=-64, heading=6), False), (Pose.make(x=-44, y=-64, heading=6), True),
    # Past a corner: the plate's corners are rounded by its overhang, 16 mm.
    (Pose.make(x=174, y=110, heading=0), False), (Pose.make(x=150, y=90, heading=0), True),
])
def test_a_road_plate_claims_its_own_floor_and_no_more(catalog, pose, overlap):
    from duplotrain.solver import _solution_overlaps

    layout, _ = Layout().with_piece(catalog["level_crossing"], ORIGIN)
    layout, _ = layout.with_piece(catalog["straight"], pose)
    assert _solution_overlaps(layout, 0, 120, 8) is overlap
    # Check layout reports the same pair.
    assert check_session(Session(history=[layout]))["overlaps"] == ([[0, 1]] if overlap else [])


def test_a_road_plates_corners_are_filled_with_small_discs(catalog):
    # Rows of discs leave each corner round, 6.6 mm of the plate's diagonal that a
    # second plate could lie on. Three discs of a quarter of their radius fill each
    # corner, inside the plate: one in it and one along each of its edges.
    plate = catalog["level_crossing"]
    (rows, radius), (corners, small) = plate.body_clouds(8.0)
    assert rows == plate.body_points(8.0) and (radius, small) == (16, 4) and len(corners) == 12
    assert {z for _x, _y, z in corners} == {0.0}
    assert {(abs(x - 64), abs(y)) for x, y, _z in corners} == {(76, 76), (72, 76), (76, 72)}
    assert (-12.0, -76.0, 0.0) in corners and (136.0, 76.0, 0.0) in corners
    for piece in catalog.values():
        if not piece.end_overhang and not piece.sealed:
            assert piece.body_clouds(8.0) == ((piece.body_points(8.0), piece.width / 2),)
    # An audit takes a placement's body as its clouds of discs, each with its radius.
    chain = build_chain([(catalog["straight"], 0, 1), (plate, 0, 1)])
    straight, crossing = chain.placements
    assert straight.body_clouds(8.0) == ((straight.body_points(8.0), 32.0),)
    (rows, radius), (fill, small) = crossing.body_clouds(8.0)
    assert rows == crossing.body_points(8.0) and (radius, small) == (16, 4)
    assert fill == tuple((x + 128, y, z) for x, y, z in corners)
    # Round a bend the fill follows the ends: a quarter turn's far end faces up the page.
    bend = parse_piece({"id": "bend", "width": 96, "end_overhang": 16, "paths": [
        {"segments": [{"type": "arc", "radius": 256, "degrees": 90}]}]})
    far = sorted((round(x, 6), round(y, 6)) for x, y, _z in bend.body_clouds(8.0)[1][0] if y > 128)
    assert far == [(212.0, 264.0), (212.0, 268.0), (216.0, 268.0),
                   (296.0, 268.0), (300.0, 264.0), (300.0, 268.0)]
    # And up a slope: each end's fill lies at that end's height.
    slope = parse_piece({"id": "slope", "width": 96, "end_overhang": 16, "paths": [
        {"segments": [{"type": "ramp", "run": 128, "rise": 32}]}]})
    heights = sorted(z for _x, _y, z in slope.body_clouds(8.0)[1][0])
    assert heights == [0.0] * 6 + [32.0] * 6


@pytest.mark.parametrize("piece, pose, overlap", [
    # Corner on corner, plates square to each other: they may share the 2 mm that
    # touching takes and the corner's last 1.7 mm, and no more.
    ("level_crossing", Pose.make(x=158, y=158), False),
    ("level_crossing", Pose.make(x=156, y=156), True),
    ("level_crossing", Pose.make(x=156, y=156, z=120), False),  # a storey up: clear
    ("level_crossing", Pose.make(x=156, y=-156), True),
    ("level_crossing", Pose.make(x=-156, y=156), True),
    ("level_crossing", Pose.make(x=-156, y=-156), True),
    ("level_crossing", Pose.make(x=222, y=94, heading=6), False),
    ("level_crossing", Pose.make(x=220, y=92, heading=6), True),
    # A plate turned by 15 degrees, its corner 11 mm into the other's edge.
    ("level_crossing", Pose.make(x=130, y=150, heading=1), True),
    # A straight's side across a corner, 8 mm into it.
    ("straight", Pose.make(x=226, y=14, heading=16), True),
    # Edge to edge nothing changed: flush plates are legal, and 2 mm of overlap too.
    ("level_crossing", Pose.make(x=0, y=160), False),
    ("level_crossing", Pose.make(x=0, y=158), False),
    ("level_crossing", Pose.make(x=0, y=157), True),
    ("level_crossing", Pose.make(x=160, y=0), False),
    ("level_crossing", Pose.make(x=157, y=0), True),
])
def test_a_road_plate_claims_its_corners(catalog, piece, pose, overlap):
    from duplotrain.solver import _OverlapAudit, _solution_overlaps

    layout, _ = Layout().with_piece(catalog["level_crossing"], ORIGIN)
    layout, _ = layout.with_piece(catalog[piece], pose)
    assert _solution_overlaps(layout, 0, 120, 8) is overlap
    assert _OverlapAudit(None, 120, 8).overlaps(layout) is overlap
    # Over a base that holds the plate: its corners are in the field with its rows.
    held = Layout(layout.placements[:1])
    assert _OverlapAudit(held, 120, 8).overlaps(layout) is overlap
    assert check_session(Session(history=[layout]))["overlaps"] == ([[0, 1]] if overlap else [])
    # Either piece first: the corner's discs are checked whichever comes second.
    swapped, _ = Layout().with_piece(catalog[piece], pose)
    swapped, _ = swapped.with_piece(catalog["level_crossing"], ORIGIN)
    assert _solution_overlaps(swapped, 0, 120, 8) is overlap
    assert check_session(Session(history=[swapped]))["overlaps"] == ([[0, 1]] if overlap else [])


@pytest.mark.parametrize("between", ["SSSSLRLLLLLLLSLSRR", "LSSRRRRRRRRLR"])
def test_track_that_lays_one_road_plate_on_another_corner_overlaps(catalog, between):
    # Exact joints of built-in pieces bring a second plate's corner onto the first:
    # a square of 10.3 mm of both plates after eighteen pieces, 69 mm2 after thirteen.
    from duplotrain.solver import _OverlapAudit, _solution_overlaps

    step = {"X": (catalog["level_crossing"], 0, 1), "S": (catalog["straight"], 0, 1),
            "L": (catalog["curve"], 0, 1), "R": (catalog["curve"], 1, 0)}
    chain = build_chain([step[c] for c in "X" + between + "X"])
    last = len(between) + 1
    assert _solution_overlaps(chain, 0, 120, 8)
    assert check_session(Session(history=[chain]))["overlaps"] == [[0, last]]
    # The audit over a base agrees, whichever plate the base holds, and after a
    # candidate it kept (a plate's two clouds leave the field together).
    base = build_chain([step[c] for c in "X" + between[:4]])
    audit = _OverlapAudit(base, 120, 8)
    clear = build_chain([step[c] for c in "X" + between[:4] + "XSS"])
    for layout, verdict in ((clear, False), (chain, True), (clear, False), (chain, True)):
        assert audit.overlaps(layout) is verdict
    assert _solution_overlaps(chain, last, 120, 8)  # the second plate alone is new


def test_a_narrow_overhanging_body_refuses_nothing_its_centreline_accepted():
    # A kerb 40 mm wide that overhangs by 12 mm, round a quarter bend: its rows take
    # the centreline's samples, each disc inside the one the centreline had, so a
    # straight the centreline's discs cleared stays clear.
    from duplotrain.solver import _solution_overlaps

    spec = {"id": "kerb", "width": 40, "paths": [
        {"segments": [{"type": "arc", "radius": 256, "degrees": 90}]}]}
    plain, kerb = parse_piece(spec), parse_piece({**spec, "end_overhang": 12})
    assert (plain.body_radius, kerb.body_radius) == (20, 12)
    centreline = [point for line in kerb.all_centrelines(8.0) for point in line]
    for index, (x, y, _z) in enumerate(kerb.body_points(8.0)):
        cx, cy, _cz = centreline[index // 3]  # three rows: a sample's discs follow each other
        assert math.hypot(x - cx, y - cy) + 12 <= 20 + 1e-9
    straight = default_catalog()["straight"]
    pose = Pose.make(x=171, y=Fraction(-11, 2), heading=3)
    for piece in (plain, kerb):
        layout, _ = Layout().with_piece(piece, ORIGIN)
        layout, _ = layout.with_piece(straight, pose)
        assert not _solution_overlaps(layout, 0, 120, 8)


def test_past_an_end_nothing_is_joined_to_a_body_reaches_as_far_as_its_tab(catalog):
    # A disc of half the width reaches as far past an end as to each side. Past a
    # joined end that is the neighbour's floor; past any other only the connector's
    # tab lies there, 16 mm of it. The discs within that much less than their radius
    # of such an end go, and a row of discs of the tab's reach stands at each of them.
    from duplotrain.pieces import TAB_REACH

    def ends(piece, ports=frozenset()):
        # The discs at a piece's ends nothing is joined to, (centres, radius): the cloud
        # after its first, if it has one.
        body, *others = piece.body_clouds(8.0, ports)
        assert body == (piece.body_points(8.0, ports), piece.body_radius) and len(others) < 2
        return others[0] if others else None

    straight, curve, switch = catalog["straight"], catalog["curve"], catalog["switch"]
    centreline = tuple(point for line in straight.all_centrelines(8.0) for point in line)
    assert TAB_REACH == 16
    assert straight.body_points(8.0) == straight.body_points(8.0, frozenset()) == centreline
    assert ends(straight) is None
    far = frozenset({1})
    assert straight.body_points(8.0, far) == centreline[:15]  # the samples at 120 and 128 mm go
    assert ends(straight, far) == (
        tuple((x, y, 0.0) for x in (120.0, 128.0) for y in (-16.0, 0.0, 16.0)), 16.0)
    both = frozenset({0, 1})
    assert straight.body_points(8.0, both) == centreline[2:15]
    assert {x for x, _y, _z in ends(straight, both)[0]} == {0.0, 8.0, 120.0, 128.0}
    # Round a bend the rows stand across the track: a curve's eighteen samples lie 7.9 mm
    # apart, three of them nearer than 16 mm along it to its far end.
    bend = tuple(point for line in curve.all_centrelines(8.0) for point in line)
    assert curve.body_points(8.0, far) == bend[:15] and curve.body_points(8.0, both) == bend[3:15]
    rows, radius = ends(curve, far)
    assert radius == 16 and len(rows) == 9
    for index, (x, y, _z) in enumerate(rows):
        cx, cy, _cz = bend[15 + index // 3]
        assert math.hypot(x - cx, y - cy) == pytest.approx((16, 0, 16)[index % 3])
    assert [round(math.hypot(x, y - 256), 6) for x, y, _z in rows[6:]] == [272, 256, 240]
    # A switch's two routes begin at its stem and end at a branch each.
    left, right = (tuple(line) for line in switch.all_centrelines(8.0))
    assert switch.body_points(8.0, frozenset({1})) == left[:15] + right
    assert switch.body_points(8.0, frozenset({2})) == left + right[:15]
    assert switch.body_points(8.0, frozenset({0})) == left[3:] + right[3:]
    assert len(ends(switch, frozenset({0, 1, 2}))[0]) == 4 * 9
    # Whichever way round a piece's routes are listed, each names its own path's ends.
    turned = replace(switch, routes=switch.routes[::-1])
    assert turned.body_clouds(8.0, frozenset({1})) == switch.body_clouds(8.0, frozenset({1}))
    # A sealed face is joined to nothing, whoever asks: a buffer's bumper.
    buffer = catalog["buffer"]
    line = tuple(buffer.all_centrelines(8.0)[0])
    assert buffer.body_points(8.0) == line[:7]
    assert buffer.body_points(8.0, frozenset({0})) == line[2:7]
    assert ends(buffer) == (
        tuple((x, y, 0.0) for x in (56.0, 64.0) for y in (-16.0, 0.0, 16.0)), 16.0)
    # A road plate ends where it does already, and so does a body no wider than two tabs.
    plate = catalog["level_crossing"]
    assert plate.body_clouds(8.0, both) == plate.body_clouds(8.0)
    narrow = replace(straight, width=32.0)
    assert narrow.body_clouds(8.0, both) == ((centreline, 16.0),)
    # A body's own overhang counts where it is the longer: track 100 mm wide with a kerb of
    # 4 mm reaches a tab's 16 mm, one that is 400 mm wide with 20 mm of kerb those 20 mm.
    kerbed = replace(straight, width=100.0, end_overhang=4.0)
    rows, radius = ends(kerbed, far)
    assert radius == 16 and kerbed.body_points(8.0, far) == centreline[:12]
    assert sorted({y for _x, y, _z in rows}) == pytest.approx([-34, -20.4, -6.8, 6.8, 20.4, 34])
    broad = replace(straight, width=400.0, end_overhang=20.0)
    assert broad.body_radius == 200 and ends(broad, far)[1] == 20
    # Its discs go from where they reach past the end by more than that overhang: of a
    # body 500 mm wide and 512 mm long, with 24 mm of kerb, the samples nearer than 226 mm.
    long = replace(parse_piece({"id": "long", "width": 500, "paths": [
        {"segments": [{"type": "straight", "run": 512}]}]}), end_overhang=24.0)
    rows, radius = ends(long, far)
    assert long.body_radius == 250 and radius == 24
    assert [x for x, _y, _z in long.body_points(8.0, far)] == [8.0 * i for i in range(36)]
    assert len(rows) == 29 * 20  # rows no farther apart than 24 mm
    # A path too short to keep a sample with both its ends free keeps the one in its
    # middle, and keeps it with one of them joined: its body grows with every joint.
    stub = parse_piece({"id": "stub", "width": 64, "paths": [
        {"segments": [{"type": "straight", "run": 16}]}]})
    assert stub.body_points(8.0, both) == ((8.0, 0.0, 0.0),)
    assert {x for x, _y, _z in ends(stub, both)[0]} == {0.0, 16.0}
    assert stub.body_points(8.0, far) == ((0.0, 0.0, 0.0), (8.0, 0.0, 0.0))
    assert {x for x, _y, _z in ends(stub, far)[0]} == {16.0}
    assert stub.body_points(8.0, frozenset({0})) == ((8.0, 0.0, 0.0), (16.0, 0.0, 0.0))
    # So does a path its width makes too short: 128 mm of track 200 mm wide.
    squat = replace(straight, width=200.0)
    assert [x for x, _y, _z in squat.body_points(8.0, both)] == [64.0]
    assert [x for x, _y, _z in squat.body_points(8.0, far)] == [0, 8, 16, 24, 32, 40, 64]
    # With an end more joined a body holds all it held: every disc of the body with more
    # ends free lies inside a disc, of the same height, of the one with fewer.
    cap = replace(parse_piece({"id": "cap", "width": 120, "paths": [
        {"segments": [{"type": "straight", "run": 48}]}]}), sealed=frozenset({1}))
    for piece in (*catalog.values(), stub, squat, cap, kerbed, narrow):
        masks = range(1 << len(piece.ports))
        bodies = {mask: piece.body_clouds(8.0, frozenset(
            port for port in range(len(piece.ports)) if mask >> port & 1)) for mask in masks}
        for more in masks:
            for fewer in masks:
                if more & fewer != fewer:
                    continue
                for points, small in bodies[more]:
                    for x, y, z in points:
                        assert any(
                            z == oz and math.hypot(x - ox, y - oy) + small <= big + 1e-9
                            for others, big in bodies[fewer] for ox, oy, oz in others
                        ), (piece.id, more, fewer)
    # Nothing is claimed that was not: every disc lies inside one of the same height that
    # the body has with all its ends joined, whichever ends are not.
    for piece in catalog.values():
        joined = [(point, piece.width / 2) for line in piece.all_centrelines(8.0) for point in line]
        if piece.end_overhang:
            joined = [(point, piece.body_radius) for point in piece.body_points(8.0)]
        for mask in range(1 << len(piece.ports)):
            free = frozenset(port for port in range(len(piece.ports)) if mask >> port & 1)
            clouds = piece.body_clouds(8.0, free)
            assert clouds[0] == (piece.body_points(8.0, free), piece.body_radius)
            assert clouds[0][0], (piece.id, sorted(free))
            if not piece.end_overhang:  # discs of a tab's reach wherever an end is free
                assert [small for _points, small in clouds[1:]] == [16.0] * bool(
                    free | piece.sealed)
            for points, radius in clouds[:1] if piece.end_overhang else clouds:
                for x, y, z in points:
                    assert any(z == oz and math.hypot(x - ox, y - oy) + radius <= big + 1e-9
                               for (ox, oy, oz), big in joined), (piece.id, sorted(free))


@pytest.mark.parametrize("pose, overlap", [
    # Across the track in front of its far end, by the gap between the end and the other's
    # side: half a width, 32 mm, was claimed there, less the 2 mm that touching takes.
    # The tab's 16 mm less those 2 mm are claimed still.
    (Pose.make(x=160 + 29, y=-64, heading=6), False),
    (Pose.make(x=160 + 15, y=-64, heading=6), False),
    (Pose.make(x=160 + 13, y=-64, heading=6), True),
    (Pose.make(x=160, y=-64, heading=6), True),
    (Pose.make(x=-32 - 15, y=-64, heading=6), False),  # and in front of its near end
    (Pose.make(x=-32 - 13, y=-64, heading=6), True),
    # Beside the end nothing changed: a width apart is clear, with the 2 mm of touching.
    (Pose.make(x=96, y=62), False), (Pose.make(x=96, y=61), True),
    (Pose.make(x=96, y=-62), False), (Pose.make(x=96, y=-61), True),
    # End to end, two tabs apart: each claims its own 16 mm.
    (Pose.make(x=128 + 30), False), (Pose.make(x=128 + 29), True),
    # Past a corner of the end, on the diagonal: the half disc reached there.
    (Pose.make(x=128 + 40, y=40, heading=3), False),
])
def test_track_may_pass_a_free_end_beyond_the_reach_of_its_tab(catalog, pose, overlap):
    from duplotrain.solver import _OverlapAudit, _solution_overlaps

    straight = catalog["straight"]
    layout, _ = Layout().with_piece(straight, ORIGIN)
    layout, _ = layout.with_piece(straight, pose)
    assert _solution_overlaps(layout, 0, 120, 8) is overlap
    assert _OverlapAudit(None, 120, 8).overlaps(layout) is overlap
    assert _OverlapAudit(Layout(layout.placements[:1]), 120, 8).overlaps(layout) is overlap
    assert check_session(Session(history=[layout]))["overlaps"] == ([[0, 1]] if overlap else [])
    swapped, _ = Layout().with_piece(straight, pose)
    swapped, _ = swapped.with_piece(straight, ORIGIN)
    assert _solution_overlaps(swapped, 0, 120, 8) is overlap
    assert check_session(Session(history=[swapped]))["overlaps"] == ([[0, 1]] if overlap else [])


@pytest.mark.parametrize("gap, overlap", [(29, False), (15, False), (13, True)])
def test_a_buffers_bumper_and_a_free_branch_claim_a_tabs_reach_too(catalog, gap, overlap):
    from duplotrain.solver import _solution_overlaps

    straight = catalog["straight"]
    # A buffer's sealed face, 64 mm from its connector.
    capped, _ = Layout().with_piece(catalog["buffer"], ORIGIN)
    capped, _ = capped.with_piece(straight, Pose.make(x=64 + 32 + gap, y=-64, heading=6))
    assert capped.open_ports() == (frozenset({0}), frozenset({0, 1}))  # its connector, no face
    assert _solution_overlaps(capped, 0, 120, 8) is overlap
    assert check_session(Session(history=[capped]))["overlaps"] == ([[0, 1]] if overlap else [])
    # A switch's left branch, whose end faces 30 degrees up from the stem's line.
    switch = catalog["switch"]
    branch, _ = Layout().with_piece(switch, ORIGIN)
    branch, _ = branch.with_piece(straight, switch.ports[1].pose.then(32 + gap, -64, 0, 6))
    assert _solution_overlaps(branch, 0, 120, 8) is overlap


def test_a_joined_end_claims_what_it_did_and_the_audit_over_a_base_knows_which_are(catalog):
    # Past a joined end the half disc is the neighbour's floor, and stays claimed: with a
    # narrower neighbour it still reaches beside it. A base's free end that a candidate
    # joins is such an end, in the audit that holds the base as in the one that does not.
    from duplotrain.solver import _OverlapAudit, _solution_overlaps

    wide = replace(catalog["straight"], id="wide", width=100.0)
    thin = replace(catalog["straight"], id="thin", width=32.0)
    straight = catalog["straight"]
    beside = Pose.make(x=164, y=60)  # 36 mm past the wide piece's end, beside the thin one
    base, _ = Layout().with_piece(wide, ORIGIN)
    alone, _ = base.with_piece(straight, beside)
    joined, _ = base.attach(thin, 0, (0, 1))
    joined, _ = joined.with_piece(straight, beside)
    assert _solution_overlaps(alone, 0, 120, 8) is False
    assert _solution_overlaps(joined, 0, 120, 8) is True
    assert _solution_overlaps(joined, 1, 120, 8) is True
    audit = _OverlapAudit(base, 120, 8)
    for layout, verdict in ((alone, False), (joined, True), (alone, False), (joined, True),
                            (joined, True), (alone, False), (alone, False)):
        assert audit.overlaps(layout) is verdict
    pieces = {**catalog, "wide": wide, "thin": thin}
    assert check_session(Session(catalog=pieces, history=[alone]))["overlaps"] == []
    assert check_session(Session(catalog=pieces, history=[joined]))["overlaps"] == [[0, 2]]
    # Check layout takes two ends that meet for neighbours, linked or not: such an end
    # is as good as joined there, where an audit of links sees two pieces overlap.
    met, _ = base.with_piece(thin, Pose.make(x=128))
    met, _ = met.with_piece(straight, beside)
    assert not met.links and met.meeting_pairs() == [((0, 1), (1, 0))]
    assert check_session(Session(catalog=pieces, history=[met]))["overlaps"] == [[0, 2]]
    assert _solution_overlaps(met, 0, 120, 8) is True
    # Whichever of the two that meet comes first, and in a layout large enough for
    # Check layout to shortlist its pairs by an index.
    turned = Layout((met.placements[1], met.placements[0], met.placements[2]))
    assert check_session(Session(catalog=pieces, history=[turned]))["overlaps"] == [[1, 2]]
    far = tuple(Placement(straight, Pose.make(-900 * i, -5000)) for i in range(1, 128))
    assert check_session(Session(catalog=pieces, history=[Layout(met.placements + far)]))[
        "overlaps"] == [[0, 2]]
    # The piece beside it in the base as well, and only the thin one added: the wide
    # piece is audited again with the body it then has, though both are the base's.
    beside_too, _ = base.with_piece(straight, beside)
    grown, _ = beside_too.attach(thin, 0, (0, 1))
    assert _solution_overlaps(beside_too, 0, 120, 8) is False
    assert _solution_overlaps(grown, 2, 120, 8) is _solution_overlaps(grown, 0, 120, 8) is True
    over_both = _OverlapAudit(beside_too, 120, 8)
    assert over_both.overlaps(grown) is True and over_both.overlaps(beside_too) is False
    assert over_both.overlaps(grown) is True
    # Two of the base's own ends that a layout joins are the base's business, and so is
    # the overlap their joint brings: over the three that meet, the layout that joins the
    # two ends and adds a piece to the one beside is audited standalone, over the base as
    # the layout joins it, and the audit that holds the base keeps what it held.
    onward, _ = met.attach(straight, 0, (2, 1))
    joint, _ = met.join((0, 1), (1, 0)).attach(straight, 0, (2, 1))
    over_met = _OverlapAudit(met, 120, 8)
    for layout in (onward, joint, onward, joint):
        assert _solution_overlaps(layout, 3, 120, 8) is False
        assert over_met.overlaps(layout) is False
        assert [entry[0] for entry in over_met.pushed] == [2, 3]
    assert _solution_overlaps(onward, 0, 120, 8) is _solution_overlaps(joint, 0, 120, 8) is True
    # The same end joined by a candidate whose third piece keeps clear, between two that
    # do not: the body the base's placement has in each layout is the one that counts.
    other, _ = base.attach(thin, 0, (0, 1))
    other, _ = other.with_piece(straight, Pose.make(x=164, y=200))
    assert audit.overlaps(other) is False and audit.overlaps(joined) is True
    assert audit.overlaps(other) is False
    # And with the base's other end joined, its far end reaches as far as a tab again,
    # whatever the audit still holds of the candidate before.
    near, _ = base.attach(thin, 1, (0, 0))
    near, _ = near.with_piece(straight, beside)
    assert [sorted(ports) for ports in near.open_ports()] == [[1], [0], [0, 1]]
    assert _solution_overlaps(near, 0, 120, 8) is _solution_overlaps(near, 1, 120, 8) is False
    for layout, verdict in ((near, False), (joined, True), (near, False), (other, False),
                            (near, False), (alone, False), (joined, True)):
        assert audit.overlaps(layout) is verdict
    # Both ends joined: the base's piece lies in the field once more, not twice.
    both_ends, _ = near.attach(thin, 0, (0, 1))
    assert audit.overlaps(both_ends) is _solution_overlaps(both_ends, 1, 120, 8) is True
    assert [entry[0] for entry in audit.pushed if entry[0] == 0] == [0]


@pytest.mark.parametrize("width, run", [(64, 16), (200, 128)])
def test_a_piece_too_short_to_keep_its_discs_is_audited_alike_however_it_is_held(
        catalog, width, run):
    # Such a piece keeps the disc at its middle whichever of its ends are free, so that
    # joining an end only adds to its body. The audit that holds it loose, as its base,
    # and adds it again once an end is joined then gives the verdict of the audit that
    # takes the layout as it is, and track that is clear of it joined is clear of it loose.
    from duplotrain.solver import _OverlapAudit, _solution_overlaps

    straight = catalog["straight"]
    short = parse_piece({"id": "short", "width": width, "paths": [
        {"segments": [{"type": "straight", "run": run}]}]})
    base, _ = Layout().with_piece(short, ORIGIN)
    audit = _OverlapAudit(base, 120, 8)
    seen = set()
    for past in range(20, 140, 4):  # track across, that far in front of its far end
        across = Pose.make(x=run + past, y=-64, heading=6)
        loose, _ = base.with_piece(straight, across)
        joined, _ = base.attach(straight, 0, (0, 0))
        joined, _ = joined.with_piece(straight, across)
        verdicts = []
        for layout in (loose, joined, loose):
            verdicts.append(_solution_overlaps(layout, 1, 120, 8))
            assert _solution_overlaps(layout, 0, 120, 8) is verdicts[-1]
            assert audit.overlaps(layout) is verdicts[-1]
            assert _OverlapAudit(base, 120, 8).overlaps(layout) is verdicts[-1]
        assert verdicts[1] or not verdicts[0]
        seen.update(verdicts)
    assert seen == {False, True}


def test_overhanging_plates_refuse_to_mate(catalog):
    lc = catalog["level_crossing"]
    layout = build_chain([(lc, 0, 1)])
    with pytest.raises(ValueError, match="overlap"):
        layout.attach(lc, 0, layout.connectable_ends()[-1])
    # A plain straight on the same end is fine.
    layout.attach(catalog["straight"], 0, layout.connectable_ends()[-1])


def test_mating_hints_never_offer_overlapping_road_plates(catalog):
    layout, a = Layout().with_piece(catalog["level_crossing"], Pose.make())
    layout, b = layout.with_piece(catalog["level_crossing"], Pose.make(x=128))
    layout, c = layout.with_piece(catalog["straight"], Pose.make(x=128))
    assert ((a, 1), (b, 0)) not in layout.matable_pairs()
    assert ((a, 1), (c, 0)) in layout.matable_pairs()
    assert [[a, 1], [b, 0]] not in Session(history=[layout]).state()["matable"]
    for first, second in layout.matable_pairs():
        layout.join(first, second)  # each advertised joint can actually be made


def test_bridge_dimensions_are_exact(catalog):
    ramp, span = catalog["ramp"], catalog["span"]
    assert ramp.exit_delta(0, 1)[2] == Alg(Fraction(288, 5))  # 57.6 mm
    assert span.exit_delta(0, 1)[2] == Alg(Fraction(96, 5))  # 19.2 mm
    layout = build_chain([(ramp, 0, 1), (span, 0, 1), (span, 1, 0), (ramp, 1, 0)])
    crest = layout.placements[1].port_pose(1)
    assert crest.z == Alg(Fraction(384, 5))  # exactly 76.8 mm at the mid-bridge joint


def test_bridge_parts_join_only_as_the_parts_can(catalog):
    ramp, span, straight = catalog["ramp"], catalog["span"], catalog["straight"]
    # A ramp's top carries only an arch's foot, and an arch's foot rests only on a
    # ramp's top: never on floor track, a crest or another ramp's foot.
    for chain in ([(straight, 0, 1), (ramp, 1, 0)], [(straight, 0, 1), (span, 0, 1)],
                  [(ramp, 0, 1), (ramp, 0, 1)], [(ramp, 0, 1), (span, 0, 1), (span, 0, 1)],
                  [(ramp, 0, 1), (ramp, 1, 0)], [(span, 1, 0), (span, 0, 1)]):
        with pytest.raises(ValueError, match="arch's foot"):
            build_chain(chain)
    # A further ramp after an arch climbs higher still; a crest also takes track
    # raised on bricks.
    higher = build_chain([(ramp, 0, 1), (span, 0, 1), (ramp, 0, 1), (span, 0, 1)])
    assert higher.pose_of((3, 1)).z == Alg(Fraction(768, 5))  # 153.6 mm
    assert not build_chain([(ramp, 0, 1), (span, 0, 1), (straight, 0, 1)]).joint_issues()


def test_a_ramps_top_and_track_that_meet_are_no_joint(catalog):
    ramp, straight = catalog["ramp"], catalog["straight"]
    layout, _ = Layout().with_piece(ramp, ORIGIN)
    layout, flat = layout.with_piece(straight, straight.frame_for(0, layout.pose_of((0, 1))))
    assert layout.pose_of((0, 1)).connects_to(layout.pose_of((flat, 0)))
    # They touch as a joint's pieces do, but are no joint: nor a near miss to close.
    assert layout.meeting_pairs() == [((0, 1), (flat, 0))] and not layout.matable_pairs()
    near = layout.gaps()
    assert [(a, b) for a, b, _gap in near] == [((0, 0), (flat, 0)), ((0, 0), (flat, 1))]
    assert layout.gaps(limit=3) == near
    with pytest.raises(ValueError, match="arch's foot"):
        layout.join((0, 1), (flat, 0), force=True)  # no play in the connectors helps
    imported = Layout(layout.placements, {(0, 1): (flat, 0), (flat, 0): (0, 1)})
    assert [issue["problems"] for issue in imported.joint_issues()] == [
        ["mismatched bridge joint"]]


def test_a_layout_stands_on_its_lowest_track_or_under_an_open_arch_foot(catalog):
    ramp, span, straight = catalog["ramp"], catalog["span"], catalog["straight"]
    assert Layout().floor() == 0
    down = build_chain([(span, 1, 0), (ramp, 1, 0), (straight, 0, 1)])
    assert down.floor(catalog.values()) == Alg(Fraction(-384, 5))  # the straight, -76.8 mm
    # An arch standing alone waits for a ramp: the floor lies a ramp's rise under
    # its foot -- given a catalogue that has one.
    arch = build_chain([(span, 0, 1), (straight, 0, 1)])
    assert arch.floor() == 0
    assert arch.floor(catalog.values()) == Alg(Fraction(-288, 5))
    assert arch.floor([straight, span]) == 0
    # A ramp's open top takes an arch rising from it: that sets no lower floor.
    assert build_chain([(ramp, 0, 1)]).floor(catalog.values()) == 0
    # Every path counts, not only the connectors: a piece dipping 40 mm between
    # its level ends stands the layout on its dip, and a ramp that dips 20 mm
    # before it climbs to an arch's foot stands that much lower under the foot.
    dip = parse_piece({"id": "dip", "paths": [{"segments": [
        {"type": "ramp", "run": 128, "rise": -40}, {"type": "ramp", "run": 128, "rise": 40}]}]})
    assert build_chain([(straight, 0, 1), (dip, 0, 1)]).floor() == -40
    sagging = parse_piece({"id": "ramp", "port_kinds": ["track", "ramp_top"], "paths": [
        {"segments": [{"type": "ramp", "run": 100, "rise": -20},
                      {"type": "ramp", "run": 220, "rise": "388/5"}]}]})
    assert arch.floor([straight, span, sagging]) == Alg(Fraction(-388, 5))


def test_the_floor_takes_its_pieces_from_any_iterable(catalog):
    # A ramp's open top and a lone arch's open foot each look among the pieces for
    # a mate: pieces given as a generator serve both, as a list does.
    ramp, span = catalog["ramp"], catalog["span"]
    layout, _ = build_chain([(ramp, 0, 1)]).with_piece(span, Pose.make(x=1000))
    under_the_foot = Alg(Fraction(-288, 5))  # a ramp's rise below the arch's foot
    assert layout.floor(list(catalog.values())) == under_the_foot
    assert layout.floor(piece for piece in catalog.values()) == under_the_foot


def test_near_misses_pair_only_ends_that_could_join(catalog):
    # A piece's own two ends are never a gap to close, nor two road plates.
    straight, crossing = catalog["straight"], catalog["level_crossing"]
    single = build_chain([(straight, 0, 1)])
    assert single.gaps() == [] and single.gaps(limit=2) == []
    plates, _ = Layout().with_piece(crossing, ORIGIN)
    plates, second = plates.with_piece(crossing, ORIGIN.then(400, 0, 0, 0))
    plates, third = plates.with_piece(straight, ORIGIN.then(0, 400, 0, 0))
    pairs = {(a, b) for a, b, _gap in plates.gaps()}
    assert pairs and all({a[0], b[0]} != {0, second} and a[0] != b[0] for a, b in pairs)
    assert plates.gaps(limit=100) == plates.gaps()


def test_attach_rejects_occupied_end(catalog):
    curve = catalog["curve"]
    layout = build_chain([(curve, *LEFT), (curve, *LEFT)])
    with pytest.raises(ValueError, match="already connected"):
        layout.attach(curve, 0, (0, 1))  # (0,1) is already linked to piece 1


def test_join_rejects_non_meeting_ends(catalog):
    curve = catalog["curve"]
    layout = build_chain([(curve, *LEFT), (curve, *LEFT)])
    a, b = layout.connectable_ends()
    with pytest.raises(ValueError, match="do not meet"):
        layout.join(a, b)
    forced = layout.join(a, b, force=True)
    assert forced.is_closed


def test_even_a_forced_joint_cannot_link_an_end_to_itself(catalog):
    layout = build_chain([(catalog["straight"], 0, 1)])
    with pytest.raises(ValueError, match="itself"):
        layout.join((0, 0), (0, 0), force=True)
    assert not layout.links


def test_layout_copies_and_freezes_constructor_collections():
    chain = build_chain([(default_catalog()["straight"], 0, 1)] * 2)
    placements, links, stones = list(chain.placements), dict(chain.links), [[0, "stone_horn"]]
    layout = Layout(placements, links, stones)
    placements.clear()
    links.clear()
    stones[0][1] = "stone_stop"
    assert layout.placements == chain.placements
    assert layout.links == chain.links
    assert layout.accessories == ((0, "stone_horn"),)
    with pytest.raises(TypeError):
        layout.links[(0, 1)] = (1, 1)


def test_serialisation_round_trip_is_exact(catalog):
    curve, straight = catalog["curve"], catalog["straight"]
    layout = build_chain([(curve, *LEFT)] * 3 + [(straight, 0, 1)])
    data = layout_to_dict(layout)
    rebuilt = layout_from_dict(data, catalog)
    assert rebuilt == layout
    # Exactness survives JSON: the reloaded end pose still compares equal.
    end = layout.connectable_ends()[-1]
    assert rebuilt.pose_of(end) == layout.pose_of(end)


@pytest.mark.parametrize("links", [
    [[0, 1, 1, 0], [0, 1, 2, 0]],  # one end linked to two others: asymmetric
    [[0, 1, 1, 0], [2, 0, 1, 0]],  # the same, named from the other side
    [[0, 1, 1, 0], [1, 0, 0, 1]],  # the same joint listed twice
    [[1, 1, 1, 1]],                # an end linked to itself
])
def test_import_rejects_ends_linked_more_than_once(catalog, links):
    data = layout_to_dict(build_chain([(catalog["straight"], 0, 1)] * 3))
    data["links"] = links
    with pytest.raises(ValueError, match="linked twice"):
        layout_from_dict(data, catalog)


@pytest.mark.parametrize("links", [[[1, 1, 0, 0]], [[0, 0, 1, 1]]])
def test_import_rejects_a_link_onto_a_sealed_buffer_face(catalog, links):
    # The buffer's port 1 is its bumper: it never mates, whichever side names it.
    layout = build_chain([(catalog["straight"], 0, 1), (catalog["buffer"], 0, 1)])
    assert layout.is_sealed((1, 1))
    data = layout_to_dict(layout)
    data["links"] = [[0, 1, 1, 0], *links]
    with pytest.raises(ValueError, match="sealed faces cannot be linked"):
        layout_from_dict(data, catalog)
    data["links"] = [[0, 1, 1, 0]]
    assert layout_from_dict(data, catalog) == layout


@pytest.mark.parametrize("coefficient", [
    "1e5000", "1e999999999", "1/0", "0/0", "nan", "inf", "9" * 49,
    10**100, "1000000001", 0.5, True, None, {}, [],
])
def test_untrusted_coefficients_fail_before_layout_construction(coefficient):
    catalog = default_catalog()
    data = layout_to_dict(build_chain([(catalog["straight"], 0, 1)]))
    data["placements"][0]["frame"]["x"][0] = coefficient
    with pytest.raises(ValueError):
        check_layout_json(data)
    with pytest.raises(ValueError):
        layout_from_dict(data, catalog)


def test_exact_rationals_remain_supported():
    catalog = default_catalog()
    data = layout_to_dict(build_chain([(catalog["curve"], 0, 1)]))
    data["placements"][0]["frame"]["x"] = ["1/3", "-2/7", "3/11", "0"]
    assert layout_to_dict(layout_from_dict(data, catalog)) == data


def test_coefficient_arity_and_format_version_are_checked():
    data = layout_to_dict(Session().layout)
    data["format"] = "duplotrain-layout/99"
    with pytest.raises(ValueError, match="format"):
        check_layout_json(data)
    data = layout_to_dict(build_chain([(default_catalog()["straight"], 0, 1)]))
    data["placements"][0]["frame"]["x"] = ["0"] * 3
    with pytest.raises(ValueError, match="exactly 4"):
        check_layout_json(data)


def straights(count):
    straight = default_catalog()["straight"]
    return Layout(tuple(Placement(straight, Pose.make(x=128 * i)) for i in range(count)))


def test_exact_pose_index_agrees_with_pairwise_reference():
    catalog = default_catalog()
    layout = Layout()
    # Includes irrational coordinates, all headings, ramps, sealed buffer ends,
    # duplicate positions, different heights and an almost-but-not-exact match.
    for i in range(24):
        piece = catalog[("straight", "curve", "ramp", "buffer")[i % 4]]
        frame = Pose.make(x=(i % 3) * 128, y=(i % 2) * 128, z=i % 2, heading=i)
        layout, _ = layout.with_piece(piece, frame)
    for x, z in [(128, 0), (128, 0), (128, 1), (128 + Fraction(1, 10**20), 0)]:
        layout, _ = layout.with_piece(catalog["straight"], Pose.make(x=x, z=z))
    layout, _ = layout.with_piece(catalog["straight"], Pose.make())
    ends = layout.connectable_ends()
    expected = [(a, b) for i, a in enumerate(ends) for b in ends[i + 1:]
                if layout.pose_of(a).connects_to(layout.pose_of(b))]
    assert expected
    assert layout.matable_pairs() == expected
    a, b = expected[0]
    linked = layout.join(a, b)
    assert all(a not in pair and b not in pair for pair in linked.matable_pairs())


def test_pose_index_computes_each_endpoint_once(monkeypatch):
    layout = straights(128)
    calls = []
    original = Layout.pose_of

    def counted(self, end):
        calls.append(end)
        return original(self, end)

    monkeypatch.setattr(Layout, "pose_of", counted)
    pairs = layout.matable_pairs()
    assert len(pairs) == 127
    assert calls == layout.connectable_ends()
    assert Session(history=[layout]).state()["matable"] == [
        [list(a), list(b)] for a, b in pairs
    ]


def test_track_length_needs_no_congruence_origin_or_features(monkeypatch, catalog):
    # The exact average of points with unrelated denominators can run to tens of
    # thousands of digits, and a length needs neither that origin nor the feature
    # points it averages.
    import duplotrain._congruence as congruence

    union, calls = congruence._union, []

    def observed(layout, *, with_features=True):
        calls.append(with_features)
        return union(layout, with_features=with_features)

    monkeypatch.setattr(congruence, "_normalise", lambda layout: pytest.fail("origin computed"))
    monkeypatch.setattr(congruence, "_union", observed)
    circle = build_chain([(catalog["curve"], 0, 1)] * 12)
    assert circle.track_length() == pytest.approx(2 * math.pi * 256)
    assert calls == [False]


@pytest.mark.parametrize("seed", range(12))
def test_length_only_union_keeps_every_line_arc_and_segment(seed, catalog):
    import duplotrain._congruence as congruence

    rng = random.Random(seed)
    choices = [catalog[k] for k in ("straight", "curve", "switch", "ramp", "span")]
    pieces = [Placement(rng.choice(choices), Pose(
        Alg(rng.randrange(-3, 4) * 128), Alg(rng.randrange(-3, 4) * 128),
        Alg(rng.randrange(3) * 64), rng.randrange(24))) for _ in range(12)]
    layout = Layout(pieces + pieces[::2])  # exact duplicates must be unioned
    lines, circles, _isolated, opaque, _features = congruence._union(layout)
    assert congruence._union(layout, with_features=False) == (
        lines, circles, set(), opaque, set())
    lengths = [math.sqrt(float(sum(((y - x) * (y - x) for x, y in zip(a, b, strict=True)),
                                   Alg(0)))) for a, b in lines]
    lengths += [float(radius) * math.radians(DEGREES_PER_STEP * len(sectors))
                for (_centre, radius), sectors in circles.items()]
    lengths += [segment.length() for _start, _end, segment in opaque]
    assert layout.track_length() == math.fsum(lengths)


@pytest.mark.parametrize("pid", list(default_catalog()))
def test_total_length_includes_every_stock_route(pid):
    piece = default_catalog()[pid]
    layout, _ = Layout().with_piece(piece, ORIGIN)
    assert layout.track_length() == pytest.approx(sum(path.length() for path in piece.paths))


@pytest.mark.parametrize("kind", ["straight", "ramp", "arc"])
def test_length_unions_shared_paths_and_uneven_splits(kind):
    if kind == "arc":
        whole = [{"type": "arc", "radius": 128, "degrees": 90}]
        split = [{"type": "arc", "radius": 128, "degrees": d} for d in (15, 30, 45)]
        expected = 64 * math.pi
    elif kind == "ramp":
        whole = [{"type": "ramp", "run": 256, "rise": 28}]
        split = [{"type": "ramp", "run": run, "rise": rise}
                 for run, rise in ((67, "469/64"), (189, "1323/64"))]
        expected = math.hypot(256, 28)
    else:
        whole = [{"type": "straight", "run": "2559/10"}]
        split = [{"type": "straight", "run": run} for run in ("73/3", "6947/30")]
        expected = 255.9
    piece = parse_piece({"id": "duplicate", "paths": [
        {"segments": whole}, {"segments": split},
    ]})
    layout, _ = Layout().with_piece(piece, ORIGIN)
    for heading in range(24):
        for mirror in (False, True):
            moved = transform(layout, heading, mirror, dx=Alg(431, 0, 2))
            assert moved.track_length() == pytest.approx(expected)


def test_length_includes_both_arms_but_counts_a_shared_prefix_once():
    piece = parse_piece({"id": "branch", "paths": [
        {"segments": [{"type": "straight", "run": 64},
                      {"type": "arc", "radius": 128, "degrees": d}]}
        for d in (30, -30)
    ]})
    layout, _ = Layout().with_piece(piece, ORIGIN)
    assert layout.track_length() == pytest.approx(64 + 128 * math.pi / 3)


def test_length_unions_partial_overlaps_but_not_gaps_or_parallel_layers():
    first = track([{"type": "straight", "run": 100}])
    second = track([{"type": "straight", "run": 100}], start=Pose.make(60, 0, 0))
    gap = track([{"type": "straight", "run": 100}], start=Pose.make(101, 0, 0))
    raised = track([{"type": "straight", "run": 100}], start=Pose.make(0, 0, 1))
    assert Layout(first.placements + second.placements).track_length() == 160
    assert Layout(first.placements + gap.placements).track_length() == 200
    assert Layout(first.placements + raised.placements).track_length() == 200
    assert Layout(first.placements * 2).track_length() == 100
    assert Layout().track_length() == 0


@pytest.mark.parametrize("turn", [-720, -360, 360, 720])
def test_multi_turn_arc_length_counts_its_curve_once(turn):
    layout = built([Arc(Alg(128), turn)])  # beyond what a catalogue accepts
    assert layout.track_length() == pytest.approx(256 * math.pi)


def test_unknown_segment_uses_declared_length_not_its_endpoint_distance():
    class Measured(Straight):
        def length(self):
            return 177.0

    piece = default_catalog()["straight"]
    path = replace(piece.paths[0], segments=(Measured(Alg(128)),))
    custom = replace(piece, paths=(path,))
    assert build_chain([(custom, 0, 1)]).track_length() == 177.0


@pytest.mark.parametrize("columns", [20, 1])
def test_the_closest_gaps_come_first_without_measuring_every_pair(monkeypatch, catalog, columns):
    # A grid of loose crossings, or a single column of them, plus buffers whose
    # sealed faces must never be paired. Equal gaps keep end order.
    placements = [
        Placement(catalog["crossing"], Pose.make(400 * (i % columns), 400 * (i // columns)))
        for i in range(100)
    ]
    placements += [Placement(catalog["buffer"], Pose.make(-1000, 300 * i)) for i in range(4)]
    layout = Layout(tuple(placements))
    full = layout.gaps()
    assert not any(layout.is_sealed(end) for a, b, _gap in full for end in (a, b))
    measured = []
    original = Pose.distance_to
    monkeypatch.setattr(Pose, "distance_to",
                        lambda self, other: measured.append(1) or original(self, other))
    for limit in (1, 5, 12):
        assert layout.gaps(limit=limit) == full[:limit]
    assert len(measured) < len(full) // 20
    assert layout.gaps(limit=0) == [] and len(layout.gaps(limit=len(full) + 7)) == len(full)
