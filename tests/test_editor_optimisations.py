"""Presentation optimisations must not cache state or change sampled diagnostics."""

import gc
import http.client
import json
import random
import weakref
from dataclasses import replace

import pytest

from duplotrain.catalog import default_catalog
from duplotrain.collision import DEFAULT_CLEARANCE, CollisionField, bounds_of
from duplotrain.editor import Session, _drawing_lines, _drawing_size
from duplotrain.editor_tools import check_session
from duplotrain.geometry import Pose
from duplotrain.layout import Layout, Placement, build_chain
from tests.editor_support import load_adapter, running_server, unchanged


def reference_overlaps(layout):
    """The pre-index all-pairs check, including order and truncation semantics."""
    neighbours = {}
    for (a, _), (b, _) in layout.links.items():
        neighbours.setdefault(a, set()).add(b)
    fields, result = [], []
    open_ports = layout.open_ports()
    for i, placement in enumerate(layout):
        # Every cloud of the body against every cloud of each earlier one: its rows,
        # the discs at its ends that nothing is joined to and a road plate's corner fill.
        parts = [(list(points), half, bounds_of(list(points)))
                 for points, half in placement.body_clouds(8.0, open_ports[i])]
        arch = placement.piece.underpass
        for j, field in enumerate(fields):
            if j in neighbours.get(i, ()):
                continue
            if any(field.near(bounds, half, set()) and field.clashes(points, half, set(),
                                                                     underpass=arch)
                   for points, half, bounds in parts):
                result.append([j, i])
                if len(result) == 200:
                    return result, False
        field = CollisionField(clearance=DEFAULT_CLEARANCE)
        for points, half, _bounds in parts:
            field.add(i, points, half, underpass=arch)
        fields.append(field)
    return result, True


@pytest.mark.parametrize("seed", range(12))
def test_indexed_diagnostics_match_original_sampled_pairs(seed):
    rng = random.Random(seed)
    pieces = list(default_catalog().values())
    # Sparse early pieces ensure the check reaches the index activation threshold;
    # the final cluster includes contacts at varying heights and both wide pieces
    # and underpasses. Negative cells and non-lattice headings are intentional.
    placements = [Placement(pieces[i % len(pieces)], Pose.make(-900 * i, -700, heading=i % 24))
                  for i in range(130)]
    placements += [Placement(rng.choice(pieces), Pose.make(
        rng.randrange(-400, 401), rng.randrange(-400, 401),
        z=rng.choice([0, 40, 42, 57.6, 120, 160]), heading=rng.randrange(24),
    )) for _ in range(40)]
    layout = Layout(tuple(placements))
    report = check_session(Session(history=[layout]))
    assert (report["overlaps"], report["overlap_check_complete"]) == reference_overlaps(layout)


@pytest.mark.parametrize("heading", [1, 2, 3, 4, 5])
def test_the_index_shortlists_for_a_turned_plates_corners_too(heading):
    # A road plate's corner fill stands outside the box of its rows, by 17 mm on a plate
    # turned by 45 degrees: shortlisted by the rows' box alone, a piece whose samples begin
    # just beyond a cell of the index was never tested against the corner. One verdict
    # for a pair of poses, whatever the number and the order of the pieces.
    pieces = default_catalog()
    upright = Placement(pieces["straight"], Pose.make(x=256, y=0, heading=6))
    far = [Placement(pieces["straight"], Pose.make(-900 * i, -5000)) for i in range(1, 128)]
    verdicts = set()
    for x in range(50, 131):
        plate = Placement(pieces["level_crossing"], Pose.make(x=x, y=0, heading=heading))
        pair = check_session(Session(history=[Layout((upright, plate))]))["overlaps"]
        for layout, found in ((Layout((upright, *far, plate)), [[0, 128]]),
                              (Layout((plate, *far, upright)), [[0, 128]]),
                              (Layout((*far, upright, plate)), [[127, 128]])):
            report = check_session(Session(history=[layout]))
            assert report["overlaps"] == (found if pair else []), (heading, x)
            assert (report["overlaps"], True) == reference_overlaps(layout)
        verdicts.add(bool(pair))
    assert verdicts == {False, True}  # the sweep crosses from clear to overlapping


def test_the_index_keeps_a_stored_plates_corners_too():
    # With road plates alone in the index its reach is a plate's: two of them turned by
    # 45 degrees, corner in corner, meet through their corner fills only, which stand
    # outside both boxes of rows. Shifted across the index's cells, the pair is found
    # at every shift, as it is with the two alone.
    plate = default_catalog()["level_crossing"]
    far = [Placement(plate, Pose.make(-900 * i, -9000, heading=3)) for i in range(1, 128)]
    for shift in range(0, 256, 8):
        first = Placement(plate, Pose.make(x=0, y=shift, heading=3))
        second = Placement(plate, Pose.make(x=0, y=shift + 218, heading=3))
        assert check_session(Session(history=[Layout((first, second))]))["overlaps"] == [[0, 1]]
        for layout in (Layout((first, *far, second)), Layout((second, *far, first))):
            report = check_session(Session(history=[layout]))
            assert report["overlaps"] == [[0, 128]], shift
            assert (report["overlaps"], True) == reference_overlaps(layout)


SPREAD = [300 * i for i in range(128)]  # 128 straights in a row, 172 mm apart


@pytest.mark.parametrize("positions, found, complete", [
    ([], 0, True),
    ([0], 0, True),
    ([0] * 24, 200, False),  # 276 overlapping pairs: a report is at most 200
    (SPREAD[:127], 0, True),
    # From the 129th piece on, pairs come from the bounds index.
    (SPREAD + [0], 1, True),
    (SPREAD + SPREAD[::3], 43, True),
    (SPREAD + [0] * 60, 200, False),
], ids=["empty", "one", "stacked", "spread", "indexed-one", "indexed", "indexed-truncated"])
def test_diagnostics_small_and_indexed_paths_keep_report_and_truncation(positions, found,
                                                                        complete):
    piece = default_catalog()["straight"]
    layout = Layout(tuple(Placement(piece, Pose.make(x)) for x in positions))
    session = Session(history=[layout])
    before = unchanged(session)
    report = check_session(session)
    assert (report["overlaps"], report["overlap_check_complete"]) == reference_overlaps(layout)
    # A report cut at the limit is explicitly incomplete, never a clean bill.
    assert (len(report["overlaps"]), report["overlap_check_complete"]) == (found, complete)
    if len(positions) > 128:
        assert all(i >= 128 for _j, i in report["overlaps"])
    assert unchanged(session) == before


def test_diagnostic_neighbours_and_sample_cache_match(monkeypatch):
    cat = default_catalog()
    layout = build_chain([(cat["curve"], 0, 1)] * 24).join((0, 0), (23, 1))
    original = check_session(Session(history=[layout]))
    expected = reference_overlaps(layout)
    assert (original["overlaps"], original["overlap_check_complete"]) == expected
    # Warm the shared point-cloud cache, then prove the diagnostic path no longer
    # transforms/reshapes the same routes via the drawing helper.
    for placement in layout:
        assert placement.body_points(8.0) == tuple(
            point for line in placement.centrelines(8.0) for point in line
        )
    monkeypatch.setattr(Placement, "centrelines", lambda *_a, **_k: pytest.fail("resampled"))
    assert check_session(Session(history=[layout])) == original


@pytest.mark.parametrize("wide", [False, True])
def test_spatial_shortlist_is_sorted_distinct_conservative_and_non_binning(wide):
    field = CollisionField()
    for index in range(140):
        x = -500 * index
        points = [(x, 0.0, 0.0), (x + (1e8 if wide and index == 0 else 128), 0.0, 0.0)]
        field.add_deferred(index, points, (0.0, 0.0, 0.0), 80, bounds_of(points))
    # Duplicate placement IDs remain valid input to a collision field.
    field.add_deferred(139, [(-69500.0, 0.0, 0.0)], (0.0, 0.0, 0.0), 32,
                       (-69500.0, -69500.0, 0.0, 0.0, 0.0, 0.0))
    bounds = (-69560.0, -69400.0, -1.0, 1.0, -1.0, 1.0)
    ids = field.nearby_placements(bounds, 32)
    assert ids == sorted(set(ids)) and 139 in ids
    assert not field._grid
    assert all(cloud.deferred is not None for cloud in field._clouds)
    field.pop()
    assert 139 in field.nearby_placements(bounds, 32)
    field.pop()
    assert 139 not in field.nearby_placements(bounds, 32)


@pytest.mark.parametrize("pid", list(default_catalog()))
def test_drawing_cache_keeps_routes_values_and_public_mutability_isolation(pid):
    piece = default_catalog()[pid]
    placement = Placement(piece, Pose.make(-125.125, 301.75, z=57.6, heading=3))
    expected = {"width": piece.width, "lines": [
        [[round(x, 2), round(y, 2), round(z, 2)] for x, y, z in line]
        for line in placement.centrelines(10.0)
    ], **({"overhang": 16.0} if pid == "level_crossing" else {})}
    one, two = Session._drawing_json(placement), Session._drawing_json(placement)
    assert one == two == expected and one is not two
    one["lines"][0][0][0] = 1e99
    one["lines"].append([])
    one["width"] = 0
    assert Session._drawing_json(placement) == two == expected
    changed = Placement(replace(piece, width=piece.width + 1), placement.frame)
    assert Session._drawing_json(changed)["width"] == piece.width + 1


def test_presentation_caches_are_bounded_and_do_not_retain_sessions():
    _drawing_lines.cache_clear()
    _drawing_size.cache_clear()
    piece = default_catalog()["straight"]
    for index in range(2060):
        placement = Placement(piece, Pose.make(index * 10, 0))
        Session._drawing_json(placement)
        _drawing_size((placement,))
    assert _drawing_lines.cache_info().currsize == _drawing_lines.cache_info().maxsize == 2048
    assert _drawing_size.cache_info().currsize == _drawing_size.cache_info().maxsize == 32
    session = Session(history=[Layout((placement,))])
    session.state()
    ref = weakref.ref(session)
    del session
    gc.collect()
    assert ref() is None


def test_size_cache_is_geometry_only_and_state_fields_stay_live():
    cat = default_catalog()
    layout = build_chain([(cat["straight"], 0, 1)] * 2)
    assert _drawing_size(layout.placements) == layout.size()
    session = Session(history=[layout])
    original = session.state()
    session.set_inventory({"straight": 81})
    current = session.state()
    assert original["layout"] == current["layout"]
    assert current["inventory"]["owned"]["straight"] == 81
    assert current["revision"] != original["revision"]
    disconnected = Layout(layout.placements)
    session = Session(history=[disconnected])
    assert len(session.state()["open_ends"]) == 4
    assert _drawing_size(disconnected.placements) == layout.size()


def test_restore_checks_final_snapshot_once_and_rejection_is_atomic(monkeypatch):
    session = Session()
    snapshot = session.snapshot()
    check = session._check_snapshot
    calls = []

    def counted(data, **options):
        calls.append(options)
        check(data, **options)

    monkeypatch.setattr(session, "_check_snapshot", counted)
    session.restore(snapshot)
    # A restored layout is a new one: its check is not skipped.
    assert calls == [{"layout_checked": False}]
    before = unchanged(session)

    def reject(_snapshot, **_options):
        raise ValueError("too large")

    monkeypatch.setattr(session, "_check_snapshot", reject)
    with pytest.raises(ValueError, match="too large"):
        session.restore(snapshot)
    assert unchanged(session) == before


@pytest.mark.parametrize("path,body", [
    ("/api/state", {}), ("/api/missing", {}), ("/api/clear", {"revision": -1}),
    ("/api/attach", {"piece": "not a piece – 🚂", "entry": 0, "revision": 0}),
])
def test_worker_json_is_compact_but_keeps_strings_and_ascii_escaping(path, body):
    adapter = load_adapter()
    raw = adapter.dispatch(path, json.dumps(body))
    assert raw == json.dumps(json.loads(raw), separators=(",", ":"))
    assert raw.isascii()


def test_http_json_is_compact():
    with running_server(Session()) as server:
        for method, path in (("POST", "/api/state"), ("GET", "/missing")):
            connection = http.client.HTTPConnection("127.0.0.1", server.server_port, timeout=3)
            try:
                connection.request(method, path, "{}", {"Content-Type": "application/json"})
                response = connection.getresponse()
                raw = response.read().decode()
                assert raw == json.dumps(json.loads(raw), separators=(",", ":"))
            finally:
                connection.close()
