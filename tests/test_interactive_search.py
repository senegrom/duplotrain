"""Real suspended searches, safety boundaries and atomic editor publication."""
import gc
import inspect
import json
import weakref
from collections import Counter
from dataclasses import asdict, replace
from pathlib import Path

import pytest

from duplotrain import build_chain
from duplotrain.editor import RevisionConflictError, Session, dispatch_session
from duplotrain.editor_search import (
    MAX_JOB_SECONDS,
    MAX_RESULTS,
    SORTS,
    PairSearch,
    SearchJob,
    fits_space,
    published_page,
    search_options,
)
from duplotrain.geometry import Pose
from duplotrain.layout import Layout, Placement, layout_from_dict
from duplotrain.solver import (
    SearchLimits,
    Solution,
    SolverConfig,
    _solution_overlaps,
    solve,
    solve_steps,
)
from tests.editor_support import layout_key, load_adapter, post, running_server, unchanged


@pytest.fixture
def gap(catalog):
    path = Path(__file__).parent / "fixtures/bridge-gap.json"
    return layout_from_dict(json.loads(path.read_text()), catalog)


def half(catalog):
    return build_chain([(catalog["curve"], 0, 1)] * 6)


def settle(job):
    for _ in range(20000):
        if job.status != "running":
            return
        job.tick()
    pytest.fail("bounded interactive search did not yield a stopping status")


def call(session, action, **body):
    if action != "start" and "job_id" not in body and session._interactive_job is not None:
        body["job_id"] = session._interactive_job.id
    return dispatch_session(session, "/api/search/" + action,
                            {"revision": session.revision, **body})


def physical(layout, start):
    """Added pieces as built, each with its connector positions, whatever their order."""
    return frozenset(Counter((p.piece.id, frozenset(
        (round(float(q.x), 3), round(float(q.y), 3), round(float(q.z), 3), q.heading)
        for q in map(p.port_pose, range(len(p.piece.ports)))))
        for p in layout.placements[start:]).items())


def assert_plan(base, solution, stock):
    layout = solution.layout
    assert layout.placements[:len(base)] == base.placements
    assert all(layout.links[a] == b for a, b in base.links.items())
    assert layout.accessories == base.accessories
    assert not layout.joint_issues()
    assert not _solution_overlaps(layout, 0, 120.0, 8.0)
    assert all(n - base.piece_counts.get(pid, 0) <= stock.get(pid, 0)
               for pid, n in layout.piece_counts.items())


def test_bridge_more_resumes_exact_stack_and_retains_every_original(gap):
    session = Session(history=[gap], unlimited=True)
    before = session.snapshot()
    job = SearchJob(session, {"max_results": 8})
    try:
        settle(job)
        assert (len(job.solutions), job.nodes) == (8, 1878)
        first = [layout_key(s.layout) for s in job.solutions]
        for count, nodes in [(16, 1961), (32, 2101)]:
            job.more()
            settle(job)
            assert len(job.solutions) == count
            assert job.nodes == nodes  # total, NOT previous work plus a restarted search
            assert [layout_key(s.layout) for s in job.solutions[:len(first)]] == first
            first = [layout_key(s.layout) for s in job.solutions]
            assert len(set(first)) == count
            for solution in job.solutions:
                assert len(solution.layout) - len(gap) == 24
                assert_plan(gap, solution, session.remaining())
        assert session.snapshot() == before
        assert len(session.history) == 1
    finally:
        job.close()


@pytest.mark.parametrize("engine", ["lattice", "field"])
def test_core_generator_resumption_matches_uninterrupted_exhaustion(catalog, engine):
    base = half(catalog)
    cfg = SolverConfig(min_pieces=0, max_pieces=10, max_results=50, max_nodes=50000,
                       engine=engine)
    stock = {"curve": 6, "straight": 4}
    expected = solve(stock, catalog, cfg, base=base)
    limits = SearchLimits(max_nodes=3, max_results=1, max_pieces=2, quantum=1)
    generator = solve_steps(stock, catalog, cfg, base=base, limits=limits)
    kinds, emitted = set(), []
    try:
        for _ in range(100000):
            try:
                event = next(generator)
            except StopIteration as done:
                result = done.value
                break
            kinds.add(event["kind"])
            if event["kind"] == "node_limit":
                limits.max_nodes += 13
            elif event["kind"] == "piece_limit":
                limits.max_pieces += 2
            elif event["kind"] == "result_limit":
                limits.max_results += 1
            elif event["kind"] == "solution":
                emitted.append(layout_key(event["solution"].layout))
        else:
            pytest.fail("iterator did not exhaust the tiny inventory")
        assert {"solution", "progress", "node_limit", "piece_limit", "result_limit"} <= kinds
        assert len(set(emitted)) == len(emitted)
        assert [s.signature for s in result.solutions] == [s.signature for s in expected.solutions]
        a, b = asdict(result.stats), asdict(expected.stats)
        # Raising tiny budgets changes reverse-table construction effort, not
        # the accepted layouts or visited DFS nodes. Compare traversal counters.
        for key in ("duration_s", "completion_work", "completion_states"):
            a.pop(key)
            b.pop(key)
        assert a == b
    finally:
        generator.close()


@pytest.mark.parametrize("field,value", [("max_nodes", 0), ("quantum", True),
                                        ("max_pieces", -1), ("max_results", 2.5)])
def test_invalid_mutable_limits_reject_before_search(catalog, field, value):
    limits = SearchLimits()
    setattr(limits, field, value)
    iterator = solve_steps({"curve": 6}, catalog, base=half(catalog), limits=limits)
    with pytest.raises(ValueError):
        next(iterator)


def test_publication_pause_resume_and_apply_are_revision_bound_and_undoable(catalog):
    session = Session(history=[half(catalog)], inventory={"curve": 12, "straight": 4})
    before = session.snapshot()
    call(session, "start")
    job = session._interactive_job
    call(session, "pause")
    assert job.status == "paused"
    paused_nodes, paused_solutions = job.nodes, len(job.solutions)
    call(session, "tick")
    assert (job.nodes, len(job.solutions)) == (paused_nodes, paused_solutions)
    call(session, "resume")
    settle(job)
    stopped = job.status
    for action in ("pause", "resume"):  # a stopped search neither pauses nor resumes
        assert call(session, action)["status"] == stopped
    old_revision = session.revision
    result = call(session, "publish")
    assert session.revision == old_revision + 1
    assert job.revision == session.revision
    assert session._interactive_job is job
    assert session.snapshot() == before and len(session.history) == 1
    assert result["search_job"]["candidates"]
    with pytest.raises(RevisionConflictError):
        call(session, "tick", revision=old_revision)
    session.apply_candidate(0)
    assert session._interactive_job is None and job.status == "discarded"
    assert session.layout.is_closed
    session.undo()
    assert session.snapshot() == before
    session.redo()
    assert session.layout.is_closed


@pytest.mark.parametrize("action", ["tick", "pause", "resume", "continue", "publish", "page"])
def test_wrong_job_identity_never_reuses_new_problem(catalog, action):
    session = Session(history=[half(catalog)])
    old = call(session, "start")["job_id"]
    call(session, "start")
    current = session._interactive_job
    with pytest.raises(ValueError, match="no longer active"):
        call(session, action, job_id=old)
    assert session._interactive_job is current


@pytest.mark.parametrize("body", [
    {"max_results": 51}, {"max_pieces": True}, {"slop": float("nan")},
    {"all_gaps": "yes"}, {"options": {"exclude": ["does-not-exist"]}},
    {"options": {"room": [0, 0, 0, 1]}}, {"options": {"sort": "shortest-guaranteed"}},
    {"page": -1}, {"sort": "bad"}, {"harder": "yes"},
])
def test_invalid_new_request_cannot_discard_existing_job(catalog, body):
    session = Session(history=[half(catalog)])
    call(session, "start")
    old, snapshot, revision = session._interactive_job, session.snapshot(), session.revision
    with pytest.raises(ValueError):
        call(session, "start", **body)
    assert session._interactive_job is old and old.status == "running"
    assert session.snapshot() == snapshot and session.revision == revision
    old.close()


def test_failed_tick_releases_job_and_preserves_confirmed_content(catalog, monkeypatch):
    session = Session(history=[half(catalog)])
    call(session, "start")
    old, before = session._interactive_job, unchanged(session)

    def fail():
        raise ValueError("candidate audit error")

    # A failure inside the search, not in the route around it.
    monkeypatch.setattr(old.pool, "step", fail)
    with pytest.raises(ValueError, match="audit error"):
        call(session, "tick")
    assert session._interactive_job is None
    assert old.status == "discarded" and not old.pool.cursors
    assert unchanged(session) == before


def test_an_edit_moves_the_session_on_before_it_releases_the_search(catalog, monkeypatch):
    # Whatever releasing the search does, the edit is committed at a new revision:
    # neither a request made before it nor a suggestion published for the layout
    # it changed can still apply.
    session = Session(history=[half(catalog)], inventory={"curve": 12})
    call(session, "start", max_results=1)
    job = session._interactive_job
    settle(job)
    assert call(session, "publish")["search_job"]["candidates"]
    revision, release = session.revision, job.close

    def fail():
        raise RuntimeError("release error")

    monkeypatch.setattr(job, "close", fail)
    try:
        with pytest.raises(RuntimeError, match="release error"):
            session.attach("curve", 0, [5, 1])
        assert session.revision == revision + 1
        assert len(session.history) == 2 and len(session.layout) == 7
        assert session._interactive_job is None
        assert not session.candidates and session._candidate_revision is None
        with pytest.raises(RevisionConflictError):
            dispatch_session(session, "/api/undo", {"revision": revision})
        with pytest.raises(ValueError, match="stale"):
            session.apply_candidate(0)
    finally:
        release()


def test_expiry_releases_only_retained_search(catalog):
    session = Session(history=[half(catalog)])
    call(session, "start")
    old, before = session._interactive_job, session.snapshot()
    old.last_touch -= MAX_JOB_SECONDS + 1
    with pytest.raises(ValueError, match="Search expired after 20 minutes of inactivity"):
        call(session, "page")
    assert session._interactive_job is None and old.status == "discarded"
    assert session.snapshot() == before


@pytest.mark.parametrize("kind,actions", [
    ("search", ["pause", "resume", "tick", "page", "continue", "pause"]),
    ("routes", ["pause", "resume", "tick", "pause"]),
])
def test_every_request_keeps_its_job_alive(catalog, kind, actions):
    # Each request comes three quarters of the inactivity window after the last.
    session = Session(history=[half(catalog)])
    body = {"revision": session.revision}
    body["job_id"] = dispatch_session(session, f"/api/{kind}/start", body)["job_id"]
    job = session._interactive_job
    for action in actions:
        job.last_touch -= MAX_JOB_SECONDS * 3 / 4
        dispatch_session(session, f"/api/{kind}/{action}", body)
    assert session._interactive_job is job
    job.close()


@pytest.mark.parametrize("gone", ["train analysis", "expiry", "expired Find more",
                                  "failed tick"])
def test_published_suggestions_stay_paged_and_ranked_after_their_search_is_gone(catalog,
                                                                                 monkeypatch,
                                                                                 gone):
    # A train analysis replaces the search, inactivity expires it and a failed tick
    # ends it; what it published stays with the session until the next edit. Every
    # ranking pages it as the search did, and a later page's index applies its
    # exact layout. The page that finds the search expired is answered like any
    # later one; Find more, which needs the search, is refused.
    session = Session(history=[half(catalog)],
                      inventory={"curve": 14, "straight": 6, "switch": 2, "ramp": 2})
    call(session, "start", max_results=16, options={"exclude": ["span"]})
    job = session._interactive_job
    settle(job)
    published = call(session, "publish")
    assert "candidates" not in published and published["search_job"]["found"] == 16
    shown = {(goal, page): call(session, "page", sort=goal, page=page)
             for goal in SORTS for page in (0, 1)}
    before = unchanged(session)
    if gone == "train analysis":
        dispatch_session(session, "/api/routes/start", {"revision": session.revision})
    elif gone.startswith("expir"):
        job.last_touch -= MAX_JOB_SECONDS + 1
        if gone == "expired Find more":
            with pytest.raises(ValueError, match="Search expired after 20 minutes"):
                call(session, "continue")
    else:
        call(session, "continue")  # Find more, whose next tick fails

        def fail():
            raise RuntimeError("worker failed")

        monkeypatch.setattr(job, "tick", fail)
        with pytest.raises(RuntimeError, match="worker failed"):
            call(session, "tick")
    for (goal, page), pages in shown.items():
        reply = call(session, "page", job_id=job.id, sort=goal, page=page)
        assert job.status == "discarded" and not job.solutions
        assert pages["sort"] == reply["sort"] == goal
        assert reply["status"] == "published" and reply["found"] == 16
        assert reply["revision"] == session.revision and reply["page"] == page
        assert reply["candidates"] == pages["candidates"]
    assert session._interactive_job is None or gone == "train analysis"
    assert unchanged(session) == before
    later = reply["candidates"][-1]["index"]  # the last card of the second page
    chosen = session.candidates[later].layout
    session.apply_candidate(later)
    assert session.layout == chosen
    with pytest.raises(ValueError, match="no longer active"):
        call(session, "page", job_id=job.id)  # the edit withdrew them


def test_a_new_search_withdraws_the_pages_and_only_its_own_id_reaches_it(catalog):
    session = Session(history=[half(catalog)], inventory={"curve": 14, "straight": 6})
    call(session, "start", max_results=8)
    first = session._interactive_job
    settle(first)
    call(session, "publish")
    call(session, "start", max_results=8)  # withdraws what the first search published
    with pytest.raises(ValueError, match="no longer active"):
        call(session, "page", job_id=first.id)
    assert "search_job" not in session.state()
    second = session._interactive_job
    settle(second)
    call(session, "publish", sort="pieces")
    # While the engine holds a search, only its own ID reaches it. Any other request
    # for a page (a reloaded tab's, another tab's) is answered from what the search
    # published, as a state names it, and leaves the search as it is.
    own = call(session, "page", job_id=second.id)
    assert own["job_id"] == second.id and own["sort"] == "pieces"
    for other in ({"job_id": first.id}, {"job_id": None}, {}):
        told = dispatch_session(session, "/api/search/page",
                                {"revision": session.revision, "page": 0, **other})
        assert told == session.state()["search_job"]
        assert told["status"] == "published" and told["sort"] == "discovery"
        assert "job_id" not in told and told["found"] == len(second.solutions) > 0
        assert second.options["sort"] == "pieces" and second.status == own["status"]
        with pytest.raises(ValueError, match="no longer active"):
            dispatch_session(session, "/api/search/continue",
                             {"revision": session.revision, **other})


def test_abandoned_search_is_collectable_without_cyclic_gc(gap):
    enabled = gc.isenabled()
    gc.disable()
    try:
        session = Session(history=[gap], unlimited=True)
        call(session, "start")
        job = session._interactive_job
        settle(job)
        refs = [weakref.ref(job), weakref.ref(job.pool), weakref.ref(job.pool.arc_session)]
        session.set_unlimited(False)  # an edit releases the job
        del job
        assert all(ref() is None for ref in refs)
    finally:
        if enabled:
            gc.enable()


@pytest.mark.parametrize("host", ["adapter", "http"])
def test_interactive_routes_share_transport_revision_guards(catalog, host):
    session = Session(history=[half(catalog)], inventory={"curve": 12})
    before = session.snapshot()
    def exercise(request):
        start = request("start", {"revision": session.revision})
        body = {"revision": session.revision, "job_id": start["job_id"]}
        for _ in range(200):
            response = request("tick", body)
            if response["status"] != "running":
                break
        assert response["found"] >= 1 and session.snapshot() == before
        published = request("publish", body)
        assert published["revision"] == body["revision"] + 1
        stale = request("tick", body, stale=True)
        assert "error" in stale or "__error" in stale
    if host == "adapter":
        adapter = load_adapter(session)
        exercise(lambda action, body, **_: json.loads(adapter.dispatch(
            "/api/search/" + action, json.dumps(body))))
    else:
        with running_server(session) as server:
            def request(action, body, stale=False):
                code, result = post(server, "/api/search/" + action, body)
                assert code == (409 if stale else 200), result
                return result
            exercise(request)


def test_empty_stock_touching_ends_join_without_spinning_on_find_more(catalog):
    base = build_chain([(catalog["curve"], 0, 1)] * 12)
    session = Session(history=[base], inventory={"curve": 12})
    job = SearchJob(session, {})
    assert len(job.solutions) == 1 and job.status == "direct_join"
    assert job.stage == "direct join"
    job.more()
    job.more(harder=True)
    job.tick()
    assert job.status == "direct_join" and not job.response(session, {})["resumable"]
    assert_plan(base, job.solutions[0], session.remaining())
    job.close()


def test_two_gap_repair_debits_stock_and_is_one_atomic_plan(catalog):
    ring = build_chain([(catalog["curve"], 0, 1)] * 12).join((0, 0), (11, 1))
    session = Session(history=[ring], inventory={"curve": 12})
    session.remove_piece(7)
    session.remove_piece(2)
    base, before = session.layout, session.snapshot()
    history = len(session.history)
    call(session, "start", all_gaps=True, max_pieces=2, max_results=1)
    job = session._interactive_job
    settle(job)
    assert len(job.solutions) == 1
    assert len(job.solutions[0].layout) == 12
    assert not job.solutions[0].layout.connectable_ends()
    assert_plan(base, job.solutions[0], session.remaining())
    assert session.snapshot() == before and len(session.history) == history
    call(session, "publish")
    session.apply_candidate(0)
    assert len(session.history) == history + 1
    session.undo()
    assert session.snapshot() == before


def test_multi_gap_short_stock_does_not_publish_partial_plan(catalog):
    ring = build_chain([(catalog["curve"], 0, 1)] * 12).join((0, 0), (11, 1))
    session = Session(history=[ring], inventory={"curve": 11})
    session.remove_piece(7)
    session.remove_piece(2)
    before = session.snapshot()
    job = SearchJob(session, {"all_gaps": True, "max_pieces": 2, "max_results": 1})
    settle(job)
    assert not job.solutions and job.status == "bounded_complete"
    assert session.snapshot() == before
    job.close()


def test_close_all_gaps_searches_each_pair_with_the_stock_left_by_the_last(catalog,
                                                                          monkeypatch):
    import duplotrain.editor_search as module

    seen = []

    class Spy(module.PairSearch):
        def __init__(self, base, pieces, stock, *args):
            seen.append(stock.get("curve"))
            super().__init__(base, pieces, stock, *args)

    monkeypatch.setattr(module, "PairSearch", Spy)
    ring = build_chain([(catalog["curve"], 0, 1)] * 12).join((0, 0), (11, 1))
    session = Session(history=[ring], inventory={"curve": 12})
    session.remove_piece(7)
    session.remove_piece(2)
    job = SearchJob(session, {"all_gaps": True, "max_pieces": 2, "max_results": 1})
    settle(job)
    assert job.solutions
    # The second gap is searched with one curve: the first gap's closure took one.
    assert seen[:2] == [2, 1]
    job.close()


def test_close_all_gaps_gives_each_pair_the_jobs_search_effort(catalog, monkeypatch):
    import duplotrain.editor_search as module

    efforts = []

    class Spy(module.PairSearch):
        def __init__(self, base, pieces, stock, grow, close, depth, effort, *args):
            efforts.append(effort)
            super().__init__(base, pieces, stock, grow, close, depth, effort, *args)

    monkeypatch.setattr(module, "PairSearch", Spy)
    ring = build_chain([(catalog["curve"], 0, 1)] * 12).join((0, 0), (11, 1))
    session = Session(history=[ring], inventory={"curve": 12})
    session.remove_piece(7)
    session.remove_piece(2)
    job = SearchJob(session, {"all_gaps": True, "max_pieces": 2})
    settle(job)
    job.more(harder=True)
    settle(job)
    assert efforts[0] == 1 and efforts[-1] == 2 and job.effort == 2
    job.close()


def test_close_all_gaps_offers_each_plan_once(catalog):
    # An oval missing two pairs of straights. The same closing pieces found from
    # the other end of a gap have other frames, and took three of eight places.
    curve, straight = (catalog["curve"], 0, 1), (catalog["straight"], 0, 1)
    session = Session(history=[build_chain(([curve] * 6 + [straight] * 3) * 2)])
    for index in (17, 16, 8, 7):
        session.remove_piece(index)
    base = session.layout
    job = SearchJob(session, {"all_gaps": True, "max_pieces": 14})
    assert job.stage == "close all: 4 open ends left"
    settle(job)
    assert len(job.solutions) == 8
    assert len({physical(s.layout, len(base)) for s in job.solutions}) == 8
    for solution in job.solutions:
        assert_plan(base, solution, session.remaining())
    job.close()


def test_the_same_track_found_from_either_end_is_offered_once(catalog):
    # Both ends of a gap search. Frame identity alone let the second direction
    # repeat the first: 50 alternatives of which only 31 differed.
    right, straight = (catalog["curve"], 1, 0), (catalog["straight"], 0, 1)
    base = build_chain([right, straight, right, straight, straight])
    session = Session(history=[base])
    response = call(session, "start", max_pieces=20)
    while True:
        while response["status"] == "running":
            response = call(session, "tick")
        if response["status"] != "results_ready" or response["found"] >= 50:
            break
        response = call(session, "continue")
    solutions = session._interactive_job.solutions
    assert len(solutions) == 50
    assert len({physical(s.layout, len(base)) for s in solutions}) == 50


def test_a_new_search_withdraws_the_suggestions_the_last_one_published(catalog):
    session = Session(history=[half(catalog)], unlimited=True)
    call(session, "start", max_results=2)
    settle(session._interactive_job)
    call(session, "publish")
    revision = session.revision
    # The next job's previews carry the same revision as that published list.
    call(session, "start", max_results=2, options={"sort": "footprint"})
    job = session._interactive_job
    settle(job)
    assert job.response(session, {})["candidates"][0]["revision"] == revision
    with pytest.raises(ValueError, match="stale"):
        session.apply_candidate(0)
    assert "search_job" not in session.state()
    call(session, "publish")
    chosen = job.solutions[0].layout
    session.apply_candidate(0)
    assert session.layout == chosen


def test_candidates_check_only_their_added_track_against_the_room(catalog, monkeypatch):
    import duplotrain.editor_search as module

    checked, real = [], module.fits_space

    def spy(placements, options):
        checked.append(len(placements))
        return real(placements, options)

    monkeypatch.setattr(module, "fits_space", spy)
    arc = build_chain([(catalog["curve"], 0, 1)] * 11)  # one curve short of a circle
    session = Session(history=[arc], unlimited=True)
    job = SearchJob(session, {"max_pieces": 2,
                              "options": {"keep_out": [[5000, 5000, 6000, 6000]]}})
    settle(job)
    assert job.solutions
    # The existing track is checked once, when the search starts.
    assert checked[0] == 11 and checked[1:] and max(checked[1:]) <= 2
    job.close()


@pytest.mark.parametrize("value", [[], [0, 0, 1], [0, 0, 0, 1], [0, 0, float("inf"), 1],
                                   [True, 0, 3, 4], [0, 0, 1e8, 2]])
def test_room_input_rejects_invalid_rectangles(catalog, value):
    with pytest.raises(ValueError):
        search_options({"room": value}, catalog)


def test_a_search_takes_at_most_32_keep_out_rectangles(catalog):
    square = [0, 0, 10, 10]
    assert len(search_options({"keep_out": [square] * 32}, catalog)["keep_out"]) == 32
    with pytest.raises(ValueError, match="at most 32 keep-out rectangles"):
        search_options({"keep_out": [square] * 33}, catalog)
    session = Session(history=[half(catalog)])
    with pytest.raises(ValueError, match="at most 32"):
        call(session, "start", options={"keep_out": [square] * 33})
    assert session._interactive_job is None
    # A null list, like a null room, restricts nothing; another value is no list.
    assert search_options({"keep_out": None}, catalog)["keep_out"] == []
    with pytest.raises(ValueError, match="must be a list"):
        search_options({"keep_out": "none"}, catalog)


def test_finding_more_stops_at_the_fifty_result_cap(catalog):
    session = Session(history=[half(catalog)])
    job = SearchJob(session, {})
    try:
        job.solutions = [Solution(half(catalog), (), 0.0, True, 2, ())] * MAX_RESULTS
        job.status = "results_ready"
        assert not job.response(session, {})["resumable"]  # the cap leaves no room
        for harder in (False, True):
            job.more(harder=harder)
            assert job.status == "result_cap"
            response = job.response(session, {})
            # A harder search would have no room to report: neither is offered.
            assert not response["resumable"] and not response["can_harden"]
        assert job.depth == 26 and job.effort == 1  # no deeper search was started
    finally:
        job.close()


def test_room_and_keepout_include_width_overhang_and_all_heights(catalog):
    straight = Layout((Placement(catalog["straight"], Pose.make()),))
    pad = catalog["straight"].width / 2
    permissive = search_options({"room": [-100, -100, 300, 100]}, catalog)
    assert fits_space(straight, permissive)
    assert not fits_space(straight, search_options({"room": [-100, -pad, 300, pad]}, catalog))
    crossing = search_options({"keep_out": [[30, -1, 40, 1]]}, catalog)
    assert not fits_space(straight, crossing)
    elevated = Layout((Placement(catalog["straight"], Pose.make(z=1000)),))
    assert not fits_space(elevated, crossing)  # floor-to-ceiling, not underpass restrictions
    assert fits_space(straight, search_options({"keep_out": [[900, 900, 950, 950]]}, catalog))
    plate = replace(catalog["straight"], id="test-overhang", end_overhang=120)
    assert not fits_space(Layout((Placement(plate, Pose.make()),)), permissive)


def test_exclusions_do_not_change_owned_inventory_and_ranked_pages_keep_identity(catalog):
    session = Session(history=[half(catalog)], unlimited=True)
    before = session.snapshot()
    job = SearchJob(session, {"options": {"exclude": ["switch", "ramp", "span"],
                                          "sort": "pieces"}, "max_results": 16})
    settle(job)
    assert len(job.solutions) == 16
    for candidate in job.solutions:
        assert all(p.piece.id not in {"switch", "ramp", "span"}
                   for p in candidate.layout.placements[len(session.layout):])
    response = job.response(session, {"page": 1})
    assert len(response["candidates"]) == 8
    assert session.snapshot() == before
    ranked = [len(sol.layout) for _, sol in job.ordered()]
    assert ranked == sorted(ranked)
    job.close()


RANKINGS = [
    ("discovery", [1, 2, 3, 4, 0]),
    ("pieces", [2, 3, 4, 1, 0]),     # 1, 1, 2 and 3 added pieces
    ("footprint", [3, 1, 2, 4, 0]),  # 448x64, 512x64, 272x125 and 377x176 mm
    ("scarce", [4, 1, 3, 2, 0]),     # 2/20, 3/19, 1/2 and 1/1 of the stock left
    ("junctions", [1, 3, 4, 2, 0]),  # only candidate 2 adds a switch
    ("bridges", [1, 2, 4, 3, 0]),    # only candidate 3 adds a bridge piece
]


@pytest.mark.parametrize("goal, order", RANKINGS, ids=[goal for goal, _ in RANKINGS])
def test_each_sort_ranks_exact_candidates_by_its_own_cost_then_discovery(catalog, goal, order):
    # SearchJob.ordered: exact candidates first, then the goal's cost, then the
    # order found. The forced fit (0) is cheapest by every cost, yet stays last.
    straight = (catalog["straight"], 0, 1)
    session = Session(history=[build_chain([straight])],
                      inventory={"straight": 20, "curve": 20, "switch": 1, "ramp": 2})
    job = SearchJob(session, {})

    def candidate(*added, exact=True):
        layout = build_chain([straight, *added])
        return Solution(layout, (), 0.0 if exact else 2.0, exact,
                        len(layout.connectable_ends()), ())

    curve = (catalog["curve"], 0, 1)
    try:
        job.solutions = [
            candidate(curve, exact=False),
            candidate(straight, straight, straight),
            candidate((catalog["switch"], 0, 1)),
            candidate((catalog["ramp"], 0, 1)),
            candidate(curve, curve),
        ]
        assert [index for index, _ in job.ordered()] == [1, 2, 3, 4, 0]  # discovery
        response = job.response(session, {"sort": goal})
        assert job.options["sort"] == goal == response["sort"]
        assert [item["index"] for item in response["candidates"]] == order
        assert [index for index, _ in job.ordered()] == order
        # Published, they rank alike from the session's own layout and stock.
        session.candidates, session._candidate_revision = list(job.solutions), session.revision
        published = published_page(session, {"sort": goal})
        assert [item["index"] for item in published["candidates"]] == order
    finally:
        job.close()


def test_close_all_gaps_refuses_track_that_already_overlaps_itself(catalog):
    # Two full turns of curves lie on top of each other: no plan can be overlap-free.
    spiral = build_chain([(catalog["curve"], 0, 1)] * 24)
    session = Session(history=[spiral], inventory={"curve": 30})
    with pytest.raises(ValueError, match="overlaps itself"):
        call(session, "start", all_gaps=True)


def test_close_all_gaps_joins_ends_that_already_meet(catalog):
    # A ring closed by hand but never joined, one curve missing elsewhere: the two
    # curves that meet only touch, as joined neighbours do.
    ring = build_chain([(catalog["curve"], 0, 1)] * 12).remove(6)
    session = Session(history=[ring], inventory={"curve": 12})
    job = SearchJob(session, {"all_gaps": True, "max_pieces": 2})
    try:
        settle(job)
        assert [len(s.layout) - len(ring) for s in job.solutions] == [1]
        assert all(s.layout.is_closed and not s.layout.joint_issues() for s in job.solutions)
    finally:
        job.close()


def test_close_all_gaps_keeps_the_forced_fits_already_in_the_track(catalog):
    # Two half circles 5 mm apart, forced together at both joints, one curve
    # missing: Close the loop leaves the track's own forced fits be, and so does
    # Close all gaps.
    curve = (catalog["curve"], 0, 1)
    first = build_chain([curve] * 6)
    second = build_chain([curve] * 6, start=first.pose_of((5, 1)).then(3, 4, 0, 0))
    ring = Layout(first.placements + second.placements, {
        **first.links, **{(i + 6, p): (j + 6, q) for (i, p), (j, q) in second.links.items()}})
    base = ring.join((5, 1), (6, 0), force=True).join((11, 1), (0, 0), force=True).remove(2)
    assert [issue["problems"] for issue in base.joint_issues()] == [["planar gap"]] * 2
    session = Session(history=[base], inventory={"curve": 12})
    job = SearchJob(session, {"all_gaps": True, "max_pieces": 2})
    try:
        settle(job)
        assert [len(s.layout) - len(base) for s in job.solutions] == [1]
        assert job.solutions[0].layout.joint_issues() == base.joint_issues()
    finally:
        job.close()


def test_harder_retains_existing_exact_dfs_objects_and_lifts_depth(catalog):
    base = half(catalog)
    pool = PairSearch(base, catalog, {"curve": 20, "straight": 4}, (5, 1), (0, 0),
                      2, 1, 0, False, search_options({}, catalog))
    objects = [c.iterator for c in pool.cursors]
    for _ in range(10000):
        event = pool.step()
        if event["kind"] == "limited":
            break
    assert event["kind"] == "limited"
    before = pool.nodes
    pool.harder()
    pool.harder()
    assert objects == [c.iterator for c in pool.cursors]
    assert pool.nodes == before and pool.depth == 8
    assert all(c.limits.max_pieces == max(1, 8 - c.overhead) for c in pool.cursors)
    # The resumed searches themselves, not only regenerated templates, reach deeper.
    for _ in range(10000):
        event = pool.step()
        if event["kind"] == "solution" and event["stage"] != "templates":
            break
    assert event["kind"] == "solution" and event["stage"] != "templates"
    pool.close()


def test_response_constraints_are_copied_and_cannot_change_the_saved_problem(catalog):
    session = Session(history=[half(catalog)])
    job = SearchJob(session, {"options": {"room": [-2000, -2000, 2000, 2000],
                                          "keep_out": [[3000, 3000, 4000, 4000]]}})
    try:
        response = job.response(session, {})
        response["options"]["room"][0] = 100000
        response["options"]["keep_out"][0][0] = -100000
        assert job.options["room"][0] == -2000
        assert job.options["keep_out"][0][0] == 3000
    finally:
        job.close()


def test_multi_gap_backtracks_after_an_early_valid_plan_consumes_scarce_stock(catalog,
                                                                            monkeypatch):
    # First half-circle closes with zero or two straights. The second needs all
    # four available straights. Deliberately emit the longer *real exact* first
    # alternative to exercise backtracking rather than just the greedy success.
    import duplotrain.editor_search as module

    a = half(catalog)
    b = build_chain([(catalog["straight"], 0, 1)] * 4 + [(catalog["curve"], 0, 1)] * 6)
    offset = len(a)
    placements = a.placements + tuple(Placement(p.piece, Pose(
        p.frame.x + 5000, p.frame.y, p.frame.z, p.frame.heading)) for p in b)
    links = {**a.links, **{(i + offset, ip): (j + offset, jp)
                           for (i, ip), (j, jp) in b.links.items()}}
    base = Layout(placements, links)
    session = Session(history=[base], inventory={"curve": 24, "straight": 8})
    observed = []

    class ReorderedPair(PairSearch):
        def __init__(self, *args, **kw):
            super().__init__(*args, **kw)
            self.pending = None
            self.reordered = False
            self.primary = len(self.base) == len(base) and max(self.grow[0], self.close_end[0]) < 6

        def step(self):
            if self.primary and self.reordered and self.pending is not None:
                first, self.pending = self.pending, None
                observed.append(len(first["solution"].layout) - len(self.base))
                return first
            event = super().step()
            if self.primary and not self.reordered and event["kind"] == "solution":
                if self.pending is None:
                    self.pending = event
                    return {"kind": "progress"}
                self.reordered = True
                observed.append(len(event["solution"].layout) - len(self.base))
            return event

    monkeypatch.setattr(module, "PairSearch", ReorderedPair)
    job = SearchJob(session, {"all_gaps": True, "max_pieces": 16, "max_results": 1})
    try:
        settle(job)
        assert observed[:2] == [8, 6]
        assert len(job.solutions) == 1
        assert_plan(base, job.solutions[0], session.remaining())
        assert job.solutions[0].layout.is_closed
        assert len(job.solutions[0].layout) - len(base) == 16
    finally:
        job.close()


def test_interactive_exhaustion_uses_the_raised_result_limit_not_initial_config(catalog):
    base = half(catalog)
    stock = {"curve": 6, "straight": 2}
    cfg = SolverConfig(min_pieces=0, max_pieces=8, max_results=1, max_nodes=50000)
    limits = SearchLimits(max_nodes=50000, max_results=50, max_pieces=8)
    iterator = solve_steps(stock, catalog, cfg, base=base, limits=limits)
    try:
        while True:
            event = next(iterator)
            assert event["kind"] not in ("node_limit", "piece_limit", "result_limit")
    except StopIteration as done:
        result = done.value
    finally:
        iterator.close()
    assert result.stats.complete
    assert len(result.solutions) > 1
    expected = solve(stock, catalog, replace(cfg, max_results=50), base=base)
    assert result.solutions == expected.solutions


@pytest.mark.parametrize("slop, count", [(4.9, 0), (5.0, 3)])
def test_interactive_forced_fit_preserves_exactness_and_joint_budget(catalog, slop, count):
    from benchmarks.completion import cases

    case = next(c for c in cases(catalog) if c.name == "offset_circle_slop_5")
    owned = {pid: n + case.base.piece_counts.get(pid, 0) for pid, n in case.inventory.items()}
    session = Session(history=[case.base], inventory=owned)
    ends = case.ends or {}
    job = SearchJob(session, {"slop": slop, "max_pieces": 20,
                             "grow": ends.get("grow_from"), "close": ends.get("close_onto")})
    try:
        settle(job)
        assert len(job.solutions) == count
        for solution in job.solutions:
            assert not solution.exact and solution.gap == pytest.approx(5)
            assert solution.layout.placements[:len(case.base)] == case.base.placements
            assert not _solution_overlaps(solution.layout, len(case.base), 120, 8)
    finally:
        job.close()


@pytest.mark.parametrize("chain, inventory, rise", [
    (["straight", "ramp", "span"],
     {"straight": 3, "ramp": 1, "span": 1, "curve": 12}, 77),
    # A further ramp after an arch climbs higher still: a sky-high end.
    (["ramp", "span", "ramp", "span"],
     {"ramp": 2, "span": 2, "curve": 12, "straight": 8}, 154),
    # Spare ramps lift nothing: a ramp's top takes only an arch's foot, and no
    # arch is left.
    (["straight", "ramp", "span"],
     {"straight": 3, "ramp": 3, "span": 1, "curve": 12}, 77),
])
def test_ends_at_different_heights_explain_the_proof_instead_of_searching(catalog, chain,
                                                                          inventory, rise):
    # No ramp left can come down: nothing to search.
    up = build_chain([(catalog[pid], 0, 1) for pid in chain])
    session = Session(history=[up], inventory=inventory)
    state = call(session, "start")
    assert state["status"] == "exhausted" and state["complete"] and state["searched"] == 0
    assert f"differ by {rise} mm in height" in state["reason"]
    assert "can never come back down" in state["reason"]
    assert state["stage"] == "height check"
    # Publishing no suggestions is still one new revision.
    revision = session.revision
    published = call(session, "publish")
    assert published["revision"] == session.revision == revision + 1
    assert session._candidate_revision == session.revision and not session.candidates


@pytest.mark.parametrize("case", ["level", "arch-elsewhere", "on-the-floor"])
def test_a_bridge_end_nothing_left_can_take_explains_the_proof(catalog, case):
    # A ramp's top takes only an arch's foot: with no arch left, that top and a
    # straight can never be joined. Nothing to search. An arch standing elsewhere
    # is no help: a search adds pieces, it never moves one. A straight on the
    # floor is out of reach in height as well (the spare ramps need arches too):
    # the missing arch is the reason given all the same.
    from fractions import Fraction

    layout, _ = Layout().with_piece(catalog["ramp"], Pose.make())
    layout, far = layout.with_piece(catalog["straight"], Pose.make(
        x=1536, z=0 if case == "on-the-floor" else Fraction(288, 5), heading=12))
    if case == "arch-elsewhere":
        layout, _ = layout.with_piece(catalog["span"], Pose.make(x=-3000, y=2000))
    session = Session(history=[layout],
                      inventory={**layout.piece_counts, "ramp": 3, "straight": 9, "curve": 24})
    if case == "on-the-floor":  # the height check alone would refuse too
        assert session._height_gap_reason((0, 1), (far, 0), session.remaining())
    state = call(session, "start", grow=[0, 1], close=[far, 0])
    assert state["status"] == "exhausted" and state["complete"] and state["searched"] == 0
    assert state["stage"] == "joint check"
    assert "no piece left can join that end" in state["reason"]


def test_ordinary_track_ends_are_left_to_the_search_when_no_piece_is_left(catalog):
    # Every curve owned is in the half circle. An ordinary end takes any track, so
    # no joint is to blame: the search itself runs out, and proves no closure.
    session = Session(history=[half(catalog)], inventory={"curve": 6})
    state = call(session, "start")
    assert state["status"] == "running" and state["reason"] is None
    job = session._interactive_job
    settle(job)
    assert job.status == "exhausted" and job.complete and job.reason is None
    assert not job.solutions


@pytest.mark.parametrize("arch_elsewhere", [False, True], ids=["ramp-alone", "arch-elsewhere"])
def test_close_all_gaps_explains_a_bridge_end_nothing_left_can_take(catalog, arch_elsewhere):
    # Every bridge part owned is placed, and a ramp's top takes only an arch's
    # foot. An arch standing elsewhere cannot be moved onto it: no plan can join
    # that top, so there is nothing to search, nor to search harder.
    layout, _ = Layout().with_piece(catalog["ramp"], Pose.make())
    if arch_elsewhere:
        layout, _ = layout.with_piece(catalog["span"], Pose.make(x=-3000, y=2000))
    session = Session(history=[layout],
                      inventory={**layout.piece_counts, "curve": 24, "straight": 8})
    state = call(session, "start", all_gaps=True)
    assert state["status"] == "exhausted" and state["complete"] and state["searched"] == 0
    assert state["stage"] == "joint check"
    assert "no piece left can join that end" in state["reason"]
    assert not state["can_harden"] and not state["resumable"]
    for harder in (False, True):
        state = call(session, "continue", harder=harder)
        assert state["status"] == "exhausted" and state["max_pieces"] == 26


def test_a_refused_close_all_gaps_search_is_released_like_any_other(catalog):
    # Nothing left can join the ramp's top: the joint check refuses at once and no
    # plan search starts. The refusal is released all the same: replaced by a
    # new search, or by an edit, which then commits.
    layout, _ = Layout().with_piece(catalog["ramp"], Pose.make())
    session = Session(history=[layout],
                      inventory={**layout.piece_counts, "curve": 24, "straight": 8})
    assert call(session, "start", all_gaps=True)["stage"] == "joint check"
    replaced = session._interactive_job
    call(session, "start", all_gaps=True)
    job, revision = session._interactive_job, session.revision
    assert replaced.stage == job.stage == "joint check" and replaced.status == "discarded"
    session.attach("curve", 0, [0, 0])
    assert job.status == "discarded" and session._interactive_job is None
    assert session.revision == revision + 1 and len(session.layout) == len(layout) + 1


def test_close_all_gaps_takes_an_arch_resting_unjoined_on_a_ramp_top(catalog):
    # Its foot meets the ramp's top: Close all gaps joins meeting ends as they
    # are, so that top needs no arch from the box.
    span = catalog["span"]
    layout, _ = Layout().with_piece(catalog["ramp"], Pose.make())
    layout, _ = layout.with_piece(span, span.frame_for(0, layout.pose_of((0, 1))))
    session = Session(history=[layout],
                      inventory={**layout.piece_counts, "curve": 24, "straight": 8})
    job = SearchJob(session, {"all_gaps": True, "max_pieces": 4})
    try:
        assert job.status == "running" and job.stage == "close all: 4 open ends left"
    finally:
        job.close()


def test_an_arch_placed_first_closes_over_a_ramp_under_it(catalog):
    # The arch's foot rests on a ramp's top, never on the floor: the ramp that
    # carries it stands lower, and the loop closes round at that floor.
    from tests.editor_support import complete

    base = build_chain([(catalog["span"], 0, 1)] + [(catalog["curve"], 0, 1)] * 6)
    session = Session(history=[base], inventory={"span": 2, "curve": 12, "ramp": 2})
    job = complete(session, (6, 1), (0, 0), max_results=1)
    assert job.solutions and all(not s.layout.joint_issues() for s in job.solutions)
    assert Counter(job.solutions[0].layout.piece_counts) == {"span": 2, "curve": 12, "ramp": 2}
    # The arc templates measure from that floor too: they close it before any search.
    assert job.stage == "templates" and job.nodes == 0


@pytest.mark.parametrize("all_gaps", [False, True])
@pytest.mark.parametrize("rise", [-40, 40])
def test_no_suggestion_runs_a_piece_under_the_floor(catalog, rise, all_gaps):
    # A custom piece whose track dips (or humps) 40 mm between its level ends: no
    # stage suggests the dip under the floor; the hump applies and undoes cleanly.
    from duplotrain.pieces import parse_piece

    catalog = {**catalog, "probe": parse_piece({"id": "probe", "width": 40, "paths": [
        {"segments": [{"type": "ramp", "run": 128, "rise": rise},
                      {"type": "ramp", "run": 128, "rise": -rise}]}]})}
    base = Layout([Placement(catalog["straight"], Pose.make(-128, 0, 0)),
                   Placement(catalog["straight"], Pose.make(256, 0, 0))])
    for end in [(0, 0), (1, 1)]:  # buffers leave the gap the only open ends
        base, _ = base.attach(catalog["buffer"], 0, end)
    session = Session(catalog=catalog, history=[base],
                      inventory={**base.piece_counts, "probe": 1})
    before = session.snapshot()
    job = SearchJob(session, {"grow": [0, 1], "close": [1, 0], "max_pieces": 1,
                              "all_gaps": all_gaps})
    try:
        settle(job)
        assert len(job.solutions) == int(rise > 0) and session.snapshot() == before
        if job.solutions:
            job.publish(session)
            session.apply_candidate(0)
            assert session.layout.is_closed and not session.layout.joint_issues()
            session.undo()
            assert session.snapshot() == before
    finally:
        job.close()


def test_closures_beyond_the_save_limits_are_no_proof_that_none_exist(catalog, monkeypatch):
    import duplotrain.editor_search as editor_search

    # The half circle's only closure adds six curves: allow one piece fewer.
    monkeypatch.setattr(editor_search, "MAX_PLACEMENTS", len(half(catalog)) + 5)
    session = Session(history=[half(catalog)], inventory={"curve": 12})
    job = SearchJob(session, {})
    try:
        settle(job)
        assert not job.solutions
        assert job.status == "exhausted" and not job.complete
        assert job.unsaveable and "too large to save" in job.reason
        # Exhausted all the same: a harder search would only find them again.
        assert not job.response(session, {})["can_harden"]
    finally:
        job.close()


def test_a_walk_cut_short_says_so_and_offers_no_harder_search(catalog, monkeypatch):
    import duplotrain.solver as solver_module
    from tests.test_solver import crossings_in_a_row

    # A row of unlinked crossings is a walk of free transits; a lower cap cuts it.
    monkeypatch.setattr(solver_module, "_MAX_WALK_STEPS", 20)
    base = crossings_in_a_row(catalog, 30)
    session = Session(history=[base], inventory=dict(base.piece_counts))
    job = SearchJob(session, {"grow": [0, 1], "close": [30, 0]})
    try:
        settle(job)
        response = job.response(session, {})
        assert job.status == "limited" and not job.complete
        assert "more existing junctions than a search can follow" in job.reason
        assert not response["can_harden"]
        # The cut direction releases its suspended search.
        cut = [c for c in job.pool.cursors if c.cut]
        assert cut and all(inspect.getgeneratorstate(c.iterator) == inspect.GEN_CLOSED
                           for c in cut)
    finally:
        job.close()


def test_a_walk_cut_short_is_settled_when_the_other_direction_runs_out(catalog, monkeypatch):
    import duplotrain.solver as solver_module
    from tests.test_solver import crossings_in_a_row

    # Walks from the first crossing are cut; from the turned straight, three curves
    # run out of search, which proves that no closure exists either way round.
    monkeypatch.setattr(solver_module, "_MAX_WALK_STEPS", 20)
    base = crossings_in_a_row(catalog, 30, end_heading=6)
    session = Session(history=[base], inventory={**base.piece_counts, "curve": 3})
    for grow, close in (([0, 1], [30, 0]), ([30, 0], [0, 1])):
        job = SearchJob(session, {"grow": grow, "close": close})
        try:
            settle(job)
            assert job.status == "exhausted" and job.complete and job.reason is None
        finally:
            job.close()


def test_search_harder_is_not_offered_at_its_ceiling(catalog):
    # The engine alone decides, the 128-piece and effort-16 ceiling included.
    session = Session(history=[half(catalog)], inventory={"curve": 12})
    job = SearchJob(session, {"max_pieces": 128})
    job.effort = 16
    try:
        job.status = "limited"
        assert not job.response(session, {})["can_harden"]
        job.depth = 64  # one limit left to raise
        assert job.response(session, {})["can_harden"]
    finally:
        job.close()


def test_a_later_stop_drops_a_walk_reason_the_harder_search_settled(catalog, monkeypatch):
    import duplotrain.editor_search as editor_search

    # One end is cut at once; the other stops at the stage cap, so the job is
    # limited with the walk reason. Search harder lets that end run out of
    # search, which settles the cut: the job ends exhausted, without the reason.
    def search(inventory, pieces, config, *, base, grow_from, close_onto, limits):
        if grow_from == (5, 1):
            while True:
                yield {"kind": "walk_limit", "nodes": 1}
        nodes = 0
        while nodes < 100_000:  # beyond the 60,000-node stage cap at effort 1
            nodes = limits.max_nodes
            yield {"kind": "node_limit", "nodes": nodes}

    monkeypatch.setattr(editor_search, "solve_steps", search)
    # Five spare curves cannot close the half circle: the arc templates find nothing,
    # and the one stage is the full inventory, searched from both ends.
    session = Session(history=[half(catalog)], inventory={"curve": 11})
    job = SearchJob(session, {"grow": [5, 1], "close": [0, 0]})
    try:
        settle(job)
        assert job.status == "limited" and "junctions" in job.reason
        job.more(harder=True)
        settle(job)
        assert job.status == "exhausted" and job.complete and job.reason is None
    finally:
        job.close()


def test_a_stop_with_results_rereads_the_walk_reason_too(catalog):
    # A reason from an earlier stop must not outlive its cut when the job next
    # stops because it found enough.
    session = Session(history=[half(catalog)], unlimited=True)
    job = SearchJob(session, {})
    try:
        job.reason = "Some walks pass through more existing junctions than a search can follow."
        settle(job)
        assert job.status == "results_ready" and job.reason is None
    finally:
        job.close()


@pytest.mark.parametrize("body, missing", [({"grow": [5, 1]}, "close"),
                                           ({"close": [0, 0]}, "grow")])
def test_a_start_names_both_ends_or_neither(catalog, body, missing):
    # With one end missing, the default pair would silently grow from another end.
    session = Session(history=[half(catalog)], inventory={"curve": 12})
    with pytest.raises(ValueError, match=f"{missing} must be"):
        SearchJob(session, body)
