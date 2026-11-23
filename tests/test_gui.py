"""The editor's HTTP API, exercised over a real local socket."""

import json
import urllib.request

import pytest

from duplotrain.gui import Session, make_server
from tests.editor_support import running_server


@pytest.fixture()
def server():
    with running_server(Session()) as srv:
        yield client(f"http://127.0.0.1:{srv.server_port}")


def client(base):
    """JSON calls to the editor at *base*, each at the revision the last one saw."""
    revision = 0

    def call(path, body=None):
        nonlocal revision
        if body is None:
            body = {}
        if isinstance(body, dict):
            body = {"revision": revision, **body}
        req = urllib.request.Request(
            base + path,
            data=json.dumps(body).encode(),
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        try:
            with urllib.request.urlopen(req) as res:
                data = json.loads(res.read())
                revision = data.get("revision", revision)
                return res.status, data
        except urllib.error.HTTPError as exc:
            return exc.code, json.loads(exc.read())

    call.base = base  # expose for raw fetches
    return call


def test_editor_page_serves(server):
    with urllib.request.urlopen(server.base + "/") as res:
        assert res.status == 200
        body = res.read().decode("utf-8")
    assert "duplotrain editor" in body

    status, state = server("/api/state")
    assert status == 200
    assert state["layout"]["placements"] == []
    curve = next(p for p in state["palette"] if p["id"] == "curve")
    assert {v["label"] for v in curve["variants"]} == {"turn left", "turn right"}
    # Bridge parts name the only ends they join; ordinary track says nothing.
    variants = {p["id"]: {v["label"]: v.get("takes") for v in p["variants"]}
                for p in state["palette"] if p["id"] in ("curve", "ramp", "span")}
    assert variants == {"curve": {"turn left": None, "turn right": None},
                        "ramp": {"↑ climb 58mm": None, "↓ descend 58mm": ["arch_foot"]},
                        "span": {"↑ climb 19mm": ["ramp_top"], "↓ descend 19mm": None}}
    # What a drawing does not show, named only where it holds: a road plate
    # overhangs its joints (two cannot meet), and a piece with no route between
    # two unsealed connectors holds no train.
    def traits(item):
        return {key: item[key] for key in ("plate", "drivable") if key in item}

    assert {p["id"]: traits(p) for p in state["palette"] if traits(p)} == {
        "level_crossing": {"plate": True}, "buffer": {"drivable": False},
        "offramp": {"drivable": False}}
    status, state = server("/api/attach", {"piece": "ramp", "entry": 0, "at": None})
    assert [port.get("kind") for port in state["layout"]["placements"][0]["ports"]] == [
        None, "ramp_top"]
    server("/api/attach", {"piece": "level_crossing", "entry": 0, "at": [0, 0]})
    status, state = server("/api/attach", {"piece": "buffer", "entry": 0, "at": [1, 1]})
    assert [traits(p) for p in state["layout"]["placements"]] == [
        {}, {"plate": True}, {"drivable": False}]
    # A drawing carries how far a body reaches past its connectors, where it does: the
    # canvas paints the road plate as long as Check layout checks it.
    assert [p.get("overhang") for p in state["layout"]["placements"]] == [None, 16.0, None]


def test_attach_undo_clear(server):
    status, state = server("/api/attach", {"piece": "curve", "entry": 0, "at": None})
    assert status == 200
    assert len(state["layout"]["placements"]) == 1
    assert len(state["open_ends"]) == 2

    status, state = server(
        "/api/attach", {"piece": "straight", "entry": 0, "at": state["open_ends"][-1]}
    )
    assert status == 200
    assert len(state["layout"]["placements"]) == 2

    status, state = server("/api/undo", {})
    assert len(state["layout"]["placements"]) == 1
    status, state = server("/api/clear", {})
    assert state["layout"]["placements"] == []


def test_inventory_is_enforced(server):
    status, state = server("/api/inventory", {"counts": {"switch": 1}})
    assert status == 200
    status, state = server("/api/attach", {"piece": "switch", "entry": 0, "at": None})
    assert status == 200
    end = state["open_ends"][-1]
    status, err = server("/api/attach", {"piece": "switch", "entry": 0, "at": end})
    assert status == 409
    assert "no 'switch' left" in err["error"]


def test_solve_and_apply_close_the_loop(server):
    _, state = server("/api/attach", {"piece": "curve", "entry": 0, "at": None})
    for _ in range(5):
        _, state = server(
            "/api/attach", {"piece": "curve", "entry": 0, "at": state["open_ends"][-1]}
        )
    assert len(state["layout"]["placements"]) == 6

    status, job = server("/api/search/start", {"slop": 0, "max_results": 8})
    while status == 200 and job["status"] == "running":
        status, job = server("/api/search/tick", {"job_id": job["job_id"]})
    status, state = server("/api/search/publish", {"job_id": job["job_id"]})
    assert status == 200
    assert state["search_job"]["found"] >= 1
    exact = [c for c in state["search_job"]["candidates"] if c["exact"]]
    assert exact
    assert exact[0]["added"] == {"curve": 6}

    status, state = server("/api/apply", {"index": exact[0]["index"]})
    assert status == 200
    assert state["layout"]["closed"] is True
    assert len(state["layout"]["placements"]) == 12


def test_manual_join_when_ends_mate(server):
    _, state = server("/api/attach", {"piece": "curve", "entry": 0, "at": None})
    for _ in range(11):
        _, state = server(
            "/api/attach", {"piece": "curve", "entry": 0, "at": state["open_ends"][-1]}
        )
    assert state["matable"], "a full circle's two ends must be reported matable"
    a, b = state["matable"][0]
    status, state = server("/api/join", {"a": a, "b": b})
    assert status == 200
    assert state["layout"]["closed"] is True


def test_export_round_trips(server):
    # Export JSON saves the state's exact layout; import reads it back.
    _, state = server("/api/attach", {"piece": "curve", "entry": 0, "at": None})
    exported = state["snapshot"]["layout"]
    assert exported["format"].startswith("duplotrain-layout/")
    status, state = server("/api/clear", {})
    status, state = server("/api/import", {"data": exported})
    assert status == 200
    assert len(state["layout"]["placements"]) == 1


def test_add_set_bumps_inventory(server):
    from duplotrain.sets import SETS

    status, before = server("/api/state")
    status, state = server("/api/add_set", {"code": "10882"})
    assert status == 200
    box = SETS["10882"]
    for kind, counts in (("inventory", box.pieces), ("stones", box.stones)):
        for pid, n in counts.items():
            assert state[kind]["owned"][pid] == before[kind]["owned"].get(pid, 0) + n
    status, err = server("/api/add_set", {"code": "1234"})
    assert status == 409
    assert "unknown set" in err["error"]


def test_stone_toggles_on_straights_only(server):
    _, state = server("/api/attach", {"piece": "straight", "entry": 0, "at": None})
    status, state = server("/api/stone", {"placement": 0, "id": "stone_direction"})
    assert status == 200
    assert state["layout"]["placements"][0]["stone_marks"] == [
        {"id": "stone_direction", "at": None}]
    # Toggling again removes it.
    status, state = server("/api/stone", {"placement": 0, "id": "stone_direction"})
    assert state["layout"]["placements"][0]["stone_marks"] == []

    _, state = server(
        "/api/attach", {"piece": "curve", "entry": 0, "at": state["open_ends"][-1]}
    )
    status, err = server("/api/stone", {"placement": 1, "id": "stone_stop"})
    assert status == 409
    assert "clip onto straights" in err["error"]
    # Where a stone cannot go is said before how many are left: with the one stop
    # stone on the straight, the curve is still refused as a curve.
    status, state = server("/api/stone", {"placement": 0, "id": "stone_stop"})
    assert status == 200 and state["stones"]["remaining"]["stone_stop"] == 0
    status, err = server("/api/stone", {"placement": 1, "id": "stone_stop"})
    assert status == 409 and "clip onto straights" in err["error"]
    status, err = server("/api/stone", {"placement": 0, "id": "stone_stop", "at_port": 0})
    assert status == 409 and "no 'stone_stop' left" in err["error"]


def test_sealed_buffer_end_is_not_clickable(server):
    _, state = server("/api/attach", {"piece": "straight", "entry": 0, "at": None})
    _, state = server(
        "/api/attach", {"piece": "buffer", "entry": 0, "at": state["open_ends"][-1]}
    )
    ports = state["layout"]["placements"][1]["ports"]
    assert any(p["sealed"] for p in ports)
    # The sealed face is not among the offered open ends.
    assert [1, 1] not in state["open_ends"]
    status, err = server(
        "/api/attach", {"piece": "straight", "entry": 0, "at": [1, 1]}
    )
    assert status == 409
    assert "sealed" in err["error"]


def test_buffer_is_placeable_from_the_palette(server):
    status, state = server("/api/state")
    buffer = next(p for p in state["palette"] if p["id"] == "buffer")
    assert buffer["variants"], "route-less pieces still need a placement button"
    variant = buffer["variants"][0]
    assert variant["label"] == "cap the end"

    _, state = server("/api/attach", {"piece": "straight", "entry": 0, "at": None})
    status, state = server(
        "/api/attach",
        {"piece": "buffer", "entry": variant["entry"], "at": state["open_ends"][-1]},
    )
    assert status == 200
    assert state["snapshot"]["layout"]["placements"][1]["piece"] == "buffer"


def test_remove_piece_reindexes(server):
    _, state = server("/api/attach", {"piece": "straight", "entry": 0, "at": None})
    _, state = server(
        "/api/attach", {"piece": "curve", "entry": 0, "at": state["open_ends"][-1]}
    )
    _, state = server(
        "/api/attach", {"piece": "curve", "entry": 0, "at": state["open_ends"][-1]}
    )
    _, state = server("/api/stone", {"placement": 0, "id": "stone_stop"})
    assert len(state["layout"]["placements"]) == 3

    # Remove the middle curve: the chain splits, the stone stays on the straight.
    status, state = server("/api/remove", {"placement": 1})
    assert status == 200
    assert len(state["layout"]["placements"]) == 2
    assert [p["piece"] for p in state["snapshot"]["layout"]["placements"]] == [
        "straight", "curve"]
    assert [mark["id"] for mark in state["layout"]["placements"][0]["stone_marks"]] == [
        "stone_stop"]
    assert len(state["open_ends"]) == 4  # two loose chains now

    status, err = server("/api/remove", {"placement": 7})
    assert status == 409


def test_errors_are_json_not_500(server):
    status, err = server("/api/attach", {"piece": "warp_gate", "entry": 0, "at": None})
    assert status == 409
    assert "unknown piece" in err["error"]
    status, err = server("/api/apply", {"index": 3})
    assert status == 409

def test_unlimited_sandbox_mode(server):
    # Exhaust a scarce piece under normal rules: only 1 crossing in the default box.
    status, state = server("/api/attach", {"piece": "crossing", "entry": 0, "at": None})
    assert status == 200
    status, err = server(
        "/api/attach", {"piece": "crossing", "entry": 0, "at": [0, 1]}
    )
    assert status == 409  # none left in the box

    status, state = server("/api/unlimited", {"on": True})
    assert status == 200
    assert state["inventory"]["unlimited"] is True
    assert state["inventory"]["remaining"]["crossing"] > 1

    status, state = server(
        "/api/attach", {"piece": "crossing", "entry": 0, "at": [0, 1]}
    )
    assert status == 200
    assert len(state["layout"]["placements"]) == 2

    # Switching back restores the real counts (now over-budget, clamped to 0).
    status, state = server("/api/unlimited", {"on": False})
    assert status == 200
    assert state["inventory"]["unlimited"] is False
    assert state["inventory"]["remaining"]["crossing"] == 0


@pytest.mark.parametrize("coefficient", ["1e999999999", "1/0"])
def test_invalid_numeric_import_returns_json_and_preserves_state(server, coefficient):
    _, before = server("/api/attach", {"piece": "straight", "entry": 0, "at": None})
    data = json.loads(json.dumps(before["snapshot"]["layout"]))
    data["placements"][0]["frame"]["x"][0] = coefficient
    status, error = server("/api/import", {"data": data})
    assert status == 409
    assert "error" in error
    _, after = server("/api/state")
    assert before == after


def test_non_object_body_and_invalid_port_return_json(server):
    status, error = server("/api/inventory", [])
    assert status == 409
    assert "object" in error["error"]
    status, error = server("/api/attach", {"piece": "straight", "entry": -1, "at": None})
    assert status == 409
    assert "port" in error["error"]


def test_a_second_editor_cannot_take_over_a_listening_port():
    # On Windows SO_REUSEADDR would let the second server bind and split requests.
    first = make_server(Session(), port=0)
    try:
        with pytest.raises(OSError):
            make_server(Session(), port=first.server_port)
    finally:
        first.server_close()
