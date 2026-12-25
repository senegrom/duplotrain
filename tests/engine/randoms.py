"""Random request traces, steered by the Python engine's own answers.

python randoms.py OUT.jsonl SEED TRACES STEPS [mixed|search], then
python golden.py GOLDEN.jsonl OUT.jsonl, and node play.mjs ENGINE.mjs GOLDEN.jsonl
"""

import copy
import json
import random
import sys

from frozen import adapter
from golden import Play

PIECES = [
    "straight",
    "curve",
    "switch",
    "crossing",
    "level_crossing",
    "buffer",
    "offramp",
    "slope",
    "ramp",
    "span",
]
STONES = ["stone_stop", "stone_direction", "stone_refuel", "stone_lights", "stone_horn"]
SETS = ["10874", "10875", "10872", "10425", "10426", "10427", "10428", "10882"]
ODD = [
    None,
    True,
    False,
    -1,
    0,
    1,
    7,
    1.0,
    0.5,
    "0",
    "",
    "x",
    "it's",
    "\u2192 \U0001f682",
    [],
    [0],
    {},
    10**30,
    1e-7,
    float("nan"),
    float("inf"),
]

WEIGHTS = {"mixed": [30, 6, 9, 4, 6, 8, 5, 22, 2, 2], "search": [30, 4, 34, 6, 4, 4, 4, 12, 1, 2]}


def trace(r, steps, weights):
    play, out, seen, last = Play(adapter().dispatch), [], [], {}

    def ask(path, body=None, text=None):
        if text is None:
            body = {"revision": "$rev", **(body or {})}
            if r.random() < 0.5:
                body["instance"] = "$instance"
            if r.random() < 0.02:
                body["revision"] = r.choice([0, "$rev ", 1.0, None, 10**20])
            if r.random() < 0.05 and len(body) > 1:
                body[r.choice([k for k in body if k != "revision"])] = r.choice(ODD)
            if r.random() < 0.02 and len(body) > 1:
                del body[r.choice(list(body))]
            text = json.dumps(body, separators=(",", ":"))
        out.append([path, text])
        reply = json.loads(play.ask(path, text))
        if "layout" in reply:
            last.clear()
            last.update(reply)
        return reply

    ask("/api/state")
    def end():
        return (
            r.choice(last["open_ends"])
            if last["open_ends"] and r.random() < 0.97
            else [r.randrange(5), r.randrange(3)]
        )
    def count():
        return len(last["layout"]["placements"])

    def attach():
        for _ in range(r.randint(1, 6)):
            pid = r.choice(PIECES if r.random() < 0.4 else ["curve", "curve", "straight"])
            variant = r.choice(next(p for p in last["palette"] if p["id"] == pid)["variants"])
            ask(
                "/api/attach",
                {"piece": pid, "entry": variant["entry"], "at": end() if count() else None},
            )

    def join():
        pair = r.choice(last["matable"]) if last["matable"] else [end(), end()]
        ask("/api/join", {"a": pair[0], "b": pair[1]})

    def search():
        body = {
            "grow": None,
            "close": None,
            "max_pieces": r.choice([4, 8, 12, 26]),
            "max_results": r.choice([1, 8, 9]),
            "slop": r.choice([0, 0, 0, 1, 5, 40]),
            "reversing": r.random() < 0.3,
            "all_gaps": False,
        }
        ends = last["open_ends"]
        if len(ends) < 2 and r.random() < 0.9:
            return
        if len(ends) > 2 or (len(ends) == 2 and r.random() < 0.5):
            body["grow"], body["close"] = r.sample(ends, 2)
        if r.random() < 0.2:
            body.update(all_gaps=True, slop=0, reversing=False, max_pieces=r.choice([2, 4, 8]))
        if r.random() < 0.3:
            body["options"] = {
                "sort": r.choice(
                    ["discovery", "pieces", "footprint", "scarce", "junctions", "bridges"]
                ),
                "exclude": r.sample(PIECES, r.randrange(3)),
                "room": r.choice([None, [-3000, -3000, 3000.5, 3000]]),
                "keep_out": r.choice([[], [[900, 900, 1000, 1100.25]]]),
            }
        job = ask("/api/search/start", body)
        def view(**k):
            return {
                    "job_id": "$job",
                    **k,
                    **(
                        {
                            "page": r.randrange(3),
                            "sort": r.choice(["discovery", "pieces", "footprint", "scarce"]),
                        }
                        if r.random() < 0.4
                        else {}
                    ),
                }
        for _ in range(2):
            for _ in range(r.randint(1, 25)):
                if job.get("status") != "running":
                    break
                if r.random() < 0.05:
                    wait()
                job = ask("/api/search/tick", view())
            if r.random() < 0.5:
                job = ask("/api/search/" + r.choice(["pause", "resume", "page"]), view())
            if "status" in job and r.random() < 0.6:
                job = ask("/api/search/continue", view(harder=r.random() < 0.3))
        if r.random() < 0.8:
            told = ask("/api/search/publish", view())
            if r.random() < 0.4:
                ask("/api/search/page", {"page": r.randrange(3), "sort": "pieces"})
            found = told.get("search_job", {}).get("candidates")
            if found:
                ask("/api/apply", {"index": r.choice(found)["index"]})

    def routes():
        job = ask(
            "/api/routes/start",
            {
                "scope": r.choice(["all", "selected"]),
                "start": [r.randrange(max(1, count())), 0],
                "goal": r.choice(["visited", "cycle"]),
                "max_runs": r.choice([1, 40, 20000]),
            },
        )
        for _ in range(12):
            if job.get("status") != "running":
                break
            job = ask(
                "/api/routes/" + ("tick" if r.random() < 0.9 else r.choice(["pause", "resume"])),
                {"job_id": "$job"},
            )

    def drive():
        ask(
            "/api/drive",
            {
                "start": [r.randrange(max(1, count())), r.randrange(2)],
                "switch_states": {
                    str(c["placement"]): r.choice(c["options"])["port"]
                    for c in last["train_switches"]
                    if r.random() < 0.7
                },
            },
        )

    def stone():
        ask(
            "/api/stone",
            {
                "placement": r.randrange(max(1, count())),
                "id": r.choice(STONES),
                "at_port": r.choice([None, 0, 1]),
                "remove": r.random() < 0.2,
            },
        )

    def load():
        seen.append(copy.deepcopy(last["snapshot"]))
        data = copy.deepcopy(r.choice(seen))
        places = data["layout"]["placements"]
        for place in r.sample(places, min(len(places), r.choice([0, 0, 1, 2]))):
            frame = place["frame"]
            axis = r.choice("xyz")
            frame[axis][r.randrange(4)] = r.choice(
                ["1/3", "-7/20", 5, "128", "1/1000000", "123456789012345678901234567890/7"]
            )
            frame["heading"] = r.randrange(-30, 30)
        if r.random() < 0.1:
            data[r.choice(list(data))] = r.choice(ODD)
        kind = r.randrange(3)
        if kind == 0:
            ask(
                "/api/import",
                {"data": data["layout"] if isinstance(data, dict) and "layout" in data else data},
            )
        elif kind == 1:
            ask("/api/restore", {"data": data})
        else:
            ask(
                "/api/project/open",
                {
                    "data": {
                        "format": "duplotrain-project/1",
                        "name": r.choice(["Loop", " \u2192 ", "x" * 80, "\u00a0a\u3000"]),
                        "session": data,
                        "preferences": r.choice(
                            [
                                {},
                                {
                                    "view": {
                                        "x": r.uniform(-500, 500),
                                        "y": -0.0,
                                        "scale": r.choice([0.00001, 1, 0.123456789]),
                                    },
                                    "search": {
                                        "max_pieces": 26,
                                        "slop": r.choice([0, 0.1]),
                                        "reversing": True,
                                        "options": {"exclude": ["span", "curve"]},
                                    },
                                },
                            ]
                        ),
                    }
                },
            )

    def edit():
        path = r.choice(
            [
                "undo",
                "undo",
                "redo",
                "clear",
                "remove",
                "inventory",
                "unlimited",
                "add_set",
                "check",
                "state",
            ]
        )
        ask(
            "/api/" + path,
            {
                "remove": {"placement": r.randrange(max(1, count()))},
                "unlimited": {"on": r.random() < 0.5},
                "add_set": {"code": r.choice(SETS)},
                "inventory": {
                    "counts": {
                        r.choice(PIECES + STONES): r.choice([0, 3, "12", 24, 10000])
                        for _ in range(r.randint(1, 3))
                    }
                },
            }.get(path, {}),
        )

    def broken():
        ask(
            r.choice(["/api/clear", "/api/nothing", "/api/state"]),
            text=r.choice(
                [
                    "",
                    "null",
                    "{",
                    "[]",
                    '{"revision":"$rev",}',
                    '{"a":1e999,"revision":"$rev"}',
                    "[" * 70,
                    '{"revision":-0}',
                    '{"revision":1,"revision":"$rev"}',
                    '{"\u00e9\U0001f682" 1}',
                    "[1",
                    '"\\q"',
                    " {} ",
                ]
            ),
        )

    def wait():
        seconds = r.choice(["700", "1200", "1300"])
        out.append(["clock", seconds])
        play.ask("clock", seconds)

    while len(out) < steps:
        r.choices(
            [attach, join, search, routes, drive, stone, load, edit, broken, wait], WEIGHTS[weights]
        )[0]()
    return out


if __name__ == "__main__":
    name, seed, n, steps = sys.argv[1], *map(int, sys.argv[2:5])
    weights = sys.argv[5] if len(sys.argv) > 5 else "mixed"
    with open(name, "w", encoding="utf-8", newline="\n") as f:
        for i in range(n):
            f.write(
                json.dumps(
                    {
                        "test": f"random {seed}/{i}",
                        "start": None,
                        "steps": trace(random.Random(f"{seed}/{i}"), steps, weights),
                    }
                )
                + "\n"
            )
