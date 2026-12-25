"""One trace for each thing the editor can do, where refusals.py and randoms.py seldom come.

python features.py OUT.jsonl
"""

import json
import random
import sys

from refusals import HALF, IMPORT, A, piece


def pair(y=0, gap=128):
    return [piece("buffer", 0, y=[y, 0, 0, 0], heading=12), piece("buffer", gap, y=[y, 0, 0, 0])]


tick = ["/api/search/tick", {"job_id": "$job"}]
publish = ["/api/search/publish", {"job_id": "$job"}]
apply_ = ["/api/apply", {"index": 0}]
check = ["/api/check", {}]


def find(**k):
    return ["/api/search/start", k]


CASES = {
    "overlap": [IMPORT(piece(), piece(x=40, heading=6), piece(x=40, heading=8)), check],
    "overlap at two heights": [
        IMPORT(piece(), piece(x=40, z=30, heading=6), piece(x=40, z=200, heading=8)),
        check,
    ],
    "stock short": [
        A("curve"),
        A("straight", 0, [0, 1]),
        ["/api/stone", {"placement": 1, "id": "stone_stop"}],
        ["/api/inventory", {"counts": {"curve": 0, "stone_stop": 0}}],
        check,
    ],
    "bridge": [
        ["/api/inventory", {"counts": {"ramp": 2, "span": 2}}],
        IMPORT(*pair(0, 1024)),
        find(),
        tick,
        tick,
        tick,
        publish,
        apply_,
        check,
    ],
    "bridge and track": [
        ["/api/inventory", {"counts": {"ramp": 2, "span": 2}}],
        IMPORT(*pair(0, 1280)),
        find(),
        tick,
        tick,
        tick,
        publish,
        ["/api/search/page", {"job_id": "$job", "sort": "bridges"}],
        apply_,
    ],
    "close all": [
        IMPORT(*pair(0), *pair(600)),
        find(all_gaps=True, max_pieces=8),
        tick,
        tick,
        tick,
        publish,
        apply_,
        check,
    ],
    "close all, more": [
        IMPORT(*pair(0, 256), *pair(700, 384)),
        find(all_gaps=True, max_pieces=12),
        tick,
        tick,
        tick,
        tick,
        publish,
        ["/api/search/continue", {"job_id": "$job"}],
        tick,
        tick,
        publish,
        apply_,
        check,
    ],
    "direct join": [
        IMPORT(piece(), piece(x=128)),
        find(grow=[0, 1], close=[1, 0]),
        publish,
        apply_,
        check,
    ],
    "keep out": [
        *HALF,
        find(max_pieces=12, options={"keep_out": [[-300, 100, -200, 200]]}),
        tick,
        tick,
        publish,
    ],
    "keep out 2": [
        *HALF,
        find(max_pieces=12, options={"keep_out": [[-270, 200, -180, 300.5]], "sort": "footprint"}),
        tick,
        tick,
        publish,
    ],
    "footprint": [
        *HALF,
        find(max_pieces=12, options={"sort": "footprint"}),
        tick,
        tick,
        publish,
        ["/api/search/page", {"job_id": "$job", "sort": "junctions"}],
        ["/api/search/page", {"job_id": "$job", "sort": "scarce"}],
    ],
    "joint check": [
        ["/api/inventory", {"counts": {"ramp": 0, "span": 0}}],
        IMPORT(piece("ramp"), piece(x=900)),
        find(grow=[0, 1], close=[1, 0]),
    ],
}
CASES |= {
    "off the grid, 45 degrees": [
        IMPORT(piece("curve", heading=1)),
        A("curve", 0, [0, 1]),
        A("curve", 0, [1, 1]),
        find(max_pieces=9),
        tick,
        tick,
        tick,
        publish,
    ],
    "off the grid, a third": [
        IMPORT(piece("curve", x="1/3")),
        A("curve", 0, [0, 1]),
        A("curve", 0, [1, 1]),
        find(max_pieces=9, reversing=True),
        tick,
        tick,
        publish,
    ],
    "off the grid, forced": [
        IMPORT(piece("buffer", 0, heading=13), piece("buffer", 300, y=["1/7", 0, 0, 0], heading=1)),
        find(max_pieces=6, slop=40),
        tick,
        tick,
        tick,
        publish,
    ],
}

more = ["/api/search/continue", {"job_id": "$job"}]
harder = ["/api/search/continue", {"job_id": "$job", "harder": True}]
check = ["/api/check", {}]
PIDS = ["straight", "curve", "switch", "crossing", "level_crossing", "buffer", "ramp", "span"]


def many(seed, n, size, tilt=False):
    r = random.Random(seed)
    out = []
    for _ in range(n):
        p = piece(
            r.choice(PIDS),
            x=r.choice([r.randrange(-size, size), f"{r.randrange(-size, size) * 3 + 1}/3"]),
            z=r.choice([0, 0, 0, "288/5", "576/5", 10, 200]),
            heading=r.randrange(0, 24, 1 if tilt else 2),
        )
        p["frame"]["y"] = [r.randrange(-size, size), 0, r.choice([0, 0, "1/2", 3]), 0]
        out.append(p)
    return out


for seed in range(6):
    CASES[f"check {seed}: few pieces close together"] = [
        IMPORT(*many(seed, 40, 400, seed % 2)),
        check,
    ]
for seed in range(6, 10):
    CASES[f"check {seed}: 128 and more"] = [IMPORT(*many(seed, 128 + seed, 1500, seed % 2)), check]
CASES["check: 127 pieces"] = [IMPORT(*many(20, 127, 1500)), check]
CASES["check: 200 overlaps and more"] = [IMPORT(*[piece(x=i) for i in range(30)]), check]
CASES["check: 200 overlaps, large"] = [IMPORT(*many(21, 150, 300)), check]
CASES["check: a ramp's top meets a plain end"] = [
    IMPORT(piece("ramp"), piece(x=320, z="288/5"), piece("span", x=320, z="288/5")),
    check,
]
for x in (256, 320, 384, 192, 128):
    CASES[f"check: ramp and straight {x}"] = [
        IMPORT(piece("ramp"), piece(x=x, z="288/5"), piece("ramp", x=x, z="288/5", heading=12)),
        check,
    ]
CASES["direct join, then more"] = [
    IMPORT(piece(), piece(x=128)),
    find(grow=[0, 1], close=[1, 0]),
    tick,
    more,
    harder,
    publish,
]
CASES["up to the cap of results"] = [
    ["/api/inventory", {"counts": {"straight": 24, "curve": 24}}],
    *HALF,
    find(max_results=50, max_pieces=30),
    *[tick] * 20,
    more,
    harder,
    *[
        ["/api/search/page", {"job_id": "$job", "page": p, "sort": s}]
        for p in range(7)
        for s in ("footprint", "scarce")
    ],
    publish,
]
CASES["close all, ends that meet"] = [
    IMPORT(
        piece(),
        piece(x=128),
        piece(x=256),
        piece("buffer", x=640),
        piece("buffer", x=0, heading=12),
    ),
    find(all_gaps=True, max_pieces=6),
    *[tick] * 6,
    publish,
    ["/api/apply", {"index": 0}],
    check,
]
CASES["close all, ends that meet and cannot join"] = [
    IMPORT(piece("ramp"), piece(x=256, z="288/5"), piece("buffer", x=900)),
    find(all_gaps=True, max_pieces=6),
]
CASES["close all over itself"] = [
    IMPORT(piece(), piece(x=20, heading=6)),
    find(all_gaps=True, max_pieces=6),
]
CASES["close all, up to its limit"] = [
    [
        "/api/inventory",
        {"counts": {"straight": 24, "curve": 24, "switch": 4, "crossing": 2, "ramp": 2, "span": 2}},
    ],
    IMPORT(
        piece("buffer", 0, heading=12),
        piece("buffer", 700),
        piece("buffer", 0, y=[2000, 0, 0, 0], heading=7),
        piece("buffer", 900, y=[2300, 0, 0, 0], heading=3),
    ),
    find(all_gaps=True, max_pieces=20, max_results=50),
    *[tick] * 25,
    harder,
    *[tick] * 5,
    publish,
]
CASES["keep-out along an axis"] = [
    IMPORT(piece("buffer", 0, heading=12), piece("buffer", 512)),
    *[
        find(
            max_pieces=9,
            options={"keep_out": [[x, y, x + 60, y + 60]], "room": [-400, -700, 1200, 700]},
        )
        for x in (100, 230)
        for y in (-90, 0, 33.5, 34, 400)
    ],
    tick,
    tick,
    publish,
]
CASES["keep-out over the track"] = [
    A("straight"),
    find(options={"keep_out": [[10, 10, 20, 20]]}),
    find(options={"room": [0, -100, 128, 100]}),
]
# Track that just touches: the last bit of a float decides, and both engines have to agree.
CASES["check: 62 mm apart"] = [
    [
        "/api/import",
        {
            "data": {
                "format": "duplotrain-layout/1",
                "placements": [
                    {
                        "piece": "straight",
                        "frame": {
                            "x": ["0", "0", "0", "0"],
                            "y": ["0", "0", "0", "0"],
                            "z": ["0", "0", "0", "0"],
                            "heading": 2,
                        },
                    },
                    {
                        "piece": "straight",
                        "frame": {
                            "x": ["31", "0", "0", "0"],
                            "y": ["0", "0", "-31", "0"],
                            "z": ["0", "0", "0", "0"],
                            "heading": 2,
                        },
                    },
                ],
                "links": [],
                "accessories": [],
            }
        },
    ],
    ["/api/check", {}],
]
CASES["search harder, again and again"] = [A("curve"), find(), *[harder] * 60]


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="utf-8", newline="\n") as out:
        for name, steps in CASES.items():
            told = [[p, b if isinstance(b, str) else {"revision": "$rev", **b}] for p, b in steps]
            out.write(json.dumps({"test": name, "start": None, "steps": told}) + "\n")
