"""One trace per way a request can be refused, or just not: python refusals.py OUT.jsonl"""

import json
import sys

HUGE, LONG, NAN, INF = 10**30, 10**400, float("nan"), float("inf")


def A(piece, entry=0, at=None):
    return ("/api/attach", {"piece": piece, "entry": entry, "at": at})


S, C, STOP = (
    A("straight"),
    A("curve", 0, [0, 1]),
    ("/api/stone", {"placement": 0, "id": "stone_stop"}),
)
HALF = [A("curve")] + [A("curve", 0, [i, 1]) for i in range(5)]


def piece(pid="straight", x=0, z=0, heading=0, **frame):
    return {
        "piece": pid,
        "frame": {
            "x": [x, 0, 0, 0],
            "y": ["0"] * 4,
            "z": [z, 0, 0, 0],
            "heading": heading,
            **frame,
        },
    }


def layout(*pieces, **more):
    return {
        "format": "duplotrain-layout/1",
        "placements": list(pieces) or [piece()],
        "links": [],
        "accessories": [],
        **more,
    }


def session(**more):
    return {
        "format": "duplotrain-session/1",
        "layout": layout(),
        "inventory": {"span": 1, "curve": 3},
        "stones": {},
        "unlimited": False,
        **more,
    }


def project(**more):
    return {
        "format": "duplotrain-project/1",
        "name": "n",
        "session": session(),
        "preferences": {},
        **more,
    }


def view(**k):
    return project(preferences={"view": {"x": 0, "y": 0, "scale": 1, **k}})


def wish(**k):
    return project(preferences={"search": {"max_pieces": 26, "slop": 0, "reversing": False, **k}})


def IMPORT(*p, **k):
    return ("/api/import", {"data": layout(*p, **k)})


ENDS = [
    None,
    "01",
    [],
    [0],
    [0, 1, 2],
    {"0": 0, "1": 1},
    [False, 1],
    [0, True],
    [0.0, 1],
    [0, 1.0],
    ["0", 1],
    [-1, 1],
    [0, -1],
    [0, 9],
    [HUGE, 0],
]
INTS = [None, 0.9, 1.0, True, False, "0", -1, HUGE, {}, []]
TEXTS = [
    "",
    "x",
    "it's",
    'say "x"',
    'it\'s "x"',
    "a\nb\t\\\r\x07\x7f",
    "\u00e9\u2013\U0001f682",
    "\u200b\u00a0\u0085\u2028\ufeff",
    "\ud800",
    None,
    5,
    1.5,
    1e22,
    1e-7,
    True,
    HUGE,
]
OPTIONS = [
    None,
    [],
    {"x": 1},
    {"sort": "x"},
    {"sort": []},
    {"exclude": None},
    {"exclude": ["x"]},
    {"exclude": [1]},
    {"exclude": ["curve"] * 11},
    {"exclude": ["span", "curve", "span"]},
    {"room": []},
    {"room": [0, 0, 0, 1]},
    {"room": [0, 0, 1e8, 1]},
    {"room": [True, 0, 1, 1]},
    {"room": [0, 0, LONG, 1]},
    {"room": [0, 0, 1e-7, 1]},
    {"room": [-5000, -5000, 5000, 5000.5]},
    {"keep_out": {}},
    {"keep_out": [1]},
    {"keep_out": [[0, 0, 1, 1]] * 33},
    {"keep_out": [[9e6, 0, 1e7, 1]]},
    {"keep_out": None},
]


def cases():
    def one(path, *bodies, on=()):
        return [(on, path, body) for body in bodies]

    def each(path, field, values, on=(), **rest):
        return [(on, path, {**rest, field: value}) for value in values]

    yield from [
        ((), "/api/state", text)
        for text in [
            "",
            "null",
            "[]",
            "5",
            "nope",
            "{",
            "-",
            "1.",
            ".5",
            "+1",
            "tru",
            "-NaN",
            '{"a":}',
            '{"a"}',
            '{"a" 1}',
            '{"a":1 "b":2}',
            "[1 2]",
            '["a"',
            "{,}",
            "[,1]",
            "[",
            '{"a":1',
            "'a'",
            '{"a":1}}',
            "{} x",
            " \t\r\n {} \n",
            "\u00a0{}",
            "\ufeff{}",
            '{"a":01}',
            '{"a":"\\x"}',
            '{"a":"\\u12"}',
            '"\\u00g0"',
            '{"a":"b',
            '{"a":"\\',
            '"a\nb"',
            "\x00",
            '{\n"\u00e9\U0001f682":1,\n"b" 2}',
            '{"a":NaN,"b":-Infinity,"c":1e999,"d":-0}',
            "[" * 65 + "]" * 65,
            "[" * 64 + "]" * 64,
            '["' + "[" * 99 + '"]',
            '{"a":%s}' % ("1" * 4300),
            '{"a":%s}' % ("1" * 4301),
        ]
    ]
    yield from [
        ((), path, {})
        for path in [
            "",
            "/api/nothing",
            "/api/search/nothing",
            "/api/routes/nothing",
            "/api/STATE",
            "/api/state?x",
        ]
    ]
    yield from [
        ((), "/api/clear", {"revision": value}) for value in [None, 1, 0.0, True, "0", HUGE, 0]
    ] + one("/api/clear", {"instance": "x"}, {"instance": None})
    yield ((), "/api/clear", "{}")
    yield ((), "/api/clear", '{"revision":1,"revision":0}')
    yield from (
        one(
            "/api/attach",
            {},
            {"piece": "curve"},
            {"entry": 0},
            {"piece": "offramp", "entry": 0},
            {"piece": "buffer", "entry": 1},
        )
        + each("/api/attach", "piece", TEXTS, entry=0)
        + each("/api/attach", "entry", INTS + [2], piece="curve")
    )
    yield from each("/api/attach", "at", ENDS, on=(S, C), piece="curve", entry=0) + [
        ((A(a),), *A(b, entry, [0, 1]))
        for a, b, entry in [
            ("level_crossing", "level_crossing", 0),
            ("ramp", "straight", 0),
            ("ramp", "span", 1),
            ("ramp", "span", 0),
            ("buffer", "curve", 0),
        ]
    ]
    yield from (
        one(
            "/api/join",
            {},
            {"a": [0, 0]},
            {"a": [0, 0], "b": [0, 0]},
            {"a": [0, 0], "b": [1, 1]},
            {"a": [0, 1], "b": [1, 1]},
            on=(S, C),
        )
        + each("/api/join", "b", ENDS, on=(S, C), a=[0, 0])
        + [
            ((A("ramp"),), "/api/join", {"a": [0, 0], "b": [0, 1]}),
            (
                (A("level_crossing"), A("straight", 0, [0, 1]), A("level_crossing", 0, [1, 1])),
                "/api/join",
                {"a": [0, 0], "b": [2, 1]},
            ),
        ]
    )
    yield (
        (IMPORT(piece(x="123456789/1000", z="1/7", heading=5), piece(x=1, heading=3)),),
        "/api/join",
        {"a": [0, 1], "b": [1, 0]},
    )
    yield from one("/api/remove", {}, {"placement": 1}, {"placement": 0}, on=(S, C)) + each(
        "/api/remove", "placement", INTS, on=(S,)
    )
    yield from (
        one(
            "/api/inventory",
            {},
            {"counts": {"curve": 9, "x": 1}},
            {"counts": {"curve": 24}},
            {"counts": {"offramp": 0}},
            {"counts": {"offramp": 0, "curve": 1}},
            {"counts": {"stone_stop": 3}},
        )
        + each("/api/inventory", "counts", [None, [], 5, {}])
        + [
            ((), "/api/inventory", {"counts": {"curve": v}})
            for v in INTS + ["9", "00009", "000009", "9 ", "", "+9", "\u0669", 10000, 10001]
        ]
        + [((), "/api/inventory", {"counts": {k: 1}}) for k in TEXTS if isinstance(k, str)]
    )
    yield from (
        one("/api/unlimited", {})
        + each("/api/unlimited", "on", [None, 1, "true", False, True])
        + one("/api/add_set", {})
        + each(
            "/api/add_set",
            "code",
            TEXTS
            + [
                "10874",
                10874,
                " 10874 ",
                10874.0,
                "\u00a010874\u2003",
                "\x1c10874",
                [1, "a", None, 1.5, True, "it's"],
                {"a": [1, {"b": "c'd"}]},
            ],
        )
        + [((("/api/inventory", {"counts": {"curve": 9990}}),), "/api/add_set", {"code": "10874"})]
    )
    yield from (
        one(
            "/api/stone",
            {},
            {"placement": 0},
            {"id": "stone_stop"},
            {"placement": 5, "id": "x"},
            {"placement": 5, "id": "stone_stop"},
            on=(S,),
        )
        + each("/api/stone", "id", TEXTS, on=(S,), placement=0)
        + each("/api/stone", "at_port", INTS + [0, 1, 2], on=(S,), placement=0, id="stone_stop")
        + each(
            "/api/stone", "remove", [None, 1, True, False], on=(S,), placement=0, id="stone_stop"
        )
        + one(
            "/api/stone",
            {"placement": 0, "id": "stone_stop", "remove": True},
            {"placement": 0, "id": "stone_stop", "at_port": 0},
            {"placement": 1, "id": "stone_stop"},
            on=(S, C, STOP),
        )
    )
    yield from (
        one("/api/apply", {}, {"index": 0})
        + one("/api/check", {})
        + one("/api/drive", {}, {"start": [0, 0]})
        + each("/api/drive", "start", ENDS + [[1, 0]], on=(S, A("buffer", 0, [0, 1])))
        + each(
            "/api/drive",
            "switch_states",
            [
                None,
                [],
                {"0": 1},
                {"0": 2},
                {"0": 0},
                {"0": True},
                {"0": "2"},
                {"x": 1},
                {"00": 1},
                {"100000": 1},
                {"1": 1},
                {"-1": 1},
                {"\u0660": 1},
            ],
            on=(A("switch"),),
            start=[0, 0],
        )
    )

    def bad(**k):
        return layout(piece(**k))

    yield from each(
        "/api/import",
        "data",
        [
            None,
            [],
            {},
            {"format": "duplotrain-layout/1"},
            layout(placements={}),
            layout(1),
            layout({"piece": None}),
            layout({"piece": "x" * 41}),
            layout({"piece": "straight"}),
        ]
        + [layout(piece(pid)) for pid in TEXTS if isinstance(pid, str) and len(pid) < 41]
        + [bad(**{axis: value}) for axis in "xyz" for value in ([0] * 3,)]
        + [bad(heading=v) for v in INTS + [10**6, 10**6 + 1, -1]],
    )
    yield from each(
        "/api/import",
        "data",
        [
            layout(piece(x=v))
            for v in [
                0.5,
                None,
                True,
                1 << 161,
                1 << 159,
                (1 << 160) - 1,
                "1" * 49,
                "a",
                "",
                "1/",
                "/1",
                "1/2/3",
                "1/0",
                "1/-0",
                "1e9",
                " 1",
                "1_0",
                "\u0661",
                10**9,
                10**9 + 1,
                "-1000000001",
                "+3/-6",
                "00012/0008",
                "-0",
                "1/" + "9" * 46,
            ]
        ],
    )
    two = [piece(), piece("buffer")]
    yield from each(
        "/api/import",
        "data",
        [
            layout(*two, links=v)
            for v in [
                None,
                {},
                [1],
                [[0, 0, 0]],
                [[0, 0, 0, 1.0]],
                [[0, 0, 0, 10**6 + 1]],
                [[0, 0, 2, 0]],
                [[0, 0, 0, 2]],
                [[-1, 0, 0, 1]],
                [[0, 0, 0, 0]],
                [[0, 0, 0, 1]],
                [[0, 0, 1, 1]],
                [[0, 0, 1, 0]] * 2,
                [[0, 0, 0, 1]] * 6001,
            ]
        ]
        + [
            layout(*two, accessories=v)
            for v in [
                None,
                [1],
                [[0]],
                [[0, "a", 1, 2]],
                [["0", "a"]],
                [[0, 1]],
                [[0, "x" * 41]],
                [[0, "x"]],
                [[0, "stone_stop", None]],
                [[0, "stone_stop", 65]],
                [[0, "stone_stop", 2]],
                [[0, "stone_stop", -1]],
                [[2, "stone_stop"]],
                [[1, "stone_stop"]],
                [[0, "stone_stop"], [0, "stone_stop"], [0, "stone_stop", 1]],
                [[0, "stone_stop"]] * 201,
            ]
        ]
        + [layout(*[piece()] * 1501)],
    )
    yield ((IMPORT(piece(x="1/" + "9" * 45)),), *A("straight", 0, [0, 1]))
    yield ((IMPORT(piece(x=10**9)),), *A("straight", 0, [0, 1]))
    yield from one("/api/restore", {}) + each(
        "/api/restore",
        "data",
        [
            None,
            {},
            session(format="x"),
            session(inventory=None),
            session(inventory={"stone_stop": 1}),
            session(inventory={"curve": -1}),
            session(stones=None),
            session(stones={"curve": 1}),
            session(unlimited=None),
            session(layout=None),
            session(),
        ],
    )
    yield from one("/api/project/open", {}) + each(
        "/api/project/open",
        "data",
        [
            None,
            {},
            project(name=None),
            project(name=" "),
            project(name="x" * 81),
            project(name="\u00a0" + "\u00e9" * 80 + "\x1f"),
            project(name="\ud83d"),
            project(
                name='\x00\x08\t\n\x0c\r\x1f "\\/\x7f\x80\u00e9\u2028'
                "\uffff\U0001f682\U0010ffff\ud800z"
            ),
            project(session=None),
            project(session={"format": "x"}),
            project(session=session(inventory=None)),
            project(preferences=None),
            project(preferences={"view": None}),
            project(preferences={"search": None}),
            project(),
        ],
    )
    yield from each(
        "/api/project/open",
        "data",
        [
            view(**{k: v})
            for k, v in [
                ("x", "0"),
                ("x", None),
                ("x", True),
                ("x", HUGE),
                ("y", 1e11),
                ("y", -0.0),
                ("scale", 0),
                ("scale", 4.5),
                ("scale", 1e-6),
                ("scale", NAN),
            ]
        ]
        + [
            wish(reversing=1),
            wish(max_pieces=26.0),
            wish(max_pieces=129),
            wish(slop=-1),
            wish(slop="0"),
            wish(slop=1e10),
            wish(slop=1e9),
            wish(slop=INF),
        ]
        + [wish(options=o) for o in OPTIONS],
    )

    def start(**k):
        return (tuple(HALF), "/api/search/start", k)

    yield from [start(options=o) for o in OPTIONS] + [
        start(**{k: v})
        for k, vs in {
            "max_pieces": INTS + [129],
            "max_results": INTS + [51],
            "slop": [None, -1, "0", True, 1e10, NAN, LONG, 1e9, 0.0],
            "reversing": [None, 0, True],
            "all_gaps": [None, 0, True],
            "page": INTS + [7],
            "sort": ["x", None, [], "pieces"],
            "harder": [None, 1, True],
            "grow": ENDS,
            "close": ENDS,
        }.items()
        for v in vs
    ]
    yield from [start(grow=[5, 1], close=v) for v in [[5, 1], [0, 1], [0, 0], [9, 9]]] + [
        start(all_gaps=True, slop=1),
        start(all_gaps=True, reversing=True),
        ((), "/api/search/start", {}),
        ((), "/api/search/start", {"all_gaps": True}),
        (tuple(HALF) + (A("switch", 0, [5, 1]),), "/api/search/start", {}),
    ]
    apart = IMPORT(piece("ramp"), piece(x=320, z="288/5"))
    yield from (
        [
            ((apart,), "/api/search/start", body)
            for body in [
                {"all_gaps": True},
                {"grow": [0, 1], "close": [1, 0]},
                {"grow": [0, 0], "close": [1, 1]},
            ]
        ]
        + [((A("ramp"),), "/api/search/start", body) for body in [{}, {"all_gaps": True}]]
        + [
            (
                (
                    A("ramp"),
                    A("span", 0, [0, 1]),
                    ("/api/inventory", {"counts": {"ramp": 1, "span": 1}}),
                ),
                "/api/search/start",
                {},
            )
        ]
    )
    yield ((IMPORT(piece(), piece(x=128, z=5), links=[[0, 1, 1, 0]]),), "/api/search/start", {})
    yield ((IMPORT(piece(), piece(x=10)),), "/api/search/start", {"all_gaps": True})
    yield from [
        (tuple(HALF), "/api/search/" + action, body)
        for action in ("tick", "page", "continue", "pause", "resume", "publish")
        for body in [{"job_id": "x"}, {}, {"page": 9}, {"sort": "x"}]
    ]
    yield from (
        [
            (tuple(HALF), "/api/routes/start", {k: v})
            for k, vs in {
                "scope": [None, "x", [], "selected", "all"],
                "goal": [None, "x", "cycle"],
                "max_runs": INTS + [100001, 1],
            }.items()
            for v in vs
        ]
        + [(tuple(HALF), "/api/routes/start", {"scope": "selected", "start": v}) for v in ENDS]
        + [((), "/api/routes/start", {}), ((A("buffer"),), "/api/routes/start", {})]
        + [
            (tuple(HALF), "/api/routes/" + action, {"job_id": "x"})
            for action in ("tick", "pause", "resume")
        ]
    )
    forced = IMPORT(piece(), piece(x=131), links=[[0, 1, 1, 0]])
    yield ((forced,), "/api/routes/start", {})
    yield ((forced,), "/api/drive", {"start": [0, 0]})


def dialogues():
    """Longer ones: expiry, pages of a search that is gone, suggestions withdrawn."""
    tick, page = (
        ["/api/search/tick", {"job_id": "$job"}],
        ["/api/search/page", {"job_id": "$job", "sort": "pieces", "page": 1}],
    )
    find = [*HALF, ["/api/search/start", {"max_results": 9}], tick]
    for wait in ("1200", "1201"):
        for then in (
            tick,
            page,
            ["/api/search/continue", {"job_id": "$job"}],
            ["/api/search/publish", {"job_id": "$job"}],
        ):
            yield [*find, ["clock", wait], then, tick]
            yield [
                *find,
                ["/api/search/publish", {"job_id": "$job"}],
                ["clock", wait],
                then,
                page,
                ["/api/search/page", {}],
                ["/api/state", {}],
                ["/api/apply", {"index": 8}],
                page,
                ["/api/undo", {}],
                ["/api/redo", {}],
            ]
        yield [
            *HALF,
            ["/api/routes/start", {}],
            ["clock", wait],
            ["/api/routes/tick", {"job_id": "$job"}],
            ["/api/routes/tick", {"job_id": "$job"}],
        ]
    yield [
        *find,
        ["/api/search/publish", {"job_id": "$job"}],
        ["/api/routes/start", {}],
        page,
        ["/api/search/start", {}],
        ["/api/search/page", {}],
        ["/api/apply", {"index": 0}],
        ["/api/state", {}],
    ]
    yield [
        *find,
        ["/api/apply", {"index": 0}],
        ["/api/search/publish", {"job_id": "$job"}],
        *[["/api/apply", {"index": v}] for v in INTS + [9, 99]],
        ["/api/search/start", {"max_results": 0}],
        ["/api/apply", {"index": 1}],
    ]
    yield (
        [["/api/inventory", {"counts": {"straight": n}}] for n in range(205)]
        + [["/api/undo", {}]] * 202
        + [["/api/redo", {}]] * 201
        + [["/api/undo", {}], ["/api/unlimited", {"on": True}], ["/api/redo", {}]]
    )


if __name__ == "__main__":
    with open(sys.argv[1], "w", encoding="utf-8", newline="\n") as out:

        def write(name, steps):
            steps = [[p, b if isinstance(b, str) else {"revision": "$rev", **b}] for p, b in steps]
            out.write(json.dumps({"test": name, "start": None, "steps": steps}) + "\n")

        for i, (on, path, body) in enumerate(cases()):
            write(f"refusal {i} {path}", [*on, (path, body)])
        for i, steps in enumerate(dialogues()):
            write(f"dialogue {i}", steps)
