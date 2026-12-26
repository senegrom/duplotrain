"""The Python engine with its clock and its chance taken away: import before asking it anything."""

import importlib.util
import itertools
import math
import os
import types

# The C libraries differ in the last bit of three sines, which can change the order of equally
# good layouts. The engine has those of musl on every machine (engine/trig.blood).
_SINES = {math.radians(45.0): 0.7071067811865475, math.radians(240.0): -0.8660254037844385,
          math.radians(30) * 9 / 14: 0.33027906195516704}
_sin = math.sin
math.sin = lambda x: _SINES.get(x) or _sin(x)

import duplotrain.editor as editor  # noqa: E402
import duplotrain.editor_routes as routes  # noqa: E402
import duplotrain.editor_search as search  # noqa: E402


class Clock:
    seconds = 1000.0  # only a "clock" step of a trace moves it; a tick always takes its 32 events


search.time = routes.time = types.SimpleNamespace(
    monotonic=lambda: Clock.seconds, perf_counter=lambda: 0.0
)
_jobs, _engines = itertools.count(1), itertools.count(1)
search.uuid = routes.uuid = types.SimpleNamespace(
    uuid4=lambda: types.SimpleNamespace(hex=f"b{next(_jobs):031x}")
)
editor.secrets = types.SimpleNamespace(token_hex=lambda n: f"a{next(_engines):015x}")


def adapter():
    """A new engine, as a fresh page would get it."""
    path = os.path.join(os.path.dirname(__file__), "adapter.py")
    spec = importlib.util.spec_from_file_location("frozen_adapter", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
