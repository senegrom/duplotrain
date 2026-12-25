"""The web app's engine (engine/duplotrain.wasm) must answer every request as Python does.

The Python package is the reference: whoever changes what the editor answers has to
change the engine too (engine/README.md), or these tests fail.
"""

import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).parents[1]
TOOLS = ROOT / "tests/engine"
WASM = ROOT / "engine/duplotrain.wasm"


def _build_script():
    spec = importlib.util.spec_from_file_location("build_engine", ROOT / "scripts/build_engine.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_the_engine_was_built_from_these_sources():
    facts = json.loads((ROOT / "engine/duplotrain.json").read_text(encoding="utf-8"))
    assert facts["wasm"] == hashlib.sha256(WASM.read_bytes()).hexdigest()
    assert facts["sources"] == _build_script().source_digest(), (
        "engine/*.blood changed: run scripts/build_engine.py")


@pytest.mark.skipif(sys.version_info < (3, 14), reason=(
    "Python 3.14 is the reference: older ones word two refusals of broken requests differently"))
@pytest.mark.parametrize("traces", [
    ["refusals.py"],
    ["features.py"],
    ["randoms.py", "1", "12", "25", "mixed"],
    ["randoms.py", "2", "8", "25", "search"],
], ids=["refusals", "features", "edits", "searches"])
def test_the_engine_answers_as_python_does(tmp_path, traces):
    node = shutil.which("node")
    if node is None:
        (pytest.fail if os.environ.get("CI") else pytest.skip)("Node is not installed")
    env = {**os.environ, "PYTHONPATH": os.pathsep.join([str(ROOT / "src"), str(TOOLS)]),
           "ENGINE": str(WASM)}
    env.pop("ONLY", None)  # golden.py would leave out the other traces

    def run(*command):
        done = subprocess.run(command, env=env, capture_output=True, text=True, encoding="utf-8")
        assert done.returncode == 0, done.stdout + done.stderr
        return done.stdout

    script, *options = traces
    run(sys.executable, str(TOOLS / script), str(tmp_path / "traces.jsonl"), *options)
    run(sys.executable, str(TOOLS / "golden.py"), str(tmp_path / "golden.jsonl"),
        str(tmp_path / "traces.jsonl"))
    told = run(node, str(TOOLS / "play.mjs"), str(TOOLS / "wasm-engine.mjs"),
               str(tmp_path / "golden.jsonl"))
    assert " 0 traces differ" in told and not told.startswith("0 traces")
