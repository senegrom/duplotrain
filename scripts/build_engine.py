"""Build the web app's track engine: engine/*.blood -> engine/duplotrain.wasm.

The compiled file is committed, because a visitor needs only that file and Blood is
a young language: neither CI nor a contributor to the Python package has to have it.
engine/duplotrain.json names the compiler and the digests of the sources and of the
file, and tests/test_engine.py fails when they no longer belong together.

Usage:  python scripts/build_engine.py [--blood PATH]

PATH is the Blood compiler, version 0.0.21 (default: $BLOOD, or ``blood`` on PATH).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ENGINE = Path(__file__).resolve().parent.parent / "engine"
VERSION = "0.0.21"
OPTIONS = ["--target", "wasm32-unknown-unknown", "--emit", "cdylib", "--opt", "2"]
#: A warm build can keep old code; and iPhones before iOS 16.4 have no SIMD.
SETTINGS = {"BLOOD_QUERY_V2_COLD": "1", "BLOOD_CPU": "-mno-simd128"}


def source_digest(folder: Path = ENGINE) -> str:
    """One digest over the package's files but its tests, by name and LF content."""
    digest = hashlib.sha256()
    sources = (p for p in folder.glob("*.blood")
               if p.is_file() and not p.name.endswith("_tests.blood"))
    for path in sorted([*sources, folder / "package.lock"]):
        payload = path.read_bytes().replace(b"\r\n", b"\n")
        digest.update(f"{path.name}\n{len(payload)}\n".encode() + payload)
    return digest.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description="Build engine/duplotrain.wasm")
    parser.add_argument("--blood", default=os.environ.get("BLOOD") or shutil.which("blood"))
    args = parser.parse_args()
    if not args.blood:
        raise SystemExit("no Blood compiler: pass --blood PATH or set $BLOOD")
    told = subprocess.run([args.blood, "--version"], capture_output=True, text=True, check=True)
    if VERSION not in told.stdout:
        raise SystemExit(f"the engine needs Blood {VERSION}, not {told.stdout.strip()}")
    with tempfile.TemporaryDirectory() as tmp:
        # The compiler keeps a store beside the sources: give it a folder of its own.
        work = Path(tmp) / "engine"
        shutil.copytree(ENGINE, work, ignore=shutil.ignore_patterns(
            "*.wasm", ".blood", "*_tests.blood"))
        sources = source_digest(work)  # of what is compiled, whatever is edited meanwhile
        subprocess.run([args.blood, "build", "duplo.web", *OPTIONS, "-o", "engine.wasm"],
                       cwd=work, env={**os.environ, **SETTINGS}, check=True)
        wasm = (work / "engine.wasm").read_bytes()
    (ENGINE / "duplotrain.wasm").write_bytes(wasm)
    facts = {"blood": VERSION, "options": " ".join(OPTIONS), "cpu": SETTINGS["BLOOD_CPU"],
             "sources": sources, "wasm": hashlib.sha256(wasm).hexdigest()}
    (ENGINE / "duplotrain.json").write_text(json.dumps(facts, indent=2) + "\n",
                                           encoding="utf-8", newline="\n")
    print(f"wrote {ENGINE / 'duplotrain.wasm'} ({len(wasm) / 1e3:.0f} kB)")


if __name__ == "__main__":
    sys.exit(main())
