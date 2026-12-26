"""The built page runs under a strict policy; the workflows get no more rights than they need."""

import importlib.util
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).parents[1]
spec = importlib.util.spec_from_file_location("secure_build", ROOT / "webapp" / "build.py")
build = importlib.util.module_from_spec(spec)
spec.loader.exec_module(build)


def test_a_file_that_is_no_engine_preserves_the_existing_dist(monkeypatch, tmp_path):
    dist = tmp_path / "dist"
    dist.mkdir()
    (dist / "index.html").write_text("the last good build")
    broken = tmp_path / "duplotrain.wasm"
    broken.write_bytes(b"version https://git-lfs.github.com/spec/v1")
    monkeypatch.setattr(build, "DIST", dist)
    monkeypatch.setattr(build, "ENGINE", broken)
    monkeypatch.setattr(build.sys, "argv", ["build.py"])
    with pytest.raises(SystemExit, match="not a WebAssembly file"):
        build.main()
    assert [p.name for p in dist.iterdir()] == ["index.html"]
    assert (dist / "index.html").read_text() == "the last good build"


WORKFLOWS = ROOT / ".github" / "workflows"
#: The one job allowed a write scope: it publishes the tested Pages artifact.
DEPLOY_SCOPES = {("app-check.yml", "deploy"): {
    "contents": "read", "pages": "write", "id-token": "write"}}


def workflow_files():
    files = sorted(path for path in WORKFLOWS.iterdir() if path.is_file())
    # GitHub runs every .yml and .yaml file here; nothing else may hide in it.
    assert files and all(path.suffix in (".yml", ".yaml") for path in files), files
    return files


def permission_blocks(text):
    """``{owner: scopes}`` for every ``permissions:`` key, owner None for the workflow.

    A block mapping becomes a dict; an inline value (``write-all``, ``{...}``) its
    text. A structural scan rather than a YAML runtime dependency: a key found
    anywhere but at workflow or job level is reported under its line.
    """
    found, section, job = {}, None, None
    lines = text.splitlines()
    for number, line in enumerate(lines):
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        indent = len(line) - len(line.lstrip(" "))
        key, _, value = line.strip().partition(":")
        if indent == 0:
            section = key
        elif indent == 2 and section == "jobs":
            job = key
        if key.strip("'\"") != "permissions":
            continue
        owner = (None if indent == 0 else job if indent == 4 and section == "jobs"
                 else f"line {number + 1}")
        assert owner not in found, f"permissions repeated for {owner}"
        value = value.split(" #", 1)[0].strip()
        if value:
            found[owner] = value
            continue
        scopes = {}
        for inner in lines[number + 1:]:
            if inner.strip() and len(inner) - len(inner.lstrip(" ")) <= indent:
                break
            if inner.strip() and not inner.lstrip().startswith("#"):
                scope, _, level = inner.strip().partition(":")
                scopes[scope.strip()] = level.split(" #", 1)[0].strip().strip("'\"")
        found[owner] = scopes
    return found


def test_the_page_policy_allows_no_inline_styles_and_the_page_needs_none():
    # Styles live in editor.css; the scripts' CSSOM writes stay allowed.
    assert "'unsafe-inline'" not in build._CSP and "data:" not in build._CSP
    html = (ROOT / "src" / "duplotrain" / "static" / "editor.html").read_text(encoding="utf-8")
    assert not re.search(r"\sstyle=|<style", html)


def test_workflows_use_read_only_tokens_and_immutable_actions():
    for path in workflow_files():
        workflow = path.read_text()
        blocks = permission_blocks(workflow)
        # The token is read-only by default, at the workflow level...
        assert blocks.get(None) == {"contents": "read"}, path
        # ...and no job widens it, save the one deploy job, exactly as reviewed.
        for owner, scopes in blocks.items():
            if owner is None:
                continue
            expected = DEPLOY_SCOPES.get((path.name, owner))
            if expected is not None:
                assert scopes == expected, (path, owner)
            else:
                assert isinstance(scopes, dict) and set(scopes.values()) <= {"read", "none"}, (
                    path, owner, scopes)
        assert "pull_request_target" not in workflow and "workflow_run" not in workflow, path
        actions = re.findall(r"uses:\s*([^\s]+)", workflow)
        assert actions, path
        # An action of this repository comes with the checkout, whatever commit that is.
        assert all(re.fullmatch(r"\./\.github/actions/[\w-]+|[\w.-]+/[\w./-]+@[0-9a-f]{40}", action)
                   for action in actions), path
        assert workflow.count("persist-credentials: false") == sum(
            action.startswith("actions/checkout@") for action in actions
        ), path
    assert DEPLOY_SCOPES.keys() <= {(path.name, owner) for path in workflow_files()
                                    for owner in permission_blocks(path.read_text())}


def test_lean_installer_is_versioned_verified_and_not_piped_to_shell():
    workflow = (ROOT / ".github/workflows/state-law-check.yml").read_text()
    assert "elan/master/" not in workflow
    assert not re.search(r"\|\s*(?:ba)?sh(?:\s|$)", workflow)
    assert "sha256sum --check --strict" in workflow
    assert workflow.index("sha256sum --check --strict") < workflow.index("./elan-init")
    assert "--default-toolchain none" in workflow
    assert "set -euo pipefail" in workflow
