"""Shared frontend sources and one tested, unprivileged Pages build."""

import importlib.util
import re
import shutil
import tomllib
from pathlib import Path, PurePosixPath

import pytest

ROOT = Path(__file__).parents[1]
spec = importlib.util.spec_from_file_location("asset_build", ROOT / "webapp/build.py")
build = importlib.util.module_from_spec(spec)
spec.loader.exec_module(build)


@pytest.mark.parametrize("pages", [False, True])
def test_build_copies_external_sources_without_extracting_html(monkeypatch, tmp_path, pages):
    monkeypatch.setattr(build, "DIST", tmp_path)
    build.build_index(meta_csp=pages)
    html = (tmp_path / "index.html").read_text()
    assert "<script>" not in html and "<style>" not in html
    assert html.index('src="./boot.js?v=__V__" defer') < html.index(
        'src="./editor.js?v=__V__" defer'
    )
    assert 'href="./editor.css?v=__V__"' in html
    assert ('http-equiv="Content-Security-Policy"' in html) == pages
    for name in (*build.EDITOR_SCRIPTS, "editor.css"):
        assert (tmp_path / name).read_bytes() == build.text_bytes(
            ROOT / "src/duplotrain/static" / name
        )


@pytest.fixture()
def synthetic_runtime_build(monkeypatch, tmp_path):
    # A stamp and asset test; tests/test_engine.py looks at the engine itself.
    source = tmp_path / "source"
    shutil.copytree(ROOT / "src/duplotrain", source / "src/duplotrain",
                    ignore=shutil.ignore_patterns("__pycache__"))
    engine = tmp_path / "duplotrain.wasm"
    engine.write_bytes(b"\0asm synthetic test engine")
    dist = tmp_path / "dist"
    monkeypatch.setattr(build, "ROOT", source)
    monkeypatch.setattr(build, "DIST", dist)
    monkeypatch.setattr(build, "ENGINE", engine)
    monkeypatch.setattr(build.sys, "argv", ["build.py", "--pages"])
    return source, dist


def test_all_frontend_sources_change_the_stamp_and_rebuild_is_deterministic(
    synthetic_runtime_build,
):
    source, dist = synthetic_runtime_build
    build.main()
    before = {p.relative_to(dist): p.read_bytes() for p in dist.rglob("*") if p.is_file()}
    build.main()
    assert before == {p.relative_to(dist): p.read_bytes()
                      for p in dist.rglob("*") if p.is_file()}
    for name in (*build.EDITOR_SCRIPTS, "editor.css", "editor.html"):
        old = next(dist.glob("duplotrain-engine-*.wasm")).name
        asset = source / "src/duplotrain/static" / name
        asset.write_text(asset.read_text() + "\n")
        build.main()
        assert len(list(dist.glob("duplotrain-engine-*.wasm"))) == 1, name
        assert next(dist.glob("duplotrain-engine-*.wasm")).name != old, name
    assert "__V__" not in (dist / "index.html").read_text()


def test_another_engine_gets_another_name(synthetic_runtime_build):
    _source, dist = synthetic_runtime_build
    build.main()
    assert "MIT License" in (dist / "engine-licence.txt").read_text()
    old = next(dist.glob("duplotrain-engine-*.wasm")).name
    assert f'"./{old}"' in (dist / "worker.js").read_text()
    build.ENGINE.write_bytes(build.ENGINE.read_bytes() + b"!")
    build.main()
    assert [p.name for p in dist.glob("duplotrain-engine-*.wasm")] != [old]
    assert len(list(dist.glob("duplotrain-engine-*.wasm"))) == 1


def test_what_the_python_build_left_behind_goes(synthetic_runtime_build):
    _source, dist = synthetic_runtime_build
    (dist / "pyodide-0.27.7").mkdir(parents=True)
    for name in ("pyodide-0.27.7/pyodide.js", "adapter.py", "duplotrain-src-00000000.zip"):
        (dist / name).write_bytes(b"old")
    build.main()
    assert not any("pyodide" in p.name or p.suffix in (".py", ".zip") for p in dist.rglob("*"))


def test_every_asset_the_local_editor_serves_is_package_data():
    # An installed wheel's `duplotrain gui` serves these from the package.
    from duplotrain.gui import _EDITOR_ASSETS

    project = tomllib.loads((ROOT / "pyproject.toml").read_text())
    patterns = project["tool"]["setuptools"]["package-data"]["duplotrain"]
    served = ["static/editor.html", *("static" + path for path in _EDITOR_ASSETS)]
    missing = [name for name in served
               if not any(PurePosixPath(name).match(pattern) for pattern in patterns)]
    assert not missing, missing


def test_the_extras_keep_test_and_browser_installs_apart():
    project = tomllib.loads((ROOT / "pyproject.toml").read_text())
    extras = project["project"]["optional-dependencies"]
    assert any(dep.startswith("matplotlib") for dep in extras["test"])
    assert not any(dep.startswith(("matplotlib", "ruff")) for dep in extras["browser"])
    assert any(dep.startswith("playwright") for dep in extras["browser"])


def workflow_jobs():
    # Explicit job boundaries, rather than adding a YAML runtime dependency just
    # for this structural regression. GitHub validates the actual workflow syntax.
    text = (ROOT / ".github/workflows/app-check.yml").read_text()
    parts = re.split(r"^  ([\w-]+):\n", text.split("jobs:\n", 1)[1], flags=re.MULTILINE)
    return text, dict(zip(parts[1::2], parts[2::2], strict=True))


def test_ci_builds_once_tests_same_artifact_and_never_rebuilds_with_deploy_permissions():
    text, jobs = workflow_jobs()
    assert text.count("run: ruff check") == 1
    # The page's tests and those that ask the program built from desktop/.
    assert text.count("run: node --test") == 2
    assert text.count("run: python webapp/build.py") == 1
    assert "--pages" in jobs["build"]
    assert "pages: write" not in jobs["build"]
    assert "id-token: write" not in jobs["build"]
    assert "artifact_id: ${{ steps.bundle.outputs.artifact_id }}" in jobs["build"]
    assert "artifact-ids: ${{ needs.build.outputs.artifact_id }}" in jobs["browser"]
    assert "EXPECTED_SHA256: ${{ needs.build.outputs.sha256 }}" in jobs["browser"]
    assert "filter='data'" in jobs["browser"]
    deploy = jobs["deploy"]
    assert ("needs: [quality, python, base-install, engine, program, build, browser, "
            "browser-node]") in deploy
    assert "github.event_name != 'pull_request' && github.ref == 'refs/heads/main'" in deploy
    assert "actions/checkout@" not in deploy
    # Its one command checks the artifact: nothing from the repository runs there.
    assert deploy.count("run:") == 1
    assert ('run: echo "$EXPECTED_SHA256  verified-bundle/artifact.tar" | '
            'sha256sum --check --strict') in deploy
    assert "artifact-ids: ${{ needs.build.outputs.artifact_id }}" in deploy
    assert "EXPECTED_SHA256: ${{ needs.build.outputs.sha256 }}" in deploy
    assert deploy.index("sha256sum") < deploy.index("actions/deploy-pages@")
    assert "actions/deploy-pages@" in deploy


def test_ci_keeps_three_pythons_both_browsers_and_minimal_install():
    _, jobs = workflow_jobs()
    assert "python: ['3.12', '3.13', '3.14']" in jobs["python"]
    assert "browser: [chromium, webkit]" in jobs["browser"]
    assert "DUPLOTRAIN_REQUIRE_BROWSER: '1'" in jobs["browser"]
    # Without this the WebKit offline tests would skip unnoticed; a lost
    # DUPLOTRAIN_STATIC_DIST fails the built-app tests already (CI sets CI=true).
    assert ("DUPLOTRAIN_TEST_SYSTEM_CA: ${{ matrix.browser == 'webkit' && '1' || '0' }}"
            in jobs["browser"])
    assert "-m 'not browser'" in jobs["python"]
    assert 'find_spec(\'matplotlib\') is None' in jobs["base-install"]
    assert 'duplotrain solve' in jobs["base-install"]


def test_deferred_scripts_match_the_build_allowlist_and_single_snapshot_owner():
    static = ROOT / "src/duplotrain/static"
    html = (static / "editor.html").read_text()
    names = re.findall(r'<script src="\./([^"?]+)" defer></script>', html)
    assert tuple(names) == build.EDITOR_SCRIPTS
    sources = [(static / name).read_text() for name in names]
    assert sum(source.count("let S = null;") for source in sources) == 1
    assert sum(source.count('document.addEventListener("DOMContentLoaded"')
               for source in sources) == 1


def test_moving_bytes_between_frontend_files_changes_the_stamp(synthetic_runtime_build):
    source, dist = synthetic_runtime_build
    build.main()
    old = next(dist.glob("duplotrain-engine-*.wasm")).name
    static = source / "src/duplotrain/static"
    first, second = (static / name for name in build.EDITOR_SCRIPTS[:2])
    text = first.read_text()
    first.write_text(text[:-1])
    second.write_text(text[-1] + second.read_text())
    build.main()
    assert next(dist.glob("duplotrain-engine-*.wasm")).name != old
