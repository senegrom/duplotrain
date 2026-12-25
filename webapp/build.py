"""Build the static duplotrain web app into webapp/dist/.

Output layout (everything self-hosted, no third-party requests at runtime):

    dist/
      index.html                    the editor, with boot.js injected
      editor*.js / editor.css       the editor's scripts and style
      boot.js / worker.js           the worker bridge and the engine worker
      duplotrain-engine-<stamp>.wasm  the track engine (engine/duplotrain.wasm), content-stamped
      engine-licence.txt            the licence of the library compiled into it
      service-worker.js             the opt-in offline copy
      icons/, manifest.webmanifest  favicon and installed-app identity
      .htaccess                     the caching contract below, for Apache hosts

Caching contract: mutable names (html/js) are served ``no-cache`` so every visit
revalidates them (cheap 304s), while the content-stamped engine is immutable-cached
forever.  It MUST carry the stamp in its filename: under a flat name, an immutable
header would pin a stale engine in returning visitors' browsers.

The engine is a finished file: it is built from engine/*.blood by scripts/build_engine.py,
and tests/test_engine.py holds it against the Python package and against its sources.

Usage:  python webapp/build.py [--pages]

``--pages`` additionally embeds the policy as a ``<meta>`` tag for hosts that
cannot send response headers (GitHub Pages); the stamped asset names keep
such a host's fixed short cache safe.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WEBAPP = ROOT / "webapp"
DIST = WEBAPP / "dist"
#: The track engine, one WebAssembly file (see scripts/build_engine.py).
ENGINE = ROOT / "engine" / "duplotrain.wasm"
#: The licence of what is compiled into it.
ENGINE_LICENCE = ROOT / "engine" / "LICENSE-blood.txt"

EDITOR_SCRIPTS = (
    "editor.js", "editor-geometry.js", "editor-projects.js", "editor-train.js",
    "editor-search.js", "editor-offline.js",
)

#: Static files the build does not copy: index.html is made from editor.html,
#: favicon.ico and apple-touch-icon.png answer only the local server's automatic
#: requests, and duplotrain-icon.svg is the source the icons are exported from; the
#: page links its icons under icons/.
NOT_SHIPPED = {"editor.html", "favicon.ico", "apple-touch-icon.png", "duplotrain-icon.svg"}


def text_bytes(path: Path) -> bytes:
    """A text file's bytes with LF newlines, whatever the checkout used.

    A Windows checkout with autocrlf would otherwise ship CRLF sources and give
    the same commit a different content stamp from the Linux CI build.
    """
    return path.read_bytes().replace(b"\r\n", b"\n")


#: Static assets shipped as text, so with LF newlines (see ``text_bytes``).
TEXT_SUFFIXES = (".js", ".css", ".webmanifest")


def framed(name: str, payload: bytes) -> bytes:
    """One part of a content digest, framed by its name and length.

    Bytes moving from one part to the next still change the digest.
    """
    return f"{name}\n{len(payload)}\n".encode() + payload


#: The site serves apps under a strict CSP; this scoped override only adds what the
#: engine needs (wasm compilation) and keeps scripts external-only.
_CSP = (
    "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; "
    "style-src 'self'; img-src 'self'; font-src 'self'; "
    "connect-src 'self'; worker-src 'self'; object-src 'none'; "
    "base-uri 'self'; form-action 'self'; frame-ancestors 'none'; "
    "manifest-src 'self'; upgrade-insecure-requests"
)

#: The same policy for a <meta> tag: browsers ignore frame-ancestors there.
_META_CSP = _CSP.replace("frame-ancestors 'none'; ", "")
assert "frame-ancestors" not in _META_CSP and '"' not in _META_CSP

HTACCESS = """\
# duplotrain: the track engine needs 'wasm-unsafe-eval' to be compiled.
# Scripts and styles stay external and same-origin: no 'unsafe-inline' at all.
<IfModule mod_headers.c>
  Header always set Content-Security-Policy "__CSP__"

  # Mutable names (the page, scripts) revalidate on every visit so
  # engine fixes actually reach returning visitors; 304s make this cheap.
  # NEVER serve a flat-named artifact as immutable: it would pin a stale
  # engine in browser caches.
  Header set Cache-Control "no-cache"

  # Content-stamped artifacts may cache forever: a new build gets a new name.
  <FilesMatch "^duplotrain-engine-[0-9a-f]{8}\\.wasm$">
    Header set Cache-Control "public, max-age=31536000, immutable"
  </FilesMatch>
</IfModule>

AddType application/wasm .wasm
""".replace("__CSP__", _CSP)

def build_index(meta_csp: bool = False) -> None:
    """Copy the shared editor assets and inject the static worker boot script.

    JavaScript and CSS are normal source files, not fragments extracted from HTML.
    """
    static = ROOT / "src" / "duplotrain" / "static"
    html = text_bytes(static / "editor.html").decode("utf-8")
    boot_marker = "<!-- Worker boot is inserted here by the static build. -->"
    if html.count(boot_marker) != 1:
        raise SystemExit("editor.html needs one worker boot marker")
    html = html.replace(boot_marker, '<script src="./boot.js?v=__V__" defer></script>')
    for asset in (*EDITOR_SCRIPTS, "editor.css"):
        html = html.replace(f'./{asset}"', f'./{asset}?v=__V__"')
    html = html.replace(
        "<title>duplotrain editor</title>",
        "<title>duplotrain — DUPLO track designer</title>\n"
        '<meta name="description" content="Design LEGO DUPLO train track layouts and '
        'let an exact-arithmetic solver close the loop. Runs entirely in your browser."/>',
        1,
    )
    if meta_csp:
        charset = '<meta charset="utf-8">\n'
        if html.count(charset) != 1:
            raise SystemExit("editor.html changed shape; update webapp/build.py")
        html = html.replace(
            charset,
            charset + f'<meta http-equiv="Content-Security-Policy" content="{_META_CSP}">\n',
        )
    (DIST / "index.html").write_text(html, encoding="utf-8", newline="\n")
    (DIST / ".htaccess").write_text(HTACCESS, encoding="utf-8", newline="\n")
    # Commit raster exports so the static build and installed Python editor use
    # identical icons without needing image-rendering dependencies at build time.
    for source in sorted(static.rglob("*")):
        if not source.is_file() or source.relative_to(static).as_posix() in NOT_SHIPPED:
            continue
        dest = DIST / source.relative_to(static)
        dest.parent.mkdir(parents=True, exist_ok=True)
        if source.suffix in TEXT_SUFFIXES:
            dest.write_bytes(text_bytes(source))
        else:
            shutil.copy2(source, dest)
    print(f"wrote {DIST / 'index.html'}, editor assets and .htaccess")


def _stamp_file(source: Path, dest: Path, replacements: dict[str, str]) -> None:
    text = source.read_text(encoding="utf-8")
    for marker, value in replacements.items():
        if marker not in text:
            raise SystemExit(f"{source.name} lost its {marker} marker; fix webapp/")
        text = text.replace(marker, value)
    dest.write_text(text, encoding="utf-8", newline="\n")


def build_offline_worker(stamp: str, engine_name: str) -> None:
    """Embed a complete exact-byte manifest, not an open-ended runtime cache."""
    paths = ["index.html", "manifest.webmanifest", engine_name]
    paths += [f"{name}?v={stamp}" for name in (*EDITOR_SCRIPTS, "editor.css",
                                               "boot.js", "worker.js")]
    # The icons the source ships: dist is refreshed in place and may hold stale ones.
    static = ROOT / "src" / "duplotrain" / "static"
    paths += [p.relative_to(static).as_posix() for p in sorted((static / "icons").rglob("*"))
              if p.is_file()]
    assets = []
    for url in paths:
        payload = (DIST / url.split("?")[0]).read_bytes()
        assets.append({"url": url, "bytes": len(payload),
                       "sha256": hashlib.sha256(payload).hexdigest()})
    manifest = json.dumps(assets, separators=(",", ":"))
    # The offline cache is named by what the manifest serves: a change the stamp
    # does not cover (the page's CSP meta, title, web manifest or icons) must still
    # install as a new version rather than be taken for the installed one.
    version = hashlib.sha256(manifest.encode()).hexdigest()
    _stamp_file(WEBAPP / "service-worker.js", DIST / "service-worker.js", {
        "__BUILD__": stamp, "__VERSION__": version[:16], "__ASSETS__": manifest,
    })


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--pages", action="store_true",
        help="also embed the CSP as a <meta> tag (GitHub Pages cannot send headers)",
    )
    args = parser.parse_args()

    # Check the engine before changing an existing deployable build.
    engine = ENGINE.read_bytes()
    if engine[:4] != b"\0asm":
        raise SystemExit(f"{ENGINE} is not a WebAssembly file; run scripts/build_engine.py")

    # Refresh in place: OneDrive/Windows can hold transient locks, so overwrite
    # rather than rmtree. What an older build left behind goes.
    DIST.mkdir(parents=True, exist_ok=True)
    shutil.rmtree(DIST / "__pycache__", ignore_errors=True)

    build_index(meta_csp=args.pages)

    # Content-only stamp: the same commit yields the same name on every platform.
    digest = hashlib.sha256()

    def stamp_part(name: str, payload: bytes) -> None:
        digest.update(framed(name, payload))

    stamp_part("duplotrain.wasm", engine)
    for name in (*EDITOR_SCRIPTS, "editor.css", "editor.html"):
        stamp_part(name, text_bytes(ROOT / "src/duplotrain/static" / name))
    for name in ("boot.js", "worker.js", "service-worker.js"):
        stamp_part(name, text_bytes(WEBAPP / name))
    stamp = digest.hexdigest()[:8]

    for stale in (*DIST.glob("duplotrain-engine-*.wasm"), *DIST.glob("duplotrain-src*.zip"),
                  DIST / "adapter.py"):
        stale.unlink(missing_ok=True)
    for stale in DIST.glob("pyodide-*"):
        shutil.rmtree(stale, ignore_errors=True)
    engine_name = f"duplotrain-engine-{stamp}.wasm"
    (DIST / engine_name).write_bytes(engine)
    (DIST / "engine-licence.txt").write_bytes(text_bytes(ENGINE_LICENCE))
    print(f"wrote {DIST / engine_name} ({len(engine) / 1e3:.0f} kB)")

    index = (DIST / "index.html").read_text(encoding="utf-8")
    (DIST / "index.html").write_text(
        index.replace("__V__", stamp), encoding="utf-8", newline="\n"
    )

    _stamp_file(WEBAPP / "boot.js", DIST / "boot.js", {"__BUILD__": stamp})
    _stamp_file(WEBAPP / "worker.js", DIST / "worker.js", {"__ENGINE__": f"./{engine_name}"})

    build_offline_worker(stamp, engine_name)
    total = sum(f.stat().st_size for f in DIST.rglob("*") if f.is_file())
    print(f"dist ready: build {stamp}, {total / 1e6:.1f} MB total")


if __name__ == "__main__":
    sys.exit(main())
