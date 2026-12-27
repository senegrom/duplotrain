# The editor

The engine owns the session (the exact layout, its bounded history, owned pieces and
stones, sandbox mode, suggestions and revision) and answers every request
([engine/README.md](../engine/README.md)). It has two hosts. `duplotrain gui` is a
program with the engine compiled in: it serves the page on this computer and hands
the page's requests to the engine. The app in the browser runs the engine in a
worker, as the one file `engine/duplotrain.wasm`, which answers the same requests
with the same bytes.

HTML, CSS and JavaScript are source files in [`page/`](../page), the same for both
hosts: `editor.js` owns the API snapshot and the interaction state, and five
companion deferred scripts hold derived canvas and picking geometry, project and
backup presentation, train presentation, interactive jobs and offline controls; their
load order and the single DOMContentLoaded initialiser are part of the tested
contract.

The program has the page's files built in, as `desktop/page.blood`, and serves those
and no others: `node scripts/build-page.mjs` writes them anew after a change of the
page. The static build injects the worker bootstrap and stamps the bundle with the
content of the engine and of every editor source. Local hosting security and the
revision protocol are described in [security.md](security.md).

## History

Every edit commits the exact layout together with the owned track and stone counts
and the sandbox flag, so undo and redo restore all of them. The history holds at most
200 entries, each with a label the Undo and Redo buttons show; beyond that the oldest
entry becomes the start, so every remaining step undoes exactly the edit its label
names. A new edit clears redo; a no-op or rejected edit, such as clearing an empty
layout, submitting an unchanged count or a count the session refuses, keeps it.
Opening a project is one undoable change. A session recovered into an engine
(autosave on a fresh engine, a worker or server restart) starts a new history
instead: undoing it could only empty the engine, and autosave would then replace the
recovered checkpoint. Ctrl or Cmd+Z undoes, Shift+Ctrl or Cmd+Z and Ctrl+Y redo,
never inside a text input. Viewport and search settings are presentation, not
history, and history is not persisted across engine restarts.

## Picks, dialogs and selection

Endpoint picks, index-based dialogs, diagnostic highlights and train traces
are bound to the revision they were made at; a changed revision discards them,
while an armed piece or stone tool persists unless an edit was refused as stale,
which disarms it. Old placement indices are never
reused for a newly imported piece, and the keyboard selectors act on the
selected indices directly. When several pieces overlap under the pointer, a
click or the Remove tool opens a chooser that owns its allowed targets and its
selected target: confirmation checks the originating revision and engine, the
dialog identity and the selected option, does nothing while a request or job
runs, and any other tool invalidates an old dialog, as do a search or train
analysis when it starts and every publication of suggestions. Stones use the same chooser;
each option names the stone's piece, height and face or midpoint.
An armed piece shows red arrows only at the open ends it can join and at ends
that meet a mate: the state names each bridge connector's kind, the kinds each
palette variant joins and the pieces with a road plate, two of which cannot meet,
and any other end (a ramp's top for ordinary track, another road plate for a road
plate) turns grey. An open end's whole arrow is its target; where arrows run over
other ends' dots, a dot within reach names its own end.
Clicking an open end that meets another joins the two, a piece armed or not (a
piece attached there would overlap its mate); with no tool, any other open end
says what an open end is for. Tool guidance comes before any joint warning, which
returns once no tool is active.

## Drawing and picking

Pieces are painted and picked as elevation-ordered segments: climbing edges
are subdivided at 8 mm intervals (at most 256 per segment) so their order near
a crossing follows local height, flat chords stay whole, and equal heights follow
placement order. A piece is painted under the pointer where the quad of one of its
segments holds it, flat at the piece's ends as it is drawn, so a click beside a
joint picks the one piece painted there; within 14 px of a segment, or half the
piece's width, it is merely near, which counts only where nothing is painted, and
then for every piece that near: the nearest first, and of pieces as near as each
other the topmost. A piece's end is square to the heading of its connector there,
so two pieces that meet end on one line however their curves are sampled, and a
click on their joint picks one of them. (A previewed piece comes without its
connectors: its end is square to the heading nearest its last chord, the engine's
headings being 15 degrees apart and a sampled curve's last chord a degree off its
end; a chord more than three degrees off every heading keeps its own direction.)
A road plate is painted with
the rim that lies past each end of its track. The pieces that meet the plate there,
their track ending at the plate's height within the rim's reach of the plate's own
end, lie on that rim: where they share its floor they are painted after everything
else at the plate's height, however they climb to the plate, and keep their rails
(a flat piece is one fill, and is painted so as a whole; of a piece with routes at
several heights, only the route that ends there and what is of its height).
There a click picks the track, and on the rim beside it the plate. Track that only
crosses a plate is ordered by its height like any other, and a click on the two a
choice. A suggestion's ghost is laid once per level, the track that lies on a rim
with its plate: it is no denser where pieces of one level overlap, and track at
another height shows through where the two cross. One lazily built record per layout holds its world-space
segments, per-piece groups, paint batches and bounds, flat segments of one
piece share a fill and stroke, and repaints are coalesced into animation
frames. Hover hit-testing runs at most once per frame at the latest pointer
position, visits only the pieces whose bounds contain the pointer, and repaints
only when the hovered piece changes; clicks pick immediately. A right click or
the Remove tool removes the nearest stone mark, else the piece under the pointer,
through the same chooser when pieces overlap. Stone marks paint over the track,
and over each other in the order of their track's height. An armed stone goes to
the nearest connector face or midpoint of a straight within reach. A joint is a
face of two straights, and a stone at a face acts on trains running into it: of
places within a pixel as near, the one of the straight under the pointer takes
the stone, the side of the joint clicked on. The faces the layout joins are one
joint however much play a forced fit left between them: it is within reach where
either face is, and of its two faces the clicked straight's takes the stone though
the other is the nearer. Where
places at different heights are within reach, what is painted under the pointer
sets the height: a place is meant where its straight is painted there, where the
piece joined at it is, or one that ends on it at its height (a click just past a
face is on the piece that follows), and where the click is within 6 px of the place
itself, a face lying on the very edge of its piece. The nearest place at a height so meant takes the
stone; where more heights than one are meant, or stone marks at different heights
are painted over each other, the chooser lists each height's place, topmost
first. Where none is meant, on bare floor or on a piece that has nothing to do with
those places, the nearest place takes the stone, and places within a pixel as near
at other heights, a face shared in plan, are a choice too. Track is coloured
by its height above the layout's lowest track, as rendered pictures measure it.
This is a sampled 2D view, not a solid renderer or a collision model.

Conservative viewport bounds skip off-screen track batches and markers without
changing global paint order or picking. While the view or geometry keeps
changing (a pan, a zoom, new track) every frame paints the track directly. Once
a frame repeats, one reused offscreen surface holds the stable track while hover,
selection, train and constraint overlays change; geometry, view, viewport or
device-pixel-ratio changes invalidate it. The raster is limited to eight million
pixels (about 32 MB of RGBA data); larger canvases or hosts without a secondary
canvas use direct painting.

## Compact previews

Every candidate preview the engine sends is compact: it carries `format`
(`duplotrain-preview/1`), `base_revision`, `base_count` and `placements` with
drawing-only widths and sampled lines, and for a road plate how far it lies past its
connectors: the canvas paints it as long as Check layout takes it. The page draws the
first `base_count` placements of its state, which are the whole layout that was
searched, and the preview's own after them, and only while `base_revision` is the
state's revision. Exact candidate layouts stay in the session; drawing payloads are
never inputs to candidate application.

## Inventory

Owned counts of track and of loose action stones are edited in place. A
rejected submission restores the last confirmed count unless a newer draft has
been typed meanwhile, and redraws preserve focused inputs and unsubmitted text.
Sandbox mode lifts the limits for placing and searching; Check layout still
reports the shortages.

## Check layout

`/api/check` is a revision-checked, read-only report of open connectors and
incompatible joints (two ends that meet but cannot join among them), sampled overlaps
between non-neighbouring pieces under the solver's width, height and underpass rules,
shortages of track and action stones against the owned counts, and pieces the
catalogue marks provisional. Each finding focuses and highlights its pieces. Every
pair of pieces is compared: the boxes around them first, and their sampled discs only
where those come near each other. At most 200 overlapping pairs are reported, and
reaching that bound marks the check incomplete. A clean report is a model result at 8
mm sampling, not a physical-clearance guarantee, and manual layouts stay editable
whatever it says.

## Autosave

The editor saves the exact layout, the owned track and stone counts and the
sandbox flag in the browser's local storage after every change. Storage is keyed
by the app's directory, so its URL with and without `index.html` shares one
autosave and one list of local copies; an autosave an older editor kept under
the `index.html` spelling moves to that key, or becomes the local copy "Autosave
from index.html" when the directory already has one. A fresh engine restores
that session; a local server that is already running keeps its newer session,
and a tab that loses the race to restore a fresh engine shows what the other tab
restored and keeps autosaving. After a server restart the first tab to act
restores the newest confirmed session into the new server: its own, unless
another tab autosaved since this tab last did, in which case that checkpoint,
and it keeps autosaving from there: continuing that save, it is no longer
paused by it.
Checkpoints carry unique revisions and Web Locks serialise writes across tabs: a
tab that sees another writer pauses its autosave and asks you to export before
reloading, and redrawing or closing a stale tab never rewrites a newer
checkpoint. Without safe locking or storage the editor warns you to export
instead, and a storage or recovery error is shown without overwriting an
unreadable checkpoint. A saved session this editor cannot read, or its engine
refuses, keeps autosave off until you act on it, since a newer editor may read
it: its notice offers a download (a session file that Open project reads, or the
raw text of one that cannot be read) and a discard, which asks for confirmation,
deletes it only if no other tab has replaced it since, and turns autosave back on
for this tab's session. A restore that fails for another reason, such as a lost
connection, keeps the session without offering to discard it. Autosave is
device- and browser-local, not a backup: export JSON or save a project for a
portable copy.

## Projects and local copies

Export JSON keeps the `duplotrain-layout/1` format. A project
(`duplotrain-project/1`) adds a name, the complete `duplotrain-session/1`
snapshot and validated preferences: the viewport and the search settings
(added-piece limit, slop, reversing, and optional ranking, piece exclusions and
room/keep-out constraints). Opening validates everything before any
mutation, a slow file cannot replace a newer selection or adopt an intervening
revision, and the opener also accepts an emergency session download.

Local copies are append-only slots under the app's key with a random
identifier and a save timestamp; saving twice creates two copies, and the list
shows name, time, piece count and identifier, newest first, keeping unreadable
copies visible. Rename and delete act on the selected copy only, recheck its
exact bytes inside a per-slot Web Lock, and are refused where locks are
unavailable. A separate indicator reports whether the content, name, viewport
or search settings changed since the last project save or open in this tab; it
compares a cached session string with a small settings key and is refreshed on
explicit redraws, not on hover frames.
Autosave is independent of all of this, and local copies are not a backup
service.

## Recovery

When the engine fails, including a trap while it answers a request, the overlay offers downloads of the last confirmed
layout and session from this tab's own state, and a restart that creates a new
worker and restores a copy of that snapshot; responses from an old worker
generation are ignored, and a restart resets undo history and suggestions and
says so. Startup fails at once, naming the file, when a download fails or is
refused, and otherwise after a minute without a loading progress report;
outstanding calls time out after two minutes without a response. Every request is short: the editor's searches
and route analyses are interactive jobs that advance in brief ticks and pause
without restarting the worker ([search-jobs.md](search-jobs.md)).

## Interactive completion

Find more, Search harder, pause and resume, ranking, room and keep-out
rectangles and Close all gaps are described in [search-jobs.md](search-jobs.md),
with their limits and what a ranking or a bounded search does not prove.

## Test train

`/api/drive` runs the drive model from one selected inward start, offered only
on pieces that can hold a train (not on a buffer), with the
chosen initial switch positions (`train_switches` in the state lists the
choices, `switch_states` in the request selects them) for at most 10,000
steps; a run that needs more makes no verdict, coverage or terminal claim. The report gives the outcome, the traversals, the repeating cycle, the
reversals, the visited and unvisited drivable pieces, and a separate terminal
event (stop stone, buffer, open end or dead route) with the piece and port it
happened at. Play, Pause and Step walk the trace and highlight the current
piece; toggles highlight unvisited track and the repeating cycle. Changing the
start, a switch or the layout invalidates the trace. This is a piece-level
model of one start, not a physical simulation or a claim about every start.

Route analysis ([search-jobs.md](search-jobs.md#finding-and-checking-train-routes))
loads its best route or counterexample into these trace controls.

## Offline installation and updates

The browser-engine app offers **Make available offline** on HTTPS or localhost. It is
opt-in; simply opening the app does not install a service worker. The build emits a
manifest of the exact editor, engine, icon and manifest assets, including byte
lengths and SHA-256 digests. An offline version is named by a digest of what that
manifest serves, so a build whose served content differs installs as a new version
even where its build stamp is unchanged (the Pages CSP tag, the web manifest and the
icons are not part of the stamp). The engine is a committed file and text assets ship
with LF newlines, so one commit names one offline version on every build host. An
offline version is marked ready only after all resources verify and the completion
marker is written. A download fails once no bytes arrive for a minute, not when a
slow but steady link needs longer for the engine file. An installation cut short, by
a lost connection or the browser's time limit for one task, keeps the files it
verified and resumes from them, though each file must still arrive within that
five-minute limit (the engine needs about 35 kbit/s, a third of that where the host
compresses it); the page waits as long as the service worker reports that it is still
working, and a failed installation names its reason. Cached responses preserve the
build's CSP and MIME headers. Project/autosave data is not stored in these
application-code caches.

The status shows the loaded build and whether the complete corresponding version
is available. A check says when it finds nothing newer. An update, found by a
check or by the browser itself, even one already downloading when a tab opens,
installs as a verified waiting version without forcing activation or reloading
an unsaved design. Applying it requires confirmation,
rechecks readiness and waits for activation before reloading. Download a project
first: an explicit reload still resets in-memory undo and search progress.

A failed installation, failed digest or storage quota error does not replace an older
verified version or delete unrelated application caches; running out of space deletes
only the unfinished version. Versioned asset URLs keep old live tabs on coherent
resources: activating a version keeps the version that was active before it and every
version an open tab reports running, so a tab left open across several updates can
still restart its engine offline; the other older versions, such as a waiting update
that was superseded, are deleted. An open tab that does not answer within 1.5 seconds
(a page older than this handshake, a suspended tab), a tab that opens meanwhile, or a
reported build no complete version holds keeps every version for that activation.
Another version's unfinished installation is left alone until it has made no progress
for an hour, and then deleted. Browser eviction or missing entries can remove offline
availability, so readiness is checked and installation can be repaired online. This
is not a permanent storage guarantee or a substitute for portable project backups.
The local editor needs no network either, being a program of its own, and does not
install this browser service worker.

## Checks and deployment

The application workflow runs the Node tests of the page, the build scripts and the
workflows themselves; compiles the page's engine again and compares it with the
committed file; checks and tests both Blood packages on Linux, Windows and a Mac with
an Apple chip, builds the program there and asks it from outside; builds the Pages
bundle once as an immutable artifact; and runs the Chromium and WebKit browser suites
against that artifact, after verifying its digest, and against the program built for
Linux. The deploy job of the same run publishes that artifact
only after every gate passes on a push to `main` or a manual run there; it has no
checkout and no build step, and nothing is selected across workflows. Because the
Pages action selects the artifact by name, the deploy job first downloads it by the
build job's artifact ID and checks the same digest: a same-name upload from any other
job would carry a new ID, and the deploy would fail rather than publish it.

The ready-made programs on the release page come from a workflow of their own,
`programs.yml`. It builds the program for Windows, Linux and both kinds of Mac, so
that each needs nothing of the computer it runs on, tries every one of them on a
machine that did not build it, and publishes them when a version tag is pushed. For a
new version write its number into `desktop/package.blood` and into `VERSION` in
`desktop/commandline.blood` (a test compares the two), and start the workflow by hand
on `main`: then it builds and tries, but publishes nothing. Then push an annotated tag
such as `v0.2.0`, made with `git tag -a v0.2.0 -F notes.md`, whose message is a title,
an empty line and the release's text; Git leaves out its lines that begin with `#`. If
the tag names another version than the program does, is not annotated or has no text,
nothing is published.

The browser tests are Playwright's, for Node; any error that a page does not catch
fails them. `both.spec.mjs` holds what must work the same on the local editor and on
the built app. For the local editor a test starts the program itself and sets and
reads its session over its API, as another client does.

```sh
npm ci && npx playwright install chromium webkit
npx playwright test                       # or --project=chromium, --project=webkit
```

The program is the one built into the repository's folder, or the command line in
`DUPLOTRAIN`. The built app is the one in the folder `DUPLOTRAIN_STATIC_DIST`;
without it, which CI does not allow, the tests build one from the sources. They issue
the server's certificate with `openssl`, which must be on the PATH (Git for Windows
brings one). Where a browser or the program is missing the run fails and says what to
do; no test is skipped for that. WebKit skips the pinch, since only Chromium can be
sent two fingers, and the offline tests except on CI, as below.

The offline browser tests boot the built app in a fresh profile under the production
CSP. One installs the offline version, stops the resource server, reloads the real
engine from the cache and recovers the confirmed session. The other keeps a tab open
while a second tab installs and applies three updates through the editor's own
buttons, checks that the last activation kept the version active before it and the
open tab's and deleted the one between them, then stops the server and restarts the
first tab's engine from its own version. Chromium serves them over HTTP loopback.
WebKit needs HTTPS under that policy, so its variants run only on the disposable
GitHub-hosted runner, which installs a short-lived test CA by explicit opt-in
(`DUPLOTRAIN_TEST_SYSTEM_CA=1`) and removes it afterwards; elsewhere they are
skipped. `tests/browser/tls.mjs` and `tests/browser/offline.spec.mjs` give the
details.
