"use strict";
// Transport: the local `duplotrain gui` server answers over HTTP; the static web
// build (see webapp/) installs window.duplotrainApi, which asks an engine in a
// worker that answers the same. Checked at call time so either host works unmodified.
let apiBusy = false;
// The message of the request that failed last, as its caller shows it: a line that
// still shows it gives way when that request is asked again and answered.
let failedRequest = null;
async function send(path, body) {
  if (window.duplotrainApi) return window.duplotrainApi(path, body);
  const res = await fetch(path, {
    method: "POST", headers: {"Content-Type": "application/json"}, body: JSON.stringify(body),
  });
  const data = await res.json();
  if (!res.ok) {
    const error = new Error(data.error || res.statusText);
    error.code = data.code;
    error.state = data.state;
    error.refused = true;  // the engine answered and turned the request down
    throw error;
  }
  return data;
}
async function api(path, body, fromJob = false) {
  if (apiBusy) throw new Error("An action is still running; try again when it finishes.");
  // Between its ticks a search or route analysis still owns the session: another
  // action would change it or take the engine from the job's next tick.
  if (jobLoop && !fromJob) throw new Error("A search or route analysis is running; pause it first.");
  apiBusy = true;
  refreshBusy();
  try {
    if (path !== "/api/state") {
      // Capture the state and engine the user acted on; never fill in a newer
      // revision after an await. Preserve an explicit candidate revision as well.
      body = {revision: S && S.revision, ...(S?.instance ? {instance: S.instance} : {}), ...body};
    }
    return await send(path, body);
  } catch (error) {
    if (error.code === "stale_revision" && error.state) await adoptConflictState(error);
    failedRequest = error.message;  // adopting a state may have reworded it
    throw error; // Refresh only: never replay a stale deletion/attachment.
  } finally {
    apiBusy = false;
    refreshBusy();
  }
}
// One busy state for a single request or a whole engine job: a job's ticks must
// not flicker the controls (or let clicks through) between their requests.
function refreshBusy() { document.body.classList.toggle("busy", apiBusy || jobLoop); }
async function adoptConflictState(error) {
  const current = error.state;
  if (S?.snapshot && S.instance && current.instance !== S.instance && current.revision === 0) {
    // A restarted engine, such as a new local server on the same port, starts
    // empty. Restore the newest confirmed session there rather than adopting,
    // and autosaving over, the empty one: this tab's own, unless another tab
    // autosaved since this tab last did. If another tab restored first, adopt it.
    const newer = newerCheckpoint();
    try {
      S = await send("/api/restore", {data: newer?.snapshot || S.snapshot, revision: 0,
                                      instance: current.instance});
      // This tab now continues the session another tab saved: its save is this
      // tab's baseline, not a competing writer, and the autosave it paused is on again.
      if (newer) {
        savedCheckpoint = newer.raw; lastSavedSnapshot = JSON.stringify(newer.snapshot);
        if (autosavePaused) { autosavePaused = false; autosaveReady = true; }
      }
      error.message = (newer ? "The editor engine restarted; the session another tab saved last was " :
        "The editor engine restarted; this tab's last confirmed session was ") +
        "restored and undo history reset. Your last action was not applied.";
    } catch (restoreError) {
      if (restoreError.code !== "stale_revision" || !restoreError.state) {
        error.message = "The editor engine restarted and restoring this tab's session failed " +
          `(${restoreError.message}). Export JSON or reload before editing.`;
        return;
      }
      S = restoreError.state;
    }
    clearTransient();
  } else {
    // Another engine counts revisions afresh: nothing bound to this tab's
    // revision numbers (picks, selectors, traces) may carry over to its state.
    if (S?.instance && current.instance !== S.instance) clearTransient();
    S = error.state;
  }
  selectTool();
  selectedCandidate = null;
  preview = null;
  redraw();
}

// One API snapshot owner. The companion geometry, projects and train scripts
// read this state; successful API operations publish their new snapshot here.
let S = null;                 // last /api/state payload
let armed = null;             // {piece, entry, label, takes: kinds of open end it joins, plate}
let armedStone = null;        // stone id
let preview = null;           // candidate layout ghost
let pickMode = null;          // null | {stage: "grow"|"close", grow: [i,p]}
let view = { x: 0, y: 0, scale: 0.9 };
let fitted = false;
let deleting = false;
let selectedCandidate = null;
let hoveredCandidate = null;  // the card under the pointer keeps its ghost across ticks
let recoveryAttempted = false;
let autosaveReady = false;

// Tool changes are exclusive: a stone can never intercept an endpoint pick.
function selectTool({piece = null, stone = null, pick = null, remove = false} = {}) {
  closeOverlapPicker();
  armed = piece;
  armedStone = stone;
  pickMode = pick ? {...pick, revision: S && S.revision} : null;
  deleting = remove;
  const button = document.getElementById("delete-tool");
  button.classList.toggle("armed", remove);
  button.setAttribute("aria-pressed", String(remove));
}

// ---------- Checkpoint persistence ----------
// One editor answers at ".../" and at ".../index.html": storage is keyed by the
// directory, so both spellings share one autosave and one list of local copies.
const APP_PATH = location.pathname.replace(/\/index\.html$/, "/");
const STORAGE_KEY = "duplotrain-session/2:" + APP_PATH;
// Keys once named the exact path, so the index.html spelling kept its own autosave.
const INDEX_STORAGE_KEY = STORAGE_KEY + "index.html";
const CHECKPOINT_FORMAT = "duplotrain-checkpoint/1";
let savedCheckpoint = null;       // exact revision this tab read or last committed
let lastSavedSnapshot = null;     // ignore redraws and other non-mutating actions
let keptCheckpoint = null;        // {key, raw}: a stored session this tab could not restore
let autosavePaused = false;       // autosave is off because another tab saved, nothing else

function saveNotice(message, error = false) {
  const notice = document.getElementById("save-status");
  notice.textContent = message;
  notice.className = error ? "err" : "";
}

function pauseAutosave() {
  autosaveReady = false; autosavePaused = true;
  saveNotice("Another tab changed the saved session. Autosave paused here; " +
             "export JSON to keep this tab's work before reloading.", true);
}

function decodeCheckpoint(raw) {
  if (raw.length > 2 * 1024 * 1024) throw new Error("saved session is too large");
  const record = JSON.parse(raw);
  if (!record || record.format !== CHECKPOINT_FORMAT || typeof record.revision !== "string" ||
      !record.revision || record.revision.length > 128) {
    throw new Error("unrecognised checkpoint format");
  }
  const snapshot = record.snapshot;
  if (!snapshot || snapshot.format !== "duplotrain-session/1") {
    throw new Error("unrecognised session format");
  }
  return snapshot;
}

// The session another tab autosaved after this tab's last save or read, if any,
// with the stored record it came from.
function newerCheckpoint() {
  try {
    const raw = localStorage.getItem(STORAGE_KEY);
    return raw !== null && raw !== savedCheckpoint ? {raw, snapshot: decodeCheckpoint(raw)} : null;
  } catch (_error) { return null; } // unreadable: this tab's own session is all there is
}

// Fold the index.html spelling's autosave into this key: moved here when this key
// is empty, otherwise kept as a local project copy. An unreadable one stays put.
async function adoptIndexSpelling() {
  if (!navigator.locks || localStorage.getItem(INDEX_STORAGE_KEY) === null) return;
  // Old tabs at that spelling write it under its own lock; newer tabs under this one.
  await navigator.locks.request(INDEX_STORAGE_KEY, () => navigator.locks.request(STORAGE_KEY, () => {
    const raw = localStorage.getItem(INDEX_STORAGE_KEY);
    if (raw === null) return;
    if (localStorage.getItem(STORAGE_KEY) === null) localStorage.setItem(STORAGE_KEY, raw);
    else {
      let session;
      try { session = decodeCheckpoint(raw); } catch (_error) { return; }
      localStorage.setItem(PROJECT_PREFIX + crypto.randomUUID(), JSON.stringify({
        format: PROJECT_FORMAT, name: "Autosave from index.html", session, preferences: {}}));
    }
    localStorage.removeItem(INDEX_STORAGE_KEY);
  }));
  renderProjects();  // the list was drawn before recovery began
}

// Where to recover from when this key holds nothing: an index.html autosave that
// could not be moved.
function migrationSource() {
  const raw = localStorage.getItem(INDEX_STORAGE_KEY);
  return raw === null ? null : {key: INDEX_STORAGE_KEY, raw};
}

async function initializeRecovery() {
  let source = null, unreadable = false;
  const instance = S.instance;
  try {
    try { await adoptIndexSpelling(); } catch (_error) { /* left in place; read below */ }
    savedCheckpoint = localStorage.getItem(STORAGE_KEY);
    source = savedCheckpoint !== null ? {key: STORAGE_KEY, raw: savedCheckpoint} : migrationSource();
    if (source !== null) {
      let snapshot;
      try { snapshot = decodeCheckpoint(source.raw); }
      catch (error) { unreadable = true; throw error; }
      lastSavedSnapshot = JSON.stringify(snapshot);
      // A running local server is authoritative; restore only a fresh engine.
      if (S.revision === 0) S = await api("/api/restore", {data: snapshot});
    }
    autosaveReady = true;
  } catch (error) {
    // Another tab restored this same fresh engine first, and this tab now shows
    // what it restored; its own baseline still guards the checkpoint. A restarted
    // engine is no such case: what this tab adopted there proves nothing.
    if (error.code === "stale_revision" && error.state?.instance === instance) {
      autosaveReady = true;
      return;
    }
    // Never overwrite unreadable data, or fall back past a corrupt new save.
    autosaveReady = false;
    // Offer the choices only for a save this editor or its engine turned down;
    // after a transport or worker failure the save itself may well be fine.
    const refused = source !== null && (unreadable || (error.refused && error.code === undefined));
    saveNotice(`Recovery unavailable: ${error.message}. Existing save kept` + (refused ?
      " and autosave off. A newer editor may read it: download it before you discard it." :
      "; export new work."), true);
    if (refused) {
      keptCheckpoint = source;
      showDiscard(false);
      el("save-recovery").hidden = false;
    }
  }
}

// The kept session, decoded where possible: "Open project" reads that format.
function downloadKeptCheckpoint() {
  if (!keptCheckpoint) return;
  let session = null;
  try { session = decodeCheckpoint(keptCheckpoint.raw); } catch (_error) { /* raw */ }
  if (session) downloadJSON(session, "session-kept.json");
  else downloadText(keptCheckpoint.raw, "session-kept.txt");
}

function showDiscard(confirming) {
  el("save-discard").hidden = confirming;
  el("save-discard-confirm").hidden = el("save-discard-cancel").hidden = !confirming;
}

async function discardKeptCheckpoint() {
  const kept = keptCheckpoint;
  if (!kept) return;
  keptCheckpoint = null;
  el("save-recovery").hidden = true;
  if (!navigator.locks) {
    saveNotice("Safe autosave unavailable in this browser or connection; export JSON before closing.", true);
    return;
  }
  try {
    const discarded = await navigator.locks.request(STORAGE_KEY, () => {
      if (localStorage.getItem(kept.key) !== kept.raw) return false;
      localStorage.removeItem(kept.key);
      savedCheckpoint = localStorage.getItem(STORAGE_KEY);
      lastSavedSnapshot = null;
      autosaveReady = true;
      return true;
    });
    if (!discarded) {
      saveNotice("Another tab changed the saved session; reload to review it before editing here.", true);
      return;
    }
    await saveSession();
  } catch (_error) {
    autosaveReady = false;
    saveNotice("Autosave unavailable — export JSON before closing this page.", true);
  }
}

async function saveSession() {
  if (!autosaveReady || !S || !S.snapshot) return;
  // localStorage alone has no atomic compare-and-swap. All writers use the same
  // origin-scoped Web Lock, and recheck the checkpoint *inside* that lock.
  if (!navigator.locks) {
    autosaveReady = false;
    saveNotice("Safe autosave unavailable in this browser or connection; export JSON before closing.", true);
    return;
  }
  try {
    await navigator.locks.request(STORAGE_KEY, () => {
      if (!autosaveReady) return;
      if (localStorage.getItem(STORAGE_KEY) !== savedCheckpoint) {
        pauseAutosave();
        return;
      }
      // Read the latest state when this queued lock is granted, not an earlier
      // snapshot captured while another save was in flight.
      const snapshot = JSON.stringify(S.snapshot);
      if (savedCheckpoint !== null && snapshot === lastSavedSnapshot) {
        saveNotice("Autosaved on this device · Export JSON for a portable layout copy.");
        return;
      }
      const checkpoint = JSON.stringify({
        format: CHECKPOINT_FORMAT, revision: crypto.randomUUID(), snapshot: S.snapshot,
      });
      if (checkpoint.length > 2 * 1024 * 1024) throw new Error("session is too large to autosave");
      localStorage.setItem(STORAGE_KEY, checkpoint);
      savedCheckpoint = checkpoint;
      lastSavedSnapshot = snapshot;
      saveNotice("Autosaved on this device · Export JSON for a portable layout copy.");
    });
  } catch (_error) {
    autosaveReady = false;
    saveNotice("Autosave unavailable — export JSON before closing this page.", true);
  }
}

// No pagehide/unload write: an exiting stale tab must never replace a checkpoint.
// ---------- End checkpoint persistence ----------

let canvas, ctx;

function worldToScreen(x, y) {
  return [ (x - view.x) * view.scale + canvas.clientWidth / 2,
           -(y - view.y) * view.scale + canvas.clientHeight / 2 ];
}
function screenToWorld(sx, sy) {
  return [ (sx - canvas.clientWidth / 2) / view.scale + view.x,
           -(sy - canvas.clientHeight / 2) / view.scale + view.y ];
}

// Elevation colour scale, one hue band per bridge-crest level (76.8mm each):
// grey, amber, brick red, purple, indigo, glacier blue, snow at level six.
// Climbing pieces get the gradient along their run, so up- vs down-ramps and
// stacked climbs read at a glance.
const ELEV_STOPS = [
  [0.0, [185, 190, 196]],
  [76.8, [214, 164, 76]],
  [153.6, [196, 94, 69]],
  [230.4, [142, 79, 150]],
  [307.2, [86, 96, 178]],
  [384.0, [70, 150, 180]],
  [460.8, [225, 230, 238]],
];
function elevColor(z) {
  const s = ELEV_STOPS;
  if (z <= s[0][0]) return `rgb(${s[0][1].join(",")})`;
  for (let i = 1; i < s.length; i++) {
    if (z <= s[i][0]) {
      const t = (z - s[i - 1][0]) / (s[i][0] - s[i - 1][0]);
      const c = s[i - 1][1].map((a, j) => Math.round(a + t * (s[i][1][j] - a)));
      return `rgb(${c.join(",")})`;
    }
  }
  return `rgb(${s[s.length - 1][1].join(",")})`;
}

// Kinds of connector (pieces.PORT_KINDS) as the status names them.
const KIND_NAMES = {track: "ordinary track", ramp_top: "a ramp's top", arch_foot: "an arch's foot"};
// Can the armed piece join this open end of placement pl? Its connector kinds must
// mate, and two road plates cannot meet.
const armedTakes = () => armed.takes || ["track"];
const kindTaken = p => armedTakes().includes(p.kind || "track");
const takesEnd = (p, pl) => kindTaken(p) && !(armed.plate && pl.plate);
// Does open end (i, port) meet a mate (S.matable)? A click there joins the two.
const meetsMate = (i, port) => S.matable.some(pair => pair.some(e => e[0] === i && e[1] === port));
// An open end's arrow runs from its dot outward, longer as the view zooms in.
const MIN_ARROW = 16;  // px: an arrow zoomed far out
const arrowLength = () => Math.max(MIN_ARROW, 30 * view.scale);
function openEndScreenPos() {
  const out = [];
  if (!S) return out;
  S.layout.placements.forEach((pl, i) => {
    for (const p of pl.ports) {
      if (!p.open || p.sealed) continue;
      const [sx, sy] = worldToScreen(p.x, p.y);
      const rad = -p.deg * Math.PI / 180, len = arrowLength();
      out.push({ end: [i, p.port], x: sx, y: sy, tipX: sx + Math.cos(rad) * len, tipY: sy + Math.sin(rad) * len });
    }
  });
  return out;
}
// Distance from (px, py) to the segment from (ax, ay) to (bx, by), in screen pixels.
function segmentDistance(px, py, ax, ay, bx, by) {
  const dx = bx - ax, dy = by - ay;
  const t = Math.max(0, Math.min(1, ((px - ax) * dx + (py - ay) * dy) / (dx * dx + dy * dy || 1)));
  return Math.hypot(px - ax - t * dx, py - ay - t * dy);
}

// Stones clip onto level straights: a stone stands at its straight's height, read
// where the state's 2D midpoint is taken, from the drawn centreline.
function stoneHeight(pl) {
  const line = pl.lines?.[0];
  return line?.[line.length >> 1]?.[2] ?? 0;
}

function stoneMarkPositions() {
  // Screen positions of every stone mark: the draw loop and hit tests share them.
  const out = [];
  if (!S) return out;
  S.layout.placements.forEach((pl, i) => {
    (pl.stone_marks || []).forEach((mark, k) => {
      let wx = pl.mid[0], wy = pl.mid[1];
      if (mark.at !== null && pl.ports[mark.at]) {
        const port = pl.ports[mark.at];
        wx = port.x * 0.82 + pl.mid[0] * 0.18;
        wy = port.y * 0.82 + pl.mid[1] * 0.18;
      }
      const [sx, sy] = worldToScreen(wx, wy);
      const r = Math.max(6, 14 * view.scale);
      const oy = (k - ((pl.stone_marks.length - 1) / 2)) * r * 2.2;
      out.push({ placement: i, id: mark.id, at_port: mark.at, x: sx, y: sy + oy, r,
        z: stoneHeight(pl) });
    });
  });
  // Marks paint over all track, and over each other in the track's height order;
  // equal heights keep placement and within-piece order.
  return out.sort((a, b) => a.z - b.z || a.placement - b.placement);
}

// The stone marks a click means: the nearest within reach, or, where marks at
// different heights are painted over each other under the pointer, all of those,
// topmost first.
function stoneMarksAt(sx, sy) {
  const near = stoneMarkPositions().map(m => ({...m, d: Math.hypot(m.x - sx, m.y - sy)}))
    .filter(m => m.d < Math.max(16, m.r + 4));
  const stacked = near.filter(m => m.d < m.r).reverse();
  if (new Set(stacked.map(m => m.z)).size > 1) return stacked;
  return near.sort((a, b) => a.d - b.d).slice(0, 1);
}

function placementAt(sx, sy) {
  return placementsAt(sx, sy)[0]?.placement ?? null;
}

// Where a click puts an armed stone: the nearest connector face (the stone then acts
// only on trains running into it -- the reversing-terminator trick at a buffer) or
// midpoint of a piece that takes stones. When such places at different heights are in
// reach, what is painted under the pointer sets the height, as in track picking. A
// place is meant where its piece is painted there, where a piece painted there ends
// on it at its height (a click just past a face is on the piece that follows), and
// where the click is within STONE_HIT px of the place itself: a face lies on the very
// edge of its piece's paint. The nearest place at a height so meant takes the stone;
// where more heights than one are meant, each one's nearest place is offered, topmost
// first. Where none is, on bare floor or on a piece that has nothing to do with these
// places, the nearest place takes the stone, and places within a pixel as near at
// other heights, a face shared in plan, are a choice too: the order the pieces were
// laid in never decides between heights. A joint is a face of two pieces, and so two
// stones: of places within a pixel as near at one height, the one whose piece is under
// the pointer takes the stone, the side of the joint clicked on. The faces the layout
// joins are one joint however much play a forced fit left between them: it is in reach
// where either face is, the piece joined at a face follows it, and of its two faces the
// one of the straight under the pointer takes the stone though the other is the nearer.
const STONE_HIT = 6;
// The connector a connector is joined to, [placement, port], as the state's exact layout
// links them; null for an open one.
const jointLinks = new WeakMap();
function joinedTo(placement, port) {
  const links = S.snapshot?.layout?.links;
  if (!Array.isArray(links)) return null;
  let across = jointLinks.get(links);
  if (!across) {
    across = new Map();
    for (const [a, p, b, q] of links) { across.set(`${a}:${p}`, [b, q]); across.set(`${b}:${q}`, [a, p]); }
    jointLinks.set(links, across);
  }
  return across.get(`${placement}:${port}`) ?? null;
}
function stoneMountsAt(sx, sy) {
  if (!S) return [];
  const placements = S.layout.placements, mounts = [];
  const seen = p => { const [x, y] = worldToScreen(p.x, p.y); return {d: Math.hypot(x - sx, y - sy), x, y}; };
  placements.forEach((pl, placement) => {
    if (!pl.stone_ok) return;
    let best = null;
    const z = stoneHeight(pl);
    pl.ports.forEach(p => {
      const {d, x, y} = seen(p), to = joinedTo(placement, p.port);
      const other = to && placements[to[0]]?.ports?.find(q => q.port === to[1]);
      // A joint is in reach where either of its faces is.
      if (Math.min(d, other ? seen(other).d : Infinity) < 20 && (!best || d < best.d))
        best = {placement, at_port: p.port, d, z, x, y};
    });
    const [x, y] = worldToScreen(pl.mid[0], pl.mid[1]), d = Math.hypot(x - sx, y - sy);
    if (d < 28 && (!best || d < best.d)) best = {placement, at_port: null, d, z, x, y};
    if (best) mounts.push(best);
  });
  const painted = placementsAt(sx, sy).filter(hit => hit.painted).map(hit => placements[hit.placement]);
  const endsOn = (pl, face) => pl.lines.some(line => [line[0], line[line.length - 1]].some(end => {
    if (!end || Math.abs((end[2] || 0) - face.z) >= 0.05) return false;
    const [x, y] = worldToScreen(end[0], end[1]);
    return Math.hypot(x - face.x, y - face.y) < STONE_HIT;
  }));
  const follows = (pl, m) => m.at_port !== null && placements[joinedTo(m.placement, m.at_port)?.[0]] === pl;
  const meant = new Set(mounts.filter(m => m.d < STONE_HIT || painted.some(pl =>
    pl === placements[m.placement] || follows(pl, m) || endsOn(pl, m))).map(m => m.z));
  if (!meant.size) {
    const tie = Math.min(...mounts.map(m => m.d)) + 1;
    for (const m of mounts) if (m.d < tie) meant.add(m.z);
  }
  const nearest = z => {
    const places = mounts.filter(m => m.z === z).sort((a, b) => a.d - b.d), [first] = places;
    const across = first.at_port === null ? null : joinedTo(first.placement, first.at_port);
    // As near as the nearest: within a pixel of it, or the other face of its joint.
    const beside = m => m.d < first.d + 1 || (across !== null && m.placement === across[0] && m.at_port === across[1]);
    return places.find(m => beside(m) && painted.includes(placements[m.placement])) ?? first;
  };
  return [...meant].sort((a, b) => b - a).map(nearest);
}

function paint() {
  if (!ctx || !canvas) return;
  // The backing store follows the CSS size and the pixel ratio: a ratio change
  // alone (another monitor) resizes no element, and a page zoom can keep the
  // store's size while moving the drawing. A new size clears the canvas.
  const width = Math.floor(canvas.clientWidth * devicePixelRatio);
  const height = Math.floor(canvas.clientHeight * devicePixelRatio);
  if (canvas.width !== width || canvas.height !== height) {
    canvas.width = width; canvas.height = height;
  }
  ctx.setTransform(devicePixelRatio, 0, 0, devicePixelRatio, 0, 0);
  // Highlights leave round caps behind; a cached track sets none of its own.
  ctx.lineCap = "butt";
  ctx.clearRect(0, 0, canvas.clientWidth, canvas.clientHeight);
  if (!S) return;
  // faint 128mm grid
  ctx.lineWidth = 1;
  ctx.strokeStyle = "#e9e6df";
  const step = 128 * view.scale;
  if (step > 14) {
    const [wx0, wy0] = screenToWorld(0, canvas.clientHeight);
    const [wx1, wy1] = screenToWorld(canvas.clientWidth, 0);
    for (let gx = Math.floor(wx0 / 128) * 128; gx <= wx1; gx += 128) {
      const [sx] = worldToScreen(gx, 0);
      ctx.beginPath(); ctx.moveTo(sx, 0); ctx.lineTo(sx, canvas.clientHeight); ctx.stroke();
    }
    for (let gy = Math.floor(wy0 / 128) * 128; gy <= wy1; gy += 128) {
      const [, sy] = worldToScreen(0, gy);
      ctx.beginPath(); ctx.moveTo(0, sy); ctx.lineTo(canvas.clientWidth, sy); ctx.stroke();
    }
  }
  drawFloorConstraints();
  drawBaseTrack(S.layout);
  const ghost = previewPlacements(preview);
  if (ghost) drawLayout({placements: ghost}, true);

  // action stones (mid-piece, or pulled toward the port face they guard)
  for (const {id, x, y, r} of stoneMarkPositions()) {
    if (!screenBoundsVisible(x, y, x, y, r + 3)) continue;
    ctx.beginPath();
    ctx.arc(x, y, r, 0, 7);
    ctx.fillStyle = (S.stones.catalog[id] || {}).color || "#888";
    ctx.fill();
    ctx.lineWidth = 2;
    ctx.strokeStyle = "#ffffff";
    ctx.stroke();
    if (id === "stone_direction" && r > 7) {
      ctx.fillStyle = "#fff";
      ctx.font = `${r}px system-ui`;
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText("↔", x, y + 1);
    }
  }

  // joints + open-end arrows (+ sealed buffer faces)
  S.layout.placements.forEach((pl, i) => {
    for (const p of pl.ports) {
      const [sx, sy] = worldToScreen(p.x, p.y);
      if (!screenBoundsVisible(sx, sy, sx, sy, Math.max(45, 40 * view.scale))) continue;
      if (p.sealed) {
        const rad = -p.deg * Math.PI / 180;
        const bx = Math.cos(rad + Math.PI / 2), by = Math.sin(rad + Math.PI / 2);
        const w = Math.max(8, 26 * view.scale);
        ctx.strokeStyle = "#8c1d18";
        ctx.lineWidth = 5;
        ctx.beginPath();
        ctx.moveTo(sx - bx * w, sy - by * w);
        ctx.lineTo(sx + bx * w, sy + by * w);
        ctx.stroke();
      } else if (!p.open) {
        ctx.fillStyle = "#4d5359";
        ctx.beginPath(); ctx.arc(sx, sy, 2.5, 0, 7); ctx.fill();
      } else {
        const picked = pickMode && pickMode.grow && pickMode.grow[0] === i && pickMode.grow[1] === p.port;
        const rad = -p.deg * Math.PI / 180;
        // Grey: the armed piece cannot join this end (a ramp's top, say), nor
        // does the end meet a mate it would join.
        const color = picked ? "#2f6fdb"
          : armed && !takesEnd(p, pl) && !meetsMate(i, p.port) ? "#a7adb3" : "#d0342c";
        ctx.strokeStyle = color;
        ctx.fillStyle = color;
        ctx.lineWidth = 2.5;
        const len = arrowLength();
        const ex = sx + Math.cos(rad) * len, ey = sy + Math.sin(rad) * len;
        ctx.beginPath(); ctx.moveTo(sx, sy); ctx.lineTo(ex, ey); ctx.stroke();
        ctx.beginPath();
        ctx.arc(sx, sy, 5.5, 0, 7); ctx.fill();
        ctx.beginPath();
        ctx.moveTo(ex, ey);
        ctx.lineTo(ex + Math.cos(rad + 2.6) * 8, ey + Math.sin(rad + 2.6) * 8);
        ctx.lineTo(ex + Math.cos(rad - 2.6) * 8, ey + Math.sin(rad - 2.6) * 8);
        ctx.closePath(); ctx.fill();
      }
    }
  });
  drawHighlights();
  if (S.layout.placements.length === 0) {
    ctx.fillStyle = "#7a828a";
    ctx.font = "15px system-ui";
    ctx.textAlign = "center";
    ctx.fillText("Choose a piece, then tap or click the floor.",
                 canvas.clientWidth / 2, canvas.clientHeight / 2, canvas.clientWidth - 24);
  }
}

function fitView(placements = S && S.layout.placements) {
  if (!placements || !placements.length) { view = { x: 0, y: 0, scale: 0.9 }; return; }
  let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
  for (const pl of placements)
    for (const line of pl.lines)
      for (const [x, y] of line) {
        x0 = Math.min(x0, x); x1 = Math.max(x1, x);
        y0 = Math.min(y0, y); y1 = Math.max(y1, y);
      }
  // The toolbar lies over the top of the canvas, two rows of buttons on a phone, and
  // the hint over its foot, two lines of text there: the track is framed in what
  // shows between them, at least half the canvas under the toolbar and half of
  // that above the hint.
  const bar = el("toolbar"), hint = el("hint"), height = canvas.clientHeight;
  const covered = Math.min(height / 2, bar.offsetTop + bar.offsetHeight || 0);
  // 90 mm around the track, and on screen never less than an arrow zoomed far out
  // reaches beyond its end.
  const pad = 180, edge = 2 * (MIN_ARROW + 2);
  // The hint shows the track through and lets taps pass, the toolbar does neither:
  // a track too tall for the band at the smallest zoom takes the hint's strip back,
  // as much of it as it needs, before any of it goes under the toolbar.
  const foot = Math.max(0, Math.min((height - covered) / 2,
                                    hint.offsetHeight ? height - hint.offsetTop : 0,
                                    height - covered - (MIN_SCALE * (y1 - y0) + edge)));
  const fit = (pixels, extent) =>
    Math.min(pixels / (extent + pad), extent ? (pixels - edge) / extent : Infinity);
  view.scale = clampScale(Math.min(fit(canvas.clientWidth, x1 - x0),
                                   fit(height - covered - foot, y1 - y0), 1.6));
  view.x = (x0 + x1) / 2; view.y = (y0 + y1) / 2 + (covered - foot) / 2 / view.scale;
}

// Fit the view to *placements* where part of them lies outside the canvas or under the
// toolbar over its top; a view that shows all of them stays as it is.
function frameWhole(placements) {
  if (!placements) return;
  const bar = el("toolbar"), top = bar.offsetTop + bar.offsetHeight || 0;
  const shown = placements.every(pl => {
    const half = pl.width / 2 * view.scale;
    return pl.lines.every(line => line.every(([x, y]) => {
      const [sx, sy] = worldToScreen(x, y);
      return sx >= half && sx <= canvas.clientWidth - half && sy >= top + half && sy <= canvas.clientHeight - half;
    }));
  });
  if (!shown) { fitView(placements); fitted = true; }
}

// ---------- UI wiring ----------
function el(id) { return document.getElementById(id); }
const on = (id, action) => el(id).addEventListener("click", action);

function status(msg, cls) {
  const s = el("status");
  s.textContent = msg;
  s.className = cls || "";
}

function refreshStatus() {
  if (!S) return;
  const n = S.layout.placements.length;
  const opens = S.open_ends.length;
  const issues = S.layout.joint_issues || [];
  if (pickMode) {
    status(pickMode.stage === "grow" ? "Pick the end to GROW from (click a red arrow)"
                                     : "Now pick the end to CLOSE onto");
  } else if (deleting) {
    status("Remove tool — tap a stone or piece. Undo restores it.");
  } else if (armedStone) {
    const info = S.stones.catalog[armedStone];
    status(`${info.name} armed — click a straight to clip it on (or off).`);
  } else if (S.layout.exactly_closed && n) {
    // A closed layout has no red arrow for an armed piece.
    status(`Connectors closed — use Check layout for overlaps and stock. ${n} pieces, ${S.layout.size_cm[0]} × ${S.layout.size_cm[1]} cm`, "closed");
  } else if (armed) {
    // An end that meets a mate joins it on a click; the others take the armed piece.
    const ends = S.layout.placements.flatMap((pl, i) =>
      pl.ports.filter(p => p.open && !p.sealed && !meetsMate(i, p.port)).map(p => [p, pl]));
    const joins = S.matable.length ? " Ends that meet join on a click." : "";
    status(`${armed.pieceName} — ${armed.label} armed. ` +
           (!n ? "Click anywhere to place it."
             : ends.some(([p, pl]) => takesEnd(p, pl)) ? "Click a red arrow to attach." + joins
             : !ends.length && joins ? "Every open end meets another: click one to join them."
             : ends.some(([p]) => kindTaken(p)) ? "No open end takes it: two road plates cannot meet." + joins
             : `No open end takes it: it joins only ${armedTakes().map(k => KIND_NAMES[k] ?? k).join(" or ")}.` + joins));
  } else if (issues.length) {
    // After any tool's guidance: the warning stays in place until the joints change.
    const first = issues[0];
    const forced = issues.every(joint => joint.problems.length === 1 &&
                                         joint.problems[0] === "planar gap");
    const gap = issues.reduce((sum, joint) => sum + joint.gap_mm, 0);
    const detail = [first.problems.join(", ")];
    if (first.height_mm) detail.push(`height difference ${first.height_mm.toPrecision(4)} mm`);
    if (first.heading_error_deg) detail.push(`heading error ${first.heading_error_deg}°`);
    status((!S.layout.closed ? `${opens} open end(s). ` : forced
              ? "Fully linked, but not exactly closed. " : "Fully linked, but some joints have problems. ") +
           (forced ? `Forced fit: ${gap.toPrecision(4)} mm total planar gap; physical fit not verified. `
                   : "Incompatible joints. ") +
           `${issues.length} joint(s) need attention. ` +
           `Joint #${first.a[0] + 1} ↔ #${first.b[0] + 1}: ${detail.join("; ")}.`, "err");
  } else {
    status(n ? `${n} pieces, ${opens} open end(s), ${S.layout.size_cm[0]} × ${S.layout.size_cm[1]} cm`
             : "Empty floor. Arm a piece to begin.");
  }
  el("solve").disabled = jobLoop || opens < 2;
  el("undo").disabled = jobLoop || !S.can_undo;
  el("redo").disabled = jobLoop || !S.can_redo;
  el("undo").title = S.undo_label ? `Undo ${S.undo_label}` : "Nothing to undo";
  el("redo").title = S.redo_label ? `Redo ${S.redo_label}` : "Nothing to redo";
}

// Retain controls while their catalogue structure is unchanged. In particular,
// redrawing geometry must not discard focus or an unsubmitted inventory value.
let paletteKey = null, setKey = null, stoneKey = null, candidateKey = null;
let paletteRows = [], stoneRows = [], candidateRows = [];

function renderPalette() {
  const key = JSON.stringify(S.palette);
  if (key !== paletteKey) {
    const pal = el("palette");
    pal.replaceChildren();
    paletteRows = S.palette.map(piece => {
      const div = document.createElement("div");
      div.className = "piece";
      div.dataset.pieceId = piece.id;
      const row = document.createElement("div");
      row.className = "row";
      const name = document.createElement("span");
      name.className = "name";
      name.textContent = piece.name + (piece.provisional ? " ⚠" : "");
      const count = document.createElement("span");
      count.className = "count";
      const label = document.createElement("span");
      const input = document.createElement("input");
      input.type = "number"; input.min = 0; input.max = 10000; input.step = 1;
      input.setAttribute("aria-label", `${piece.name} owned`);
      input.title = "how many you own";
      input.addEventListener("change", async () => {
        await submitInventory(piece.id, input, false);
      });
      count.append(label, input);
      row.append(name, count);
      const vs = document.createElement("div");
      vs.className = "variants";
      const buttons = piece.variants.map(v => {
        const b = document.createElement("button");
        b.textContent = v.label;
        b.addEventListener("click", () => {
          const same = armed && armed.piece === piece.id && armed.entry === v.entry && armed.exit === v.exit;
          selectTool(same ? {} : {
            piece: {piece: piece.id, pieceName: piece.name, entry: v.entry, exit: v.exit, label: v.label,
                    takes: v.takes, plate: !!piece.plate},
          });
          renderPalette(); renderStones(); refreshStatus(); draw();
        });
        vs.append(b);
        return {button: b, variant: v};
      });
      div.append(row, vs);
      pal.append(div);
      return {id: piece.id, label, input, buttons, owned: null};
    });
    paletteKey = key;
  }
  const unlimited = !!S.inventory.unlimited;
  el("unlimited").checked = unlimited;
  for (const row of paletteRows) {
    const remaining = S.inventory.remaining[row.id] ?? 0;
    const owned = S.inventory.owned[row.id] ?? 0;
    const label = unlimited ? "∞" : `${remaining}/`;
    if (row.label.textContent !== label) row.label.textContent = label;
    row.input.hidden = unlimited;
    if (row.owned !== owned) {
      row.input.value = owned;
      row.owned = owned;
    }
    for (const {button, variant: v} of row.buttons) {
      const isArmed = !!armed && armed.piece === row.id && armed.entry === v.entry && armed.exit === v.exit;
      // An armed button stays clickable to disarm it, stock or not.
      button.disabled = !unlimited && remaining <= 0 && !isArmed;
      button.classList.toggle("armed", isArmed);
    }
  }
}

function renderSets() {
  const key = JSON.stringify(S.sets || []);
  if (key === setKey) return;
  const box = el("sets");
  box.replaceChildren();
  for (const s of (S.sets || [])) {
    const b = document.createElement("button");
    b.textContent = `+ ${s.name} (${s.code})`;
    // The set adds its action stones too.
    b.title = `${s.year}: ` + [
      ...Object.entries(s.pieces).map(([pid, n]) => `${n}×${pid}`),
      ...Object.entries(s.stones || {}).map(([sid, n]) => `${n}×${S.stones.catalog[sid]?.name ?? sid}`),
    ].join(", ");
    b.addEventListener("click", async () => {
      try { S = await api("/api/add_set", { code: s.code }); redraw(); }
      catch (e) { status(e.message, "err"); }
    });
    box.append(b);
  }
  setKey = key;
}

function renderStones() {
  const key = JSON.stringify(S.stones.catalog);
  if (key !== stoneKey) {
    const box = el("stones");
    box.replaceChildren();
    stoneRows = Object.entries(S.stones.catalog).map(([sid, info]) => {
      const b = document.createElement("button");
      b.title = `${info.effect} — click a straight to clip on / off`;
      b.style.borderLeft = `14px solid ${info.color}`;
      b.addEventListener("click", () => {
        selectTool(armedStone === sid ? {} : {stone: sid});
        renderPalette(); renderStones(); refreshStatus(); draw();
      });
      const input = document.createElement("input");
      input.type = "number"; input.min = 0; input.max = 10000; input.step = 1;
      input.setAttribute("aria-label", `${info.name} owned`);
      input.addEventListener("change", () => submitInventory(sid, input, true));
      const row = document.createElement("div");
      row.className = "stone-inventory";
      row.append(b, input);
      box.append(row);
      return {sid, name: info.name.replace(" stone", ""), button: b, input, owned: null};
    });
    stoneKey = key;
  }
  const unlimited = !!S.inventory.unlimited;
  for (const row of stoneRows) {
    const {sid, name, button, input} = row;
    const owned = S.stones.owned?.[sid] ?? 0;
    input.hidden = unlimited;
    if (row.owned !== owned) { input.value = owned; row.owned = owned; }
    const remaining = S.stones.remaining[sid] ?? 0;
    const label = `${name} ×${unlimited ? "∞" : remaining}`;
    if (button.textContent !== label) button.textContent = label;
    button.classList.toggle("armed", armedStone === sid);
    button.disabled = !unlimited && remaining <= 0 && armedStone !== sid;
  }
}

function renderCandidates() {
  const candidates = visibleCandidates();
  const key = (c) => `${c.revision}:${c.index}`;
  const selected = candidates.find(c => key(c) === selectedCandidate);
  if (!selected) selectedCandidate = null;
  const hovered = candidates.find(c => key(c) === hoveredCandidate);
  if (!hovered) hoveredCandidate = null;
  preview = (hovered || selected)?.preview ?? null;
  // Previews can be large: compare only the card's metadata, not its geometry.
  const cards = JSON.stringify(candidates.map(({preview, ...card}) => card));
  if (cards !== candidateKey) {
    const box = el("cands");
    box.replaceChildren();
    candidateRows = candidates.map(c => {
      const div = document.createElement("div");
      div.className = "cand";
      div.dataset.candidateIndex = c.index;
      const description = document.createElement("div");
      const closure = document.createElement("span");
      closure.className = c.exact ? "exact" : "gap";
      closure.textContent = c.exact ? "exact" : `forced ${c.gap} mm`;
      const added = Object.entries(c.added).map(([k, n]) => `${n}×${k}`).join(" ") || "nothing";
      description.append(closure, `${c.kind === "reversing" ? " reversing (↔ stone on tail)" : ""} — add ${added}`,
        ` (${c.size_cm[0]}×${c.size_cm[1]} cm${c.open_stubs ? `, ${c.open_stubs} stubs` : ""})`);
      div.append(description);
      const buttons = document.createElement("div");
      buttons.className = "buttons";
      const show = document.createElement("button");
      const apply = document.createElement("button");
      apply.textContent = "Apply";
      const row = {candidate: c, show, apply};
      show.addEventListener("click", () => {
        selectedCandidate = key(row.candidate);
        renderCandidates();
        frameWhole(previewPlacements(preview));
        draw();
      });
      apply.addEventListener("click", async () => {
        try {
          const current = row.candidate;
          if (jobLoop) return;
          S = await api("/api/apply", {index: current.index, revision: current.revision});
          selectedCandidate = null;
          fitted = false;
          redraw();
        } catch (e) {
          // A stale revision was adopted on the way; any other refusal says the
          // engine has this suggestion no longer.
          if (e.refused && e.code !== "stale_revision") withdrawSuggestions();
          status(e.message, "err");
        }
      });
      buttons.append(show, apply);
      div.append(buttons);
      div.addEventListener("pointerenter", (event) => {
        if (event.pointerType !== "touch") {
          hoveredCandidate = key(row.candidate); preview = row.candidate.preview; draw();
        }
      });
      div.addEventListener("pointerleave", () => {
        hoveredCandidate = null;
        const chosen = visibleCandidates().find(candidate => key(candidate) === selectedCandidate);
        preview = chosen ? chosen.preview : null;
        draw();
      });
      box.append(div);
      return row;
    });
    candidateKey = cards;
  }
  candidateRows.forEach((row, i) => {
    row.candidate = candidates[i];
    const active = key(row.candidate) === selectedCandidate;
    const label = active ? "Previewing" : "Preview";
    if (row.show.textContent !== label) row.show.textContent = label;
    row.show.setAttribute("aria-pressed", String(active));
    row.apply.disabled = !active || jobLoop;
  });
}

function redraw() {
  discardStaleInteraction();
  adoptPublishedPage();
  if (!fitted) { fitView(); fitted = true; }
  renderPalette(); renderSets(); renderStones(); renderCandidates();
  const rev = el("reversing");
  if (!rev.dataset.touched) {
    rev.checked = (S.stones.owned.stone_direction || 0) > 0;
  }
  renderNavigation(); renderSearchOptions(); renderJobControls();
  refreshStatus(); updateProjectStatus(); draw(); saveSession();
}

async function refresh() {
  S = await api("/api/state", {});
  if (!recoveryAttempted) {
    recoveryAttempted = true;
    await initializeRecovery();
  }
  redraw();
}

let importSequence = 0;

// Pointer events support mouse, pen and touch; capture keeps drags well-defined
// outside the canvas. Any multi-touch gesture suppresses placement until all lift.
const pointers = new Map();
let multiTouch = false;
const canvasPoint = (e) => {
  const r = canvas.getBoundingClientRect();
  return {x: e.clientX - r.left, y: e.clientY - r.top};
};
// Every way of zooming, fitting included, keeps to one range.
const MIN_SCALE = 0.08;
function clampScale(scale) { return Math.min(4, Math.max(MIN_SCALE, scale)); }
function zoomAt(factor, sx, sy) {
  const [wx, wy] = screenToWorld(sx, sy);
  view.scale = clampScale(view.scale * factor);
  const [nx, ny] = screenToWorld(sx, sy);
  view.x += wx - nx; view.y += wy - ny;
  draw();
}
function pairMetrics() {
  const [a, b] = Array.from(pointers.values());
  return {x: (a.x + b.x) / 2, y: (a.y + b.y) / 2, distance: Math.hypot(a.x - b.x, a.y - b.y)};
}

async function activateAt(sx, sy) {
  if (!S || apiBusy || jobLoop) return;
  closeOverlapPicker(); clearHover();
  if (pickMode && pickMode.revision !== S.revision) {
    pickMode = null;
    status("The layout changed. Select the endpoints again.", "err");
    return;
  }
  // A dot within reach names its end; elsewhere the nearest arrow does. Facing
  // ends closer than an arrow run their arrows over each other's dots, and two
  // ends that meet share one dot: there the arrows tell them apart.
  const ends = openEndScreenPos().map(p => ({...p, dot: Math.hypot(p.x - sx, p.y - sy),
    distance: segmentDistance(sx, sy, p.x, p.y, p.tipX, p.tipY)}));
  const hit = ends.filter(p => p.dot < 22).sort((a, b) => a.dot - b.dot || a.distance - b.distance)[0]
    ?? ends.filter(p => p.distance < 22).sort((a, b) => a.distance - b.distance)[0];
  try {
    if (pickMode) {
      if (hit) await activateEnd(hit.end);
    } else if (deleting) {
      await removeAt(sx, sy);
    } else if (armedStone) {
      const mounts = stoneMountsAt(sx, sy), mount = mounts[0];
      if (mounts.length > 1) { showOverlapPicker(mounts, false, {id: armedStone}); return; }
      if (mount) {
        S = await api("/api/stone", {placement: mount.placement, id: armedStone, at_port: mount.at_port});
        redraw();
      }
    } else if (armed && S.layout.placements.length === 0) {
      S = await api("/api/attach", {piece: armed.piece, entry: armed.entry, at: null});
      fitted = false; redraw();
    } else if (hit) {
      await activateEnd(hit.end);  // attaches, joins its mate, or says what an end is for
    } else {
      const hits = placementsAt(sx, sy);
      if (hits.length > 1) showOverlapPicker(hits);
      else { selectedPiece = hits[0]?.placement ?? null; draw(); }
    }
  } catch (err) { status(err.message, "err"); }
}
async function removeAt(sx, sy) {
  if (!S || apiBusy || jobLoop) return;
  closeOverlapPicker(); clearHover();
  try {
    const marks = stoneMarksAt(sx, sy), mark = marks[0];
    if (marks.length > 1) { showOverlapPicker(marks, true, {}); return; }
    if (mark) {
      S = await api("/api/stone", {
        placement: mark.placement, id: mark.id, at_port: mark.at_port, remove: true,
      });
    } else {
      const hits = placementsAt(sx, sy);
      if (hits.length > 1) { showOverlapPicker(hits, true); return; }
      const hit = hits[0]?.placement ?? null;
      if (hit === null) return;
      S = await api("/api/remove", {placement: hit});
    }
    redraw();
  } catch (err) { status(err.message, "err"); }
}


// Bind only after the page is ready; tests can load the whole source without starting it.
function bindEditorEvents() {
  bindExtraEvents();
  window.addEventListener("storage", (event) => {
    if (event.key === null || projectPrefix(event.key)) renderProjects();
    if (!autosaveReady || (event.key !== null && event.key !== STORAGE_KEY)) return;
    try {
      // Read current storage: an event describing an older revision may be delayed.
      if (localStorage.getItem(STORAGE_KEY) !== savedCheckpoint) pauseAutosave();
    } catch (_error) {
      autosaveReady = false;
      saveNotice("Autosave unavailable — export JSON before closing this page.", true);
    }
  });
  document.addEventListener("visibilitychange", () => {
    if (document.hidden) saveSession();
  });
  window.addEventListener("beforeunload", (event) => {
    if (S && S.snapshot && JSON.stringify(S.snapshot) !== lastSavedSnapshot) {
      event.preventDefault();
      event.returnValue = "";
    }
  });
  // A new CSS size repaints at once, not a frame later.
  if (window.ResizeObserver) new ResizeObserver(paint).observe(canvas);
  el("undo").addEventListener("click", async () => {
    try { S = await api("/api/undo", {}); redraw(); } catch (e) { status(e.message, "err"); }
  });
  el("clear").addEventListener("click", async () => {
    try {
      S = await api("/api/clear", {});
      selectTool();
      fitted = false;
      redraw();
      status("Floor cleared — Undo restores it.");
    } catch (e) { status(e.message, "err"); }
  });
  el("export").addEventListener("click", () => {
    try {
      if (!S) throw new Error("The editor is still loading; try exporting again when it finishes.");
      downloadJSON(S.snapshot.layout, "layout.json");
    } catch (e) { status(e.message, "err"); }
  });
  el("import").addEventListener("click", () => el("importfile").click());
  el("importfile").addEventListener("change", async (e) => {
    const file = e.target.files && e.target.files[0];
    e.target.value = "";
    if (!file) return;
    // A slow read must not replace a newer selection or adopt an intervening edit.
    const selection = ++importSequence, revision = S && S.revision;
    if (file.size > 2 * 1024 * 1024) {
      status("import refused: file larger than 2 MB", "err");
      return;
    }
    let data;
    try {
      data = JSON.parse(await file.text());
    } catch (err) {
      if (selection === importSequence) status("import refused: not valid JSON", "err");
      return;
    }
    if (selection !== importSequence) return;
    try {
      S = await api("/api/import", { data, revision });
      clearTransient();
      fitted = false;
      redraw();
      if (selection === importSequence && !S.layout.joint_issues.length)
        status(`imported ${S.layout.placements.length} pieces.`);
    } catch (err) {
      if (selection === importSequence) status(`import refused: ${err.message}`, "err");
    }
  });
  el("solve").addEventListener("click", async () => {
    if (!S || jobLoop || apiBusy) return;
    const opens = S.open_ends.length;
    if (opens > 2) {
      selectTool({pick: {stage: "grow", grow: null}});
      renderPalette(); renderStones(); refreshStatus(); draw();
      return;
    }
    await startInteractiveSearch(null, null);
  });
  canvas.addEventListener("pointerdown", (e) => {
    if (e.button !== 0 || !S) return;
    e.preventDefault();
    clearHover();
    const p = canvasPoint(e);
    pointers.set(e.pointerId, {...p, startX: p.x, startY: p.y, moved: false});
    canvas.setPointerCapture(e.pointerId);
    if (pointers.size > 1) {
      multiTouch = true;
      for (const pointer of pointers.values()) pointer.moved = true;
    }
  });
  canvas.addEventListener("pointermove", (e) => {
    const old = pointers.get(e.pointerId);
    if (!old) {
      if (S && e.pointerType !== "touch") {
        const p = canvasPoint(e);
        queueHover(p.x, p.y);
      }
      return;
    }
    const p = canvasPoint(e);
    if (pointers.size > 1) {
      const before = pairMetrics();
      const world = screenToWorld(before.x, before.y);
      Object.assign(old, p, {moved: true});
      const after = pairMetrics();
      if (before.distance > 1) view.scale = clampScale(view.scale * after.distance / before.distance);
      const now = screenToWorld(after.x, after.y);
      view.x += world[0] - now[0]; view.y += world[1] - now[1];
    } else {
      if (Math.hypot(p.x - old.startX, p.y - old.startY) > 5) old.moved = true;
      if (old.moved) {
        view.x -= (p.x - old.x) / view.scale;
        view.y += (p.y - old.y) / view.scale;
      }
      Object.assign(old, p);
    }
    draw();
  });
  canvas.addEventListener("pointerup", async (e) => {
    const pointer = pointers.get(e.pointerId);
    if (!pointer || e.button !== 0) return;
    const activate = !pointer.moved && !multiTouch;
    pointers.delete(e.pointerId);
    if (canvas.hasPointerCapture(e.pointerId)) canvas.releasePointerCapture(e.pointerId);
    if (!pointers.size) multiTouch = false;
    if (activate) {
      const p = canvasPoint(e);
      await activateAt(p.x, p.y);
    }
  });
  for (const event of ["pointercancel", "lostpointercapture"]) {
    canvas.addEventListener(event, (e) => {
      pointers.delete(e.pointerId); clearHover();
      if (!pointers.size) multiTouch = false;
    });
  }
  canvas.addEventListener("contextmenu", async (e) => {
    e.preventDefault();
    if (e.pointerType === "touch") return;
    const p = canvasPoint(e);
    await removeAt(p.x, p.y);
  });
  canvas.addEventListener("wheel", (e) => {
    e.preventDefault();
    if (!e.deltaY) return; // a sideways swipe is not a zoom
    const p = canvasPoint(e);
    // By the distance scrolled: a mouse notch (100 px, or three lines) zooms 12%, and
    // a trackpad's many small steps as much in all; no one event more than a notch.
    // A trackpad pinch arrives as ctrl+wheel with deltaY = -100 ln(scale): its own scale.
    const pixels = e.deltaY * (e.deltaMode === 1 ? 33 : e.deltaMode === 2 ? 800 : 1);
    const notch = Math.log(1.12), step = -pixels / 100 * (e.ctrlKey ? 1 : notch);
    zoomAt(Math.exp(Math.max(-notch, Math.min(notch, step))), p.x, p.y);
  }, {passive: false});
  // Safari reports a trackpad pinch as gesture events with a running scale, not as
  // ctrl+wheel. A touch pinch also sends them, but the pointers above zoom it.
  let gestureScale = 1;
  canvas.addEventListener("gesturestart", (e) => { e.preventDefault(); gestureScale = 1; });
  canvas.addEventListener("gesturechange", (e) => {
    e.preventDefault();
    if (!pointers.size && e.scale > 0 && gestureScale > 0) {
      const p = canvasPoint(e);
      zoomAt(e.scale / gestureScale, p.x, p.y);
    }
    gestureScale = e.scale;
  });
  el("zoom-in").addEventListener("click", () => zoomAt(1.25, canvas.clientWidth / 2, canvas.clientHeight / 2));
  el("zoom-out").addEventListener("click", () => zoomAt(1 / 1.25, canvas.clientWidth / 2, canvas.clientHeight / 2));
  el("fit").addEventListener("click", () => { fitView(); draw(); });
  el("delete-tool").addEventListener("click", () => {
    if (!S) return;
    selectTool({remove: !deleting});
    renderPalette(); renderStones(); refreshStatus(); draw();
  });
  window.addEventListener("keydown", (e) => {
    if (!S || apiBusy || e.target.closest("input, textarea, [contenteditable='true']")) return;
    if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "z") {
      e.preventDefault();
      el(e.shiftKey ? "redo" : "undo").click();
    }
    if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "y") {
      e.preventDefault(); el("redo").click();
    }
    if (e.key === "Escape") {
      selectTool(); selectedPiece = null; hoveredPiece = null;
      renderPalette(); renderStones(); refreshStatus(); draw();
    }
  });
  el("reversing").addEventListener("change", (e) => { e.target.dataset.touched = "1"; });
  el("unlimited").addEventListener("change", async (e) => {
    try { S = await api("/api/unlimited", { on: e.target.checked }); redraw(); }
    catch (err) { status(err.message, "err"); e.target.checked = !!(S && S.inventory.unlimited); }
  });
}

function initializeEditor() {
  canvas = el("canvas");
  ctx = canvas.getContext("2d");
  bindEditorEvents();
  renderProjects();
  bindOfflineEvents();
  paint();
  if (window.duplotrainBoot) {
    window.duplotrainBoot({ refresh,
      checkpoint: () => S && S.snapshot,
      downloadLayout: () => S && downloadJSON(S.snapshot.layout, "layout-recovered.json"),
      downloadSession: () => S && downloadJSON(S.snapshot, "session-recovered.json"),
      restored: (state) => { S = state; clearTransient(); redraw(); },
      status: (message) => {
      if (!S.layout.joint_issues.length) status(message);
    }});
  } else {
    refresh().catch(e => status(e.message, "err"));
  }
}

document.addEventListener("DOMContentLoaded", initializeEditor, {once: true});

// ---------- Revision-scoped tools and diagnostics ----------
// Pure drawing caches live in editor-geometry.js, project bookkeeping in
// editor-projects.js and trace state in editor-train.js. All deferred sources
// are loaded before the single DOMContentLoaded initializer above runs.
let interactionRevision = null, navigationRevision = null;
let selectedPiece = null, hoveredPiece = null, highlightedPieces = [];
let framePending = false, pendingHover = null, activeOverlap = null;
let repaintPending = false;
function draw() { scheduleFrame(true); }
function scheduleFrame(repaint) {
  repaintPending = repaintPending || repaint;
  if (framePending) return;
  const finish = () => {
    framePending = false;
    const changed = flushHover(), render = repaintPending || changed;
    if (repaintPending) updateProjectStatus();
    repaintPending = false;
    // Hover that changes nothing never repaints the track.
    if (render) paint();
  };
  if (typeof requestAnimationFrame !== "function") { finish(); return; }
  framePending = true;
  requestAnimationFrame(finish);
}

function queueHover(x, y) {
  pendingHover = S ? {x, y, revision: S.revision, placements: S.layout.placements} : null;
  scheduleFrame(false);
}
function flushHover() {
  const pointer = pendingHover; pendingHover = null;
  if (!pointer || pointers.size || activeOverlap || pointer.revision !== S?.revision ||
      pointer.placements !== S?.layout.placements) return false;
  const hovered = placementAt(pointer.x, pointer.y), changed = hovered !== hoveredPiece;
  hoveredPiece = hovered;
  return changed;
}
function clearHover() { pendingHover = null; hoveredPiece = null; }
function closeOverlapPicker() {
  activeOverlap = null;
  el("overlap-picker").hidden = true;
}
function clearTransient() {
  clearInteractiveState();
  pickMode = null; selectedCandidate = null; hoveredCandidate = null; preview = null;
  selectedPiece = null; clearHover(); highlightedPieces = [];
  invalidateTrain(); initialSwitches = {};
  navigationRevision = diagnosticsRevision = null;
  for (const id of ["diagnostics", "train-report"]) el(id).textContent = "";
  for (const id of ["train-play", "train-step"]) el(id).disabled = true;
}
function discardStaleInteraction() {
  if (!S) return;
  discardInteractiveJob();
  if (interactionRevision !== null && interactionRevision !== S.revision) {
    // Keep deliberately armed pieces/stones, but never reassign old index picks.
    clearTransient();
  }
  if (pickMode && pickMode.revision !== S.revision) pickMode = null;
  interactionRevision = S.revision;
}

async function submitInventory(id, input, stone) {
  const submitted = input.value;
  try { S = await api("/api/inventory", {counts: {[id]: submitted}}); redraw(); }
  catch (error) {
    // Do not destroy a newer unsubmitted draft while the previous request waits.
    if (input.value === submitted) input.value = (stone ? S.stones.owned : S.inventory.owned)[id] ?? 0;
    status(error.message, "err");
  }
}

function drawHighlights() {
  const indices = new Set(activeOverlap ? [activeOverlap.target] : [...highlightedPieces, selectedPiece, hoveredPiece]);
  if (trainTrace?.revision === S.revision && trainTrace.complete) {
    const overlays = [["train-unvisited", trainTrace.unvisited, "#be6712"],
      ["train-cycle", trainTrace.cycle_pieces, "#168277"]];
    for (const [id, pieces, color] of overlays) if (el(id).checked) {
      for (const index of pieces || []) {
        const pl = S.layout.placements[index];
        if (pl) strokePiece(pl, 6, color);
      }
    }
  }
  for (const index of indices) {
    const pl = S.layout.placements[index];
    if (pl) strokePiece(pl, 3, "#2f6fdb");
  }
  if (trainTrace?.revision === S.revision) {
    const step = trainTrace.steps[trainStep];
    const terminal = trainStep === trainTrace.steps.length ? trainTrace.terminal : null;
    const pl = S.layout.placements[terminal ? terminal.placement : step ? step[0] : trainTrace.start[0]];
    if (pl) strokePiece(pl, 5, "#9a3c9c");
  }
}
function focusPieces(indices) {
  closeOverlapPicker(); clearHover();
  highlightedPieces = indices.filter(i => Number.isInteger(i) && S.layout.placements[i]);
  if (highlightedPieces.length) { fitView(highlightedPieces.map(i => S.layout.placements[i])); fitted = true; }
  draw();
}
function showOverlapPicker(hits, remove = false, stone = null) {
  closeOverlapPicker(); clearHover();
  if (!S || !hits.length) return;
  const box = el("overlap-picker"), revision = S.revision, instance = S.instance;
  const options = hits.filter(h => Number.isInteger(h.placement) && S.layout.placements[h.placement]);
  // A piece has one choice; stones on the same piece can have different faces
  // and identities. Keep the choice independent of global selection controls.
  const choices = new Map(options.map((hit, i) => [stone ? i : hit.placement, hit]));
  if (!choices.size) return;
  const [choice, first] = choices.entries().next().value;
  const dialog = {choice, target: first.placement}; activeOverlap = dialog;
  box.replaceChildren(); box.hidden = false;
  const title = document.createElement("strong");
  title.textContent = stone ? (remove ? "Choose the stone to remove" : "Choose where to place the stone")
    : remove ? "Choose the piece to remove" : "Overlapping pieces";
  const select = document.createElement("select");
  select.setAttribute("aria-label", stone ? "Overlapping stone target" : "Overlapping piece");
  for (const [key, hit] of choices) {
    const option = document.createElement("option"); option.value = key;
    const height = hit.z - groundOf(S.layout.placements);
    const stoneName = stone ? S.stones.catalog[stone.id || hit.id]?.name || "Stone" : "";
    const mount = hit.at_port == null ? "midpoint" : `port ${hit.at_port}`;
    option.textContent = `#${hit.placement + 1} ${S.layout.placements[hit.placement].name} · ${height.toFixed(1)} mm` +
      (stone ? ` · ${stoneName} · ${mount}` : "");
    select.append(option);
  }
  select.value = String(choice);
  selectedPiece = dialog.target;
  select.addEventListener("change", () => {
    const key = Number(select.value), hit = choices.get(key);
    if (activeOverlap !== dialog || S?.revision !== revision || S.instance !== instance || !hit) return;
    dialog.choice = key; dialog.target = hit.placement; selectedPiece = hit.placement; draw();
  });
  const confirm = document.createElement("button");
  confirm.textContent = stone ? (remove ? "Remove selected stone" : "Place selected stone")
    : remove ? "Remove highlighted piece" : "Select highlighted piece";
  confirm.addEventListener("click", async () => {
    const hit = choices.get(dialog.choice), target = dialog.target;
    if (activeOverlap !== dialog || S?.revision !== revision || S.instance !== instance || apiBusy || jobLoop ||
        !S.layout.placements[target] || Number(select.value) !== dialog.choice) return;
    selectedPiece = target;
    if (stone || remove) {
      try {
        S = await api(stone ? "/api/stone" : "/api/remove", stone
          ? {placement: target, id: stone.id || hit.id, at_port: hit.at_port, remove, revision}
          : {placement: target, revision});
        redraw();
      } catch (error) { status(error.message, "err"); return; }
    }
    if (activeOverlap === dialog) closeOverlapPicker();
    draw();
  });
  const cancel = document.createElement("button"); cancel.textContent = "Cancel";
  cancel.addEventListener("click", () => {
    if (activeOverlap !== dialog) return;
    closeOverlapPicker(); selectedPiece = null; draw();
  });
  box.append(title, select, confirm, cancel); select.focus(); draw();
}

async function activateEnd(end) {
  if (!S || apiBusy || jobLoop) return;
  closeOverlapPicker(); clearHover();
  if (pickMode && pickMode.revision !== S.revision) { pickMode = null; status("Select the endpoints again.", "err"); return; }
  if (!S.open_ends.some(e => e[0] === end[0] && e[1] === end[1])) return;
  if (pickMode?.stage === "grow") {
    selectTool({pick: {stage: "close", grow: end}}); refreshStatus(); draw();
  } else if (pickMode) {
    if (pickMode.grow[0] === end[0] && pickMode.grow[1] === end[1]) {
      status("Choose a different open end to close onto.", "err"); return;
    }
    await startInteractiveSearch(pickMode.grow, end);
  } else {
    // An end that meets a mate joins it: a piece attached there would overlap the mate.
    const mate = S.matable.find(pair => pair.some(e => e[0] === end[0] && e[1] === end[1]));
    if (mate) { S = await api("/api/join", {a: mate[0], b: mate[1]}); redraw(); }
    else if (armed) {
      S = await api("/api/attach", {piece: armed.piece, entry: armed.entry, at: end}); redraw();
    } else status("Arm a piece or choose Close the loop first.");
  }
}
function renderNavigation() {
  if (!S || navigationRevision === S.revision) return;
  const pieces = el("piece-select"), ends = el("end-select"), starts = el("train-start");
  pieces.replaceChildren(); ends.replaceChildren(); starts.replaceChildren();
  const add = (select, value, label) => {
    const option = document.createElement("option"); option.value = value; option.textContent = label; select.append(option);
  };
  S.layout.placements.forEach((pl, i) => {
    add(pieces, i, `#${i + 1} ${pl.name}`);
    pl.ports.forEach(p => {
      if (!p.sealed && pl.drivable !== false) add(starts, JSON.stringify([i, p.port]), `#${i + 1} ${pl.name} — enter ${p.name}`);
    });
  });
  S.open_ends.forEach(end => add(ends, JSON.stringify(end), `#${end[0] + 1} ${S.layout.placements[end[0]].name} — port ${end[1]}`));
  for (const id of ["remove-selected", "route-all"]) el(id).disabled = !S.layout.placements.length;
  for (const id of ["test-train", "route-best"]) el(id).disabled = !starts.children.length;
  el("use-end").disabled = !S.open_ends.length;
  renderSwitches();
  navigationRevision = S.revision;
}
// The revision whose pieces the Check layout rows name; publishing a search
// moves it along, since publication leaves the layout as it was.
let diagnosticsRevision = null;
async function checkLayout() {
  try {
    const report = await api("/api/check", {});
    if (report.revision !== S.revision) return;
    diagnosticsRevision = report.revision;
    const box = el("diagnostics"); box.replaceChildren();
    const row = (text, indices = []) => {
      const line = document.createElement(indices.length ? "button" : "p"); line.textContent = text;
      if (indices.length) line.addEventListener("click", () => { if (S.revision === diagnosticsRevision) focusPieces(indices); });
      box.append(line);
    };
    row(report.connector_closed ? "Connectors: exactly closed" : `Connectors: ${report.open_ends.length} open end(s)`, report.open_ends.map(e => e[0]));
    report.joint_issues.forEach(j => row(`Joint #${j.a[0] + 1} ↔ #${j.b[0] + 1}: ${j.problems.join(", ")}`, [j.a[0], j.b[0]]));
    row(`Overlaps: ${report.overlaps.length}${report.overlap_check_complete ? "" : "+ (report limit reached; check incomplete)"}`);
    report.overlaps.forEach(pair => row(`Overlap: piece #${pair[0] + 1} and #${pair[1] + 1}`, pair));
    row(report.missing.length ? `Stock shortages${report.sandbox ? " (sandbox ignores these)" : ""}:` : "Stock: sufficient");
    report.missing.forEach(m => row(`${m.name}: ${m.missing} missing (${m.used} used, ${m.owned} owned)`, m.placements));
    row(`Provisional geometry: ${report.provisional.length} piece(s)`, report.provisional);
    row(report.model_note);
    await followRanking();
  } catch (error) { status(error.message, "err"); }
}

function bindExtraEvents() {
  bindSearchEvents();
  on("redo", async () => { try { S = await api("/api/redo", {}); redraw(); } catch (error) { status(error.message, "err"); } });
  on("check-layout", checkLayout);
  on("fit-preview", () => {
    const pl = previewPlacements(preview);
    if (pl) { fitView(pl); fitted = true; draw(); } else status("Preview a suggestion first; Fit preview frames it.");
  });
  on("use-end", async () => { try { await activateEnd(JSON.parse(el("end-select").value)); } catch (e) { status(e.message, "err"); } });
  on("place-first", async () => {
    if (!S || S.layout.placements.length || !armed) { status("Arm a piece on an empty layout first."); return; }
    try { S = await api("/api/attach", {piece: armed.piece, entry: armed.entry, at: null}); fitted = false; redraw(); } catch (e) { status(e.message, "err"); }
  });
  on("remove-selected", async () => {
    if (apiBusy || !S) return;
    const placement = Number(el("piece-select").value);
    if (!S.layout.placements[placement]) return;
    try { S = await api("/api/remove", {placement}); redraw(); } catch (e) { status(e.message, "err"); }
  });
  el("piece-select").addEventListener("change", () => { selectedPiece = Number(el("piece-select").value); focusPieces([selectedPiece]); });
  el("end-select").addEventListener("change", () => { try { focusPieces([JSON.parse(el("end-select").value)[0]]); } catch (_) {} });
  on("save-project", () => {
    try { const data = projectSnapshot(); downloadJSON(data, "project.json"); markProjectSaved(data); }
    catch (e) { status(e.message, "err"); }
  });
  on("open-project", () => el("projectfile").click());
  el("projectfile").addEventListener("change", readProjectFile);
  on("save-local", saveLocalProject);
  on("load-local", async () => {
    const revision = S && S.revision;
    try {
      const key = el("project-slots").value, raw = localStorage.getItem(key);
      const data = readLocalProject(key, raw);
      await openProject(data, revision);
      projectBaselineSlot = key; closeProjectManagement();
    } catch (e) { status(e.message, "err"); }
  });
  on("refresh-projects", renderProjects);
  on("save-download", downloadKeptCheckpoint);
  on("save-discard", () => showDiscard(true));
  on("save-discard-cancel", () => showDiscard(false));
  on("save-discard-confirm", discardKeptCheckpoint);
  on("rename-local", () => manageLocalProject("rename"));
  on("delete-local", () => manageLocalProject("delete"));
  el("project-slots").addEventListener("change", closeProjectManagement);
  for (const id of ["project-name", "max-pieces", "slop", "reversing"])
    el(id).addEventListener("input", updateProjectStatus);
  on("test-train", testTrain); on("train-step", () => { closeOverlapPicker(); stopTrain(); advanceTrain(); });
  on("train-play", () => {
    closeOverlapPicker(); stopTrain();
    if (trainTrace?.revision !== S?.revision || !traceLength()) return;
    if (trainTrace.cycle_start === null && trainStep + 1 >= traceLength()) trainStep = -1;
    advanceTrain();
    if (trainTrace.cycle_start !== null || trainStep + 1 < traceLength()) trainTimer = setInterval(advanceTrain, 500);
  });
  on("train-pause", stopTrain);
  el("train-start").addEventListener("change", () => { invalidateTrain(); draw(); });
  for (const id of ["train-unvisited", "train-cycle"]) el(id).addEventListener("change", draw);
  canvas.addEventListener("pointerleave", () => { clearHover(); draw(); });
  canvas.addEventListener("keydown", e => {
    if (e.key === "Enter") { e.preventDefault(); el("use-end").click(); }
  });
}
