"use strict";
// Derived geometry for the editor's immutable drawing snapshots. These helpers
// consume the single S/view/canvas/ctx owner in editor.js; they never mutate an
// exact layout, API revision or project state. One WeakMap owns each collection's
// lazily constructed segments, piece groups, batches and conservative hit bounds.
const geometryCache = new WeakMap(), previewCache = new WeakMap();
function drawingGeometry(placements) {
  let geometry = geometryCache.get(placements);
  if (!geometry) { geometry = {}; geometryCache.set(placements, geometry); }
  return geometry;
}

function previewPlacements(candidate, state = S) {
  if (!candidate) return null;
  if (candidate.format !== "duplotrain-preview/1" || !state ||
      !Array.isArray(candidate.placements) ||
      candidate.base_revision !== state.revision ||
      !Number.isInteger(candidate.base_count) || candidate.base_count < 0 ||
      candidate.base_count > state.layout.placements.length) return null;
  const base = state.layout.placements, previous = previewCache.get(candidate);
  if (previous?.base === base && previous.added === candidate.placements &&
      previous.count === candidate.base_count && previous.revision === state.revision) return previous.placements;
  const placements = base.slice(0, candidate.base_count).concat(candidate.placements);
  previewCache.set(candidate, {base, added: candidate.placements, count: candidate.base_count,
    revision: state.revision, placements});
  return placements;
}

function traceDecks(batch) {
  for (const segment of batch) {
    segment.edge.forEach(([x, y], i) => {
      const [sx, sy] = worldToScreen(x, y); i ? ctx.lineTo(sx, sy) : ctx.moveTo(sx, sy);
    });
    ctx.closePath();
  }
}
function drawLayout(layout, ghost) {
  const batches = drawingBatches(layout.placements);
  if (ghost) {
    // A ghost is one translucent colour. The pieces of one level share a path, wound
    // one way, so the colour is laid once where they overlap: a road plate's rim under
    // the end of its neighbour, which is of the plate's level there however it climbs.
    // Track at another height shows through where it crosses.
    const heights = new Map();
    for (const batch of batches) {
      if (!batchVisible(batch)) continue;
      const level = batch.find(segment => segment.level !== undefined)?.level ?? batch[0].z;
      if (!heights.has(level)) heights.set(level, []);
      heights.get(level).push(batch);
    }
    ctx.fillStyle = "rgba(44,138,75,.35)";
    for (const level of heights.values()) { ctx.beginPath(); level.forEach(traceDecks); ctx.fill(); }
    return;
  }
  // Same-height segments of one piece share a fill/stroke, while ramps keep
  // their local elevation order. This avoids thousands of separate flat strokes.
  for (const batch of batches) {
    if (!batchVisible(batch)) continue;
    ctx.beginPath(); traceDecks(batch);
    ctx.fillStyle = elevColor(batch[0].z - groundOf(layout.placements));
    ctx.fill();
    ctx.beginPath();
    for (const segment of batch) for (const rail of segment.rails) {
      const a = worldToScreen(rail[0][0], rail[0][1]), b = worldToScreen(rail[1][0], rail[1][1]);
      ctx.moveTo(...a); ctx.lineTo(...b);
    }
    ctx.lineWidth = Math.max(1, 1.5 * view.scale); ctx.lineCap = "butt";
    ctx.strokeStyle = "#6d7278"; ctx.stroke();
  }
}

// Bounds cover painted edge/rail vertices. This is presentation only, never a
// collision or picking decision. Non-finite bounds conservatively remain visible.
const batchBounds = new WeakMap();
let baseRaster = null, rasterSurface = null, lastBaseFrame = null;
function screenBoundsVisible(x0, y0, x1, y1, pad = 3) {
  if (![x0, y0, x1, y1, pad, canvas.clientWidth, canvas.clientHeight].every(Number.isFinite)) return true;
  const guard = 1e-7 + 1e-9 * Math.max(1, Math.abs(x0), Math.abs(x1), Math.abs(y0), Math.abs(y1));
  return Math.max(x0, x1) + pad + guard >= 0 && Math.min(x0, x1) - pad - guard <= canvas.clientWidth &&
    Math.max(y0, y1) + pad + guard >= 0 && Math.min(y0, y1) - pad - guard <= canvas.clientHeight;
}
function batchVisible(batch) {
  let bounds = batchBounds.get(batch);
  if (!bounds) {
    bounds = [Infinity, Infinity, -Infinity, -Infinity];
    for (const segment of batch) for (const [x, y] of [...segment.edge, ...segment.rails.flat()]) {
      bounds[0] = Math.min(bounds[0], x); bounds[1] = Math.min(bounds[1], y);
      bounds[2] = Math.max(bounds[2], x); bounds[3] = Math.max(bounds[3], y);
    }
    batchBounds.set(batch, bounds);
  }
  const [x0, y0] = worldToScreen(bounds[0], bounds[1]), [x1, y1] = worldToScreen(bounds[2], bounds[3]);
  return screenBoundsVisible(x0, y0, x1, y1, Math.max(3, view.scale));
}
function drawBaseTrack(layout) {
  const ratio = globalThis.devicePixelRatio || 1;
  const key = [view.x, view.y, view.scale, canvas.width, canvas.height,
    canvas.clientWidth, canvas.clientHeight, ratio].join(":");
  const repeated = lastBaseFrame?.key === key && lastBaseFrame.placements === layout.placements;
  lastBaseFrame = {key, placements: layout.placements};
  const canCache = typeof ctx.drawImage === "function" && canvas.width > 0 && canvas.height > 0 &&
    canvas.width * canvas.height <= 8_000_000;
  if (!canCache) { baseRaster = rasterSurface = null; drawLayout(layout, false); return; }
  if (baseRaster?.placements !== layout.placements || baseRaster.key !== key) {
    // While the view or geometry keeps changing (a pan, a zoom, new track), paint
    // directly: rastering pays off only once a frame repeats under changing overlays.
    baseRaster = null;
    if (!repeated) { drawLayout(layout, false); return; }
    // One reused surface, resized only with the canvas; never one per frame.
    rasterSurface ??= document.createElement("canvas");
    if (rasterSurface.width !== canvas.width) rasterSurface.width = canvas.width;
    if (rasterSurface.height !== canvas.height) rasterSurface.height = canvas.height;
    const target = rasterSurface.getContext?.("2d");
    if (!target) { rasterSurface = null; drawLayout(layout, false); return; }
    const original = ctx;
    try {
      ctx = target; ctx.setTransform(1, 0, 0, 1, 0, 0);
      ctx.clearRect?.(0, 0, canvas.width, canvas.height);
      ctx.setTransform(ratio, 0, 0, ratio, 0, 0);
      drawLayout(layout, false);
    } finally { ctx = original; }
    baseRaster = {key, placements: layout.placements};
  }
  // 1:1 in device pixels: the store's size is the CSS size times the ratio, rounded down.
  ctx.drawImage(rasterSurface, 0, 0, canvas.width / ratio, canvas.height / ratio);
}
function drawFloorConstraints() {
  let options;
  try { options = interactiveJob?.revision === S?.revision && interactiveJob.options ?
    interactiveJob.options : readSearchOptions(); } catch (_) { return; }
  const boxes = [...(options.room ? [[options.room, false]] : []), ...options.keep_out.map(r => [r, true])];
  if (!boxes.length || !ctx.strokeRect) return;
  ctx.save();
  for (const [r, blocked] of boxes) {
    const [x, y] = worldToScreen(r[0], r[3]);
    const width = (r[2] - r[0]) * view.scale, height = (r[3] - r[1]) * view.scale;
    if (!screenBoundsVisible(x, y, x + width, y + height)) continue;
    ctx.strokeStyle = blocked ? "#ab4c3b" : "#4b7380"; ctx.lineWidth = 2;
    ctx.setLineDash([5, 5]); ctx.strokeRect(x, y, width, height);
    if (blocked) { ctx.fillStyle = "rgba(171,76,59,.10)"; ctx.fillRect(x, y, width, height); }
  }
  ctx.restore();
}

// The unit vector of a heading in degrees. Headings half a turn apart give vectors that
// differ by their sign alone, to the last bit: two pieces that meet square their ends alike.
function headingVector(deg) {
  const turn = ((deg % 360) + 360) % 360, back = turn >= 180, t = (back ? turn - 180 : turn) * Math.PI / 180;
  return back ? [-Math.cos(t), -Math.sin(t)] : [Math.cos(t), Math.sin(t)];
}
// The engine's track ends on one of its headings, this many degrees apart.
const HEADING_STEP = 15;
// The direction of travel at each end of a centre line, as the connector there faces, out
// of the piece. Where the piece has no connector at that end (a previewed piece comes
// without its connectors), the heading nearest the chord that ends there: the chords of a
// sampled curve end a degree off it. None where that chord is more than three degrees
// off every heading, or of no length.
function endTravel(pl, line) {
  if (line.length < 2) return [];
  const last = line.length - 1;
  return [[line[0], line[1], -1], [line[last], line[last - 1], 1]].map(([point, inner, way]) => {
    const ox = point[0] - inner[0], oy = point[1] - inner[1];
    for (const port of pl.ports || []) {
      if (Math.abs(port.x - point[0]) > 0.02 || Math.abs(port.y - point[1]) > 0.02) continue;
      const [ux, uy] = headingVector(port.deg);
      if (ux * ox + uy * oy >= 0.7 * Math.hypot(ox, oy)) return [ux * way, uy * way];
    }
    const out = Math.atan2(oy, ox) * 180 / Math.PI, heading = Math.round(out / HEADING_STEP) * HEADING_STEP;
    if (!(ox || oy) || Math.abs(out - heading) > 3) return null;
    const [ux, uy] = headingVector(heading);
    return [ux * way, uy * way];
  });
}
// A line beside a centre line. An end is square to the *travel* given for it, or else to
// the chord that ends there: given their connectors' headings, two pieces that meet end
// on one line, however each is sampled.
function offsetLine(line, d, travel = []) {
  const out = [];
  for (let i = 0; i < line.length; i++) {
    const a = line[Math.max(0, i - 1)], b = line[Math.min(line.length - 1, i + 1)];
    const [tx, ty] = (i === 0 ? travel[0] : i === line.length - 1 ? travel[1] : null) ?? [b[0] - a[0], b[1] - a[1]];
    let nx = -ty, ny = tx;
    const len = Math.hypot(nx, ny) || 1;
    out.push([line[i][0] + nx / len * d, line[i][1] + ny / len * d]);
  }
  return out;
}

function strokeSegment(a, b, width, color) {
  const [ax, ay] = worldToScreen(a[0], a[1]), [bx, by] = worldToScreen(b[0], b[1]);
  if (!screenBoundsVisible(ax, ay, bx, by, width / 2 + 2)) return;
  ctx.beginPath(); ctx.moveTo(ax, ay); ctx.lineTo(bx, by);
  ctx.lineWidth = width; ctx.lineCap = "round"; ctx.lineJoin = "round";
  ctx.strokeStyle = color; ctx.stroke();
}
// A highlight along one piece's centre lines.
function strokePiece(pl, width, color) {
  for (const line of pl.lines) for (let i = 0; i + 1 < line.length; i++)
    strokeSegment(line[i], line[i + 1], width, color);
}
const interpolate = (a, b, t) => [0, 1, 2].map(i => (a[i] || 0) + ((b[i] || 0) - (a[i] || 0)) * t);
// Heights count from the lowest track, which stands on the floor, as the rendered
// pictures count them: a loop begun up on a crest lies partly below zero.
function groundOf(placements) {
  const geometry = drawingGeometry(placements);
  if (geometry.ground === undefined) {
    let ground = Infinity;
    for (const pl of placements) for (const line of pl.lines) for (const p of line) ground = Math.min(ground, p[2] || 0);
    geometry.ground = Number.isFinite(ground) ? ground : 0;
  }
  return geometry.ground;
}
// A body that lies past its connectors, a road plate, has a rim beyond each end of its
// track: a quad of the body's width from the end (*to*) on *out* of the piece as far as
// the body reaches, wound as the deck's own quads are (left of the way out, then right),
// and no rails. The pieces that meet the plate there lie on it.
function rimSegment(placement, pl, to, out, left, right) {
  const k = pl.overhang / (Math.hypot(out[0], out[1]) || 1), dx = out[0] * k, dy = out[1] * k;
  const on = p => [p[0] + dx, p[1] + dy], z = to[2] || 0;
  return {placement, a: [to[0], to[1], z], b: [...on(to), z], width: pl.width, z,
    rim: true, reach: pl.overhang, edge: [left, on(left), on(right), right], rails: []};
}
// Does track that ends at *end* end on a rim: at the plate's height, within the rim's reach
// of the plate's own end? The route joined to the plate there does, and one that meets it
// a joint's play off; track that only crosses the plate does not, whatever its height.
function meetsRim(end, rim) {
  return Math.abs((end[2] || 0) - rim.z) < 0.05 && Math.hypot(end[0] - rim.a[0], end[1] - rim.a[1]) <= rim.reach;
}
// Painted in the order of height, and at one height in the order laid. Track on a road
// plate's rim is of the plate's *level*, however it climbs to the plate, and painted
// after everything else of that level.
const paintOrder = (a, b) => (a.level ?? a.z) - (b.level ?? b.z) ||
  Number(a.level !== undefined) - Number(b.level !== undefined) || a.placement - b.placement;
// Do two convex quads share floor, more than an edge? (No side of either parts them:
// across each side, the extents of the two quads overlap. A side of no length parts nothing.)
function quadsOverlap(p, q) {
  for (const quad of [p, q]) for (let i = 0; i < 4; i++) {
    const [x0, y0] = quad[i], [x1, y1] = quad[(i + 1) % 4], nx = y0 - y1, ny = x1 - x0;
    const touch = 1e-6 * Math.hypot(nx, ny);
    let pLow = Infinity, pHigh = -Infinity, qLow = Infinity, qHigh = -Infinity;
    for (let k = 0; k < 4; k++) {
      const a = p[k][0] * nx + p[k][1] * ny, b = q[k][0] * nx + q[k][1] * ny;
      pLow = Math.min(pLow, a); pHigh = Math.max(pHigh, a);
      qLow = Math.min(qLow, b); qHigh = Math.max(qHigh, b);
    }
    if (touch && (pHigh <= qLow + touch || qHigh <= pLow + touch)) return false;
  }
  return true;
}
function drawingSegments(placements) {
  const geometry = drawingGeometry(placements);
  if (geometry.segments) return geometry.segments;
  const segments = [], spans = [];
  placements.forEach((pl, placement) => {
    const first = segments.length, routes = [];
    for (const line of pl.lines) {
      const travel = endTravel(pl, line), begin = segments.length;
      const rails = [offsetLine(line, 24, travel), offsetLine(line, -24, travel)];
      const edges = [offsetLine(line, pl.width / 2, travel), offsetLine(line, -pl.width / 2, travel)];
      for (let i = 0; i + 1 < line.length; i++) {
        const a = line[i], b = line[i + 1];
        // Flat sampled chords have no height-order ambiguity; only climbing
        // edges need subdivisions for ramp-local paint and selection order.
        const divisions = (a[2] || 0) === (b[2] || 0) ? 1 :
          Math.min(256, Math.max(1, Math.ceil(Math.hypot(b[0] - a[0], b[1] - a[1]) / 8)));
        for (let j = 0; j < divisions; j++) {
          const from = j / divisions, to = (j + 1) / divisions;
          const start = interpolate(a, b, from), end = interpolate(a, b, to);
          segments.push({placement, a: start, b: end, width: pl.width,
            z: (start[2] + end[2]) / 2,
            edge: [interpolate(edges[0][i], edges[0][i + 1], from),
              interpolate(edges[0][i], edges[0][i + 1], to),
              interpolate(edges[1][i], edges[1][i + 1], to),
              interpolate(edges[1][i], edges[1][i + 1], from)],
            rails: rails.map(r => [interpolate(r[i], r[i + 1], from), interpolate(r[i], r[i + 1], to)])});
        }
      }
      routes.push([line, begin, segments.length]);
      if (pl.overhang && line.length > 1) {
        const last = line.length - 1, [head, tail] = [line[0], line[last]], [next, before] = [line[1], line[last - 1]];
        segments.push(
          rimSegment(placement, pl, head, travel[0] ? [-travel[0][0], -travel[0][1]] : [head[0] - next[0], head[1] - next[1]],
            edges[1][0], edges[0][0]),
          rimSegment(placement, pl, tail, travel[1] ?? [tail[0] - before[0], tail[1] - before[1]],
            edges[0][last], edges[1][last]));
      }
    }
    spans.push([first, segments.length, routes]);
  });
  // The track that ends on a road plate's rim lies on it. Of a route whose end meets the
  // plate's, the segments that share the rim's floor name the plate they lie *on* and are
  // of its level: those from that end on, as far along the route as a rim can lie under
  // it, not track the same route brings by again at another height. With them goes all of
  // the piece that is of their height (a flat piece is one fill, and stays one: painted
  // route by route, a switch's branch on the rim would cover the other branch's rails),
  // which lies on the rim where it shares its floor. Another route of the piece at another
  // height only crosses the plate. On two plates' rims track is of the higher one's level.
  // No plate lies on a rim. A layout has thousands of segments and a rim under a few of
  // them: only the pieces whose centre lines come within the rim's reach of the plate's end
  // are looked at.
  const bounds = pieceBounds(placements);
  for (const rim of segments) if (rim.rim) {
    const x = rim.a[0], y = rim.a[1], reach = rim.reach, along = rim.width + 2 * reach;
    bounds.forEach((b, placement) => {
      if (b.reach || x < b.x0 - reach || x > b.x1 + reach || y < b.y0 - reach || y > b.y1 + reach) return;
      const [first, end, routes] = spans[placement], shared = [], levelled = [];
      const shares = i => shared[i - first] ??= quadsOverlap(segments[i].edge, rim.edge);
      const lies = i => {
        const segment = segments[i];
        if (!segment.on?.includes(rim.placement)) (segment.on ??= []).push(rim.placement);
        if (levelled.includes(segment.z)) return;
        levelled.push(segment.z);
        for (let j = first; j < end; j++) if (segments[j].z === segment.z) {
          segments[j].level = Math.max(rim.z, segments[j].level ?? rim.z);
          if (j !== i && shares(j)) lies(j);
        }
      };
      const run = i => Math.hypot(segments[i].b[0] - segments[i].a[0], segments[i].b[1] - segments[i].a[1]);
      for (const [line, begin, stop] of routes) {
        if (stop === begin) continue;
        if (meetsRim(line[0], rim))
          for (let i = begin, gone = 0; i < stop && gone < along; gone += run(i++)) if (shares(i)) lies(i);
        if (meetsRim(line[line.length - 1], rim))
          for (let i = stop - 1, gone = 0; i >= begin && gone < along; gone += run(i--)) if (shares(i)) lies(i);
      }
    });
  }
  segments.sort(paintOrder);
  geometry.segments = segments;
  geometry.byPlacement = placements.map(() => []);
  for (const segment of segments) geometry.byPlacement[segment.placement].push(segment);
  return segments;
}
function drawingBatches(placements) {
  const geometry = drawingGeometry(placements);
  if (geometry.batches) return geometry.batches;
  const batches = [];
  for (const segment of drawingSegments(placements)) {
    const batch = batches[batches.length - 1], previous = batch?.[0];
    if (previous && previous.z === segment.z && previous.placement === segment.placement) batch.push(segment);
    else batches.push([segment]);
  }
  geometry.batches = batches;
  return batches;
}

// The bounds of each piece's centre lines, with its width and how far its body lies past
// its ends: what a pick shortlists by, and the search for track on a rim.
function pieceBounds(placements) {
  const geometry = drawingGeometry(placements);
  geometry.bounds ??= placements.map(pl => {
    let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
    for (const line of pl.lines) for (const [x, y] of line) {
      x0 = Math.min(x0, x); x1 = Math.max(x1, x);
      y0 = Math.min(y0, y); y1 = Math.max(y1, y);
    }
    return {x0, x1, y0, y1, width: pl.width, reach: pl.overhang || 0};
  });
  return geometry.bounds;
}
function hitCandidates(sx, sy, placements) {
  const candidates = new Set();
  pieceBounds(placements).forEach((b, i) => {
    const a = worldToScreen(b.x0, b.y0), c = worldToScreen(b.x1, b.y1);
    // Outward guard is deliberately permissive at translated/zoomed boundaries.
    const pad = Math.max(14, b.width * view.scale / 2) + b.reach * view.scale +
      1e-7 + 1e-9 * Math.max(1, ...a.map(Math.abs), ...c.map(Math.abs));
    if (![...a, ...c, pad].every(Number.isFinite) ||
        (sx >= Math.min(a[0], c[0]) - pad && sx <= Math.max(a[0], c[0]) + pad &&
         sy >= Math.min(a[1], c[1]) - pad && sy <= Math.max(a[1], c[1]) + pad)) candidates.add(i);
  });
  return candidates;
}
// Does the quad painted for a segment hold a point of the screen?
function quadHolds(quad, sx, sy) {
  let inside = false, [px, py] = worldToScreen(quad[3][0], quad[3][1]);
  for (const [wx, wy] of quad) {
    const [x, y] = worldToScreen(wx, wy);
    if ((y > sy) !== (py > sy) && sx < (px - x) * (sy - y) / (py - y) + x) inside = !inside;
    px = x; py = y;
  }
  return inside;
}
function placementsAt(sx, sy) {
  if (!S) return [];
  const hits = new Map(), candidates = hitCandidates(sx, sy, S.layout.placements);
  if (!candidates.size) return [];
  drawingSegments(S.layout.placements);
  const grouped = drawingGeometry(S.layout.placements).byPlacement;
  // The plates on whose rims track painted under the pointer lies.
  const covered = new Set();
  // Preserve each piece's elevation-ordered segments, but visit only pieces in
  // the conservative shortlist rather than testing every segment's membership.
  for (const placement of candidates) for (const seg of grouped[placement]) {
    const [ax, ay] = worldToScreen(seg.a[0], seg.a[1]), [bx, by] = worldToScreen(seg.b[0], seg.b[1]);
    const dx = bx - ax, dy = by - ay;
    const t = Math.max(0, Math.min(1, ((sx - ax) * dx + (sy - ay) * dy) / (dx * dx + dy * dy || 1)));
    const d = Math.hypot(sx - ax - t * dx, sy - ay - t * dy);
    // Painted is what the segment's quad holds, flat at both ends as it is painted:
    // a round reach about every chord would run on past a piece's end, into its
    // neighbour. Within that reach, and beside thin track, a piece is merely near.
    const painted = quadHolds(seg.edge, sx, sy);
    if (!painted && d >= Math.max(14, seg.width * view.scale / 2)) continue;
    if (painted && seg.on) for (const plate of seg.on) covered.add(plate);
    const hit = {placement: seg.placement, d, z: seg.z, level: seg.level, painted, rim: !!seg.rim};
    const prev = hits.get(hit.placement);
    if (!prev || compareHits(hit, prev) < 0) hits.set(hit.placement, hit);
  }
  const sorted = [...hits.values()].sort(compareHits);
  // Track painted under the pointer outranks pieces that are merely near, and a road
  // plate's rim gives way to the track that lies on it, painted there, be it under another
  // route of its own piece: never to track that only crosses it. What is left is the
  // choice, if more than one, the last painted first.
  if (!sorted[0]?.painted) return sorted;
  const painted = sorted.filter(hit => hit.painted);
  return painted.filter(hit => !hit.rim || !covered.has(hit.placement));
}
function compareHits(a, b) {
  // Painted area wins over hit-padding, and nearer padding over farther. Otherwise the
  // last painted surface comes first: of pieces as near as each other, the topmost.
  return Number(b.painted) - Number(a.painted) || (a.painted && b.painted ? 0 : a.d - b.d) ||
    paintOrder(b, a);
}
