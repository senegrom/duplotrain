"""Search for closed loops buildable from an inventory of pieces.

The solver walks track outward from an anchored start, depth-first, in exact
arithmetic.  A candidate is *closed* when the walking end returns to the anchor pose
exactly -- same point, same height, same lattice heading -- so there is no tolerance to
tune and no false loops.  Optionally a *slop budget* admits "forced" fits: layouts
whose ends meet on the right heading and height but a few millimetres apart, which the
designed-in play of real DUPLO joints (about a millimetre each) absorbs.  Those are
reported with their gap, never silently blessed.

Symmetry handling
    Anchoring the first piece at the origin quotients away translation and rotation.
    Starting-point choices, direction and reflections are removed afterwards: each
    found loop's step signature is canonicalised over rotation, reversal and its
    mirror image (through each piece's mirror-traversal table) and deduplicated.
    Loop mode also walks one handedness only when every mirror twin is buildable.

Junctions
    A switch placed mid-loop contributes one of its routes; its third port dangles as
    an *open stub* (reported, and scored elsewhere).  The walk may also re-enter an
    already-placed junction through an open stub it meets exactly, which is how
    figure-eights over a crossing emerge without special-casing.

Pruning (all conservative, so the search stays exhaustive):
    * turn feasibility -- the remaining pieces (plus open stubs) must be able to swing
      the heading back to the anchor's;
    * reach -- the remaining pieces must be long enough to get home;
    * reverse reachability -- the traversals left must be able to bring the walk back
      to its closing target (the origin face of a fresh loop, the selected end of a
      completion) within the remaining slop;
    * collisions -- a placement overlapping existing track is cut immediately.
"""

from __future__ import annotations

import math
import time
from bisect import bisect_left, bisect_right
from collections import OrderedDict
from collections.abc import Callable, Generator, Iterable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache

from .collision import DEFAULT_CLEARANCE, CollisionField, bounds_of
from .exact import Alg
from .geometry import HEADING_STEPS, ORIGIN, Pose, cos_sin
from .lattice import ROT_COS_SIN, SCALE, LatticePoint, LatticePose, from_alg_xy, z_from_alg
from .layout import _NO_PORTS, Layout, Placement, _joined_ports, _open_ports
from .pieces import Arc, PieceType, Ramp, Straight, kinds_mate
from .symmetry import placement_key, pose_key
from .validation import check_inventory


@dataclass(frozen=True, slots=True)
class Move:
    """One geometrically distinct way of appending one piece type to an open end."""

    piece_id: str
    entry: int
    exit: int
    dx: Alg
    dy: Alg
    dz: Alg
    dheading: int


def _traversal_key(
    piece: PieceType, entry: int, exit_port: int, *, mirror: bool = False
) -> tuple:
    """Full placed geometry, route incidence, and the chosen outward exit pose."""
    frame = piece.frame_for(entry, ORIGIN)
    port = piece.ports[exit_port].pose
    exit_pose = frame.then(port.x, port.y, port.z, port.heading)
    return placement_key(piece, frame, mirror), pose_key(exit_pose, mirror)


def _canonical_traversals(piece: PieceType) -> dict[tuple[int, int], tuple[int, int]]:
    """Map every (entry, exit) traversal to its physically-equivalent canonical one.

    A straight's two directions collapse onto one representative; a curve's do not
    (they are the left and the right turn).  Used both to enumerate search moves and
    to normalise loop signatures, so both sides agree on what "the same move" means.
    """
    return dict(_cached_canonical_traversals(piece))


@lru_cache(maxsize=128)
def _cached_canonical_traversals(
    piece: PieceType,
) -> tuple[tuple[tuple[int, int], tuple[int, int]], ...]:
    canon: dict[tuple[int, int], tuple[int, int]] = {}
    by_key: dict[tuple, tuple[int, int]] = {}
    for entry in range(len(piece.ports)):
        for exit_port, _route in piece.transit(entry):
            key = _traversal_key(piece, entry, exit_port)
            representative = by_key.setdefault(key, (entry, exit_port))
            canon[(entry, exit_port)] = representative
    return tuple(canon.items())


def _moves_for(piece: PieceType) -> list[Move]:
    """All geometrically distinct traversals of *piece*, one Move per equivalence class.

    Traversals through a sealed face are excluded: a buffer stop can terminate track
    but can never be part of a route, so the loop search never places one.
    """
    return list(_cached_moves(piece))


@lru_cache(maxsize=128)
def _cached_moves(piece: PieceType) -> tuple[Move, ...]:
    """Retain only bounded immutable catalogue metadata, never solver state."""
    moves: list[Move] = []
    for (entry, exit_port), representative in _canonical_traversals(piece).items():
        if (entry, exit_port) != representative:
            continue
        if entry in piece.sealed or exit_port in piece.sealed:
            continue
        dx, dy, dz, dheading = piece.exit_delta(entry, exit_port)
        moves.append(Move(piece.id, entry, exit_port, dx, dy, dz, dheading))
    return tuple(moves)


def _walk_ends(base: Layout, grow: tuple[int, int], close: tuple[int, int]) -> list:
    """The open ends of *base* a completion from *grow* to *close* can join.

    Its two ends, and the open ports of junctions it may pass through: nothing
    else of the base ever meets the walk.
    """
    return [end for end in base.connectable_ends()
            if end in (grow, close) or base.placements[end[0]].piece.is_junction]


def _placeable_stock(
    inventory: Mapping[str, int], pieces: Mapping[str, PieceType], base: Layout | None,
    ends: Iterable[tuple[int, int]] | None = None,
) -> dict[str, int]:
    """The pieces of *inventory* a walk can place between two joints.

    A piece none of whose traversals could join something at both of its ends
    never joins a walk there: a buffer with its one open face, or ramps with no
    arch to take their tops. Kept in the stock, it would widen every piece budget
    (the search then drowned) and no layout could use every piece. What is on
    offer to a piece is every connector of the other pieces kept, of another of
    its own type if the stock holds two, never a sealed face, and the base's
    *ends* (by default all its open ends).
    """
    return _placeable(inventory, pieces, base, ends, tails=False)[0]


def _placeable(
    inventory: Mapping[str, int], pieces: Mapping[str, PieceType], base: Layout | None,
    ends: Iterable[tuple[int, int]] | None, *, tails: bool,
) -> tuple[dict[str, int], list[str]]:
    """The stock of :func:`_placeable_stock` and, with *tails*, the pieces besides
    it that only the tip of a fresh teardrop's tail takes.

    A tail ends where the walk began, at its first piece's entry, which needs no
    partner there unless it is an arch's foot, which would stand on nothing: a
    ramp with no arch in the box may stand at the tip, its top open. The piece
    still needs a partner between joints at its exit, and the teardrop a junction
    to close into: one the walk passes, with a third port for the lobe's last
    piece, or the piece itself, with another port for it. (Its way out never
    leads to that one, so closing there is a teardrop and no plain loop with a
    stub.) A piece at the tip is in turn the partner of the piece after it, and of
    no other: it offers its way out to an entry, a port to close into to an exit,
    and nothing else. So the two kinds of place are settled together, as the
    largest sets of pieces in which each has its place; every piece of a layout
    has one, whatever the layout.
    """
    counts = {pid: n for pid, n in inventory.items() if n > 0 and _cached_moves(pieces[pid])}
    fixed = (set() if base is None else
             {base.placements[i].piece.ports[p].kind
              for i, p in (base.connectable_ends() if ends is None else ends)})

    def kinds(pid: str, *apart: int) -> set[str]:
        # The kinds of a piece's connectors: not a sealed face, not the ports named.
        piece = pieces[pid]
        return {port.kind for index, port in enumerate(piece.ports)
                if index not in piece.sealed and index not in apart}

    def kind(pid: str, port: int) -> str:
        return pieces[pid].ports[port].kind

    # At a tip: the moves a piece may begin a tail with, the ways out they offer the
    # piece after it, and the ports of its own a lobe may close into.
    starts = {pid: [move for move in _cached_moves(pieces[pid])
                    if kind(pid, move.entry) != "arch_foot"] for pid in counts}
    way_out = {pid: {kind(pid, move.exit) for move in starts[pid]} for pid in counts}
    closing = {pid: set().union(*(kinds(pid, move.exit) for move in starts[pid]))
               for pid in counts}
    stock, tips = set(counts), set(counts) if tails else set()

    while True:
        def offered(to: str, at_tips: Mapping[str, set[str]] | None = None) -> set[str]:
            # What the pieces between joints offer one of type *to*, and with *at_tips*
            # those at a tip: another type's, or another of its own where there are two.
            result = set(fixed)
            for pid in stock:  # noqa: B023
                if pid != to or counts[pid] > 1:
                    result |= kinds(pid)
            for pid in tips if at_tips is not None else ():  # noqa: B023
                if pid != to or counts[pid] > 1:
                    result |= at_tips[pid]
            return result

        def joins(pid: str, port: int, among: set[str]) -> bool:
            return any(kinds_mate(kind(pid, port), other) for other in among)

        def passes(pid: str, move: Move) -> bool:
            return (joins(pid, move.entry, offered(pid, way_out))
                    and joins(pid, move.exit, offered(pid, closing)))

        def between(pid: str) -> bool:
            return any(passes(pid, move) for move in _cached_moves(pieces[pid]))

        def spare(pid: str, *taken: int) -> bool:
            # A port besides those *taken* for the last piece of a lobe to close into.
            return any(kinds_mate(own, other)
                       for own in kinds(pid, *taken) for other in offered(pid))

        lobe = any(passes(pid, move) and spare(pid, move.entry, move.exit)
                   for pid in stock for move in _cached_moves(pieces[pid]))

        def begins(pid: str) -> bool:
            return any(joins(pid, move.exit, offered(pid)) and (lobe or spare(pid, move.exit))  # noqa: B023
                       for move in starts[pid])

        kept = {pid for pid in stock if between(pid)}, {pid for pid in tips if begins(pid)}
        if kept == (stock, tips):
            return ({pid: n for pid, n in counts.items() if pid in stock},
                    [pid for pid in counts if pid in tips and pid not in stock])
        stock, tips = kept


def _circle_turn(piece: PieceType) -> int | None:
    """The most a closed walk can turn inside *piece*, in degrees (None: unknown shape).

    Each pass follows one route through two of its ports, so a walk passes at
    most len(ports) // 2 times, and a route turns by the sum of its arcs' degrees.
    """
    turns = [0]
    for route in piece.routes:
        turn = 0
        for segment in piece.paths[route.path_index].segments:
            if type(segment) is Arc:
                turn += abs(segment.degrees)
            elif type(segment) not in (Straight, Ramp):
                return None
        turns.append(turn)
    return max(turns) * (len(piece.ports) // 2)


def _completion_moves(
    pieces: Mapping[str, PieceType],
    stock: Mapping[str, int],
    base: Layout | None,
    grow_from: tuple[int, int] | None,
    close_onto: tuple[int, int] | None,
) -> dict[str, list[Move]]:
    """Relax only traversals the search can actually use.

    Stock types may be placed in any orientation. A base-only type contributes
    only routes whose two ports are still free on ONE preplaced junction, not a
    union of free ports from different instances. Occupied ports, sealed faces
    and the two selected endpoints never become transit entries. Transits consume
    ports and never reopen them, so this initial superset stays conservative.

    Keep all types in the result (possibly with no moves): the engines still need
    their port geometry for targets, and collision checks and the assembled layout
    use the complete base.
    Canonical representatives retain the exact endpoint transform of a route.
    """
    available: dict[str, set[tuple[int, int]]] = {}
    if base is not None:
        for index, placement in enumerate(base):
            piece = placement.piece
            if stock.get(piece.id, 0) > 0 or not piece.is_junction:
                continue
            free = {
                port for port in range(len(piece.ports))
                if port not in piece.sealed and (index, port) not in base.links
                and (index, port) not in (grow_from, close_onto)
            }
            if len(free) < 2:
                continue
            canon = _canonical_traversals(piece)
            available.setdefault(piece.id, set()).update(
                canon[entry, exit_port]
                for entry in free for exit_port, _route in piece.transit(entry)
                if exit_port in free
            )
    return {
        pid: [move for move in _moves_for(piece)
              if stock.get(pid, 0) > 0
              or (move.entry, move.exit) in available.get(pid, ())]
        for pid, piece in pieces.items()
    }


def _stock_span_budget(
    counts: Mapping[str, int], spans: Sequence[tuple[float, str]], slots: int,
    consumed: str | None = None,
) -> float:
    """Sum the longest available spans fitting *slots* (spans sorted descending)."""
    reach = 0.0
    for span, pid in spans:
        take = min(slots, counts[pid] - (pid == consumed))
        reach += take * span
        slots -= take
        if slots == 0:
            break
    return reach


def _port_landings(
    piece: PieceType,
) -> dict[tuple[int, int], tuple[tuple[int, ...], tuple[int, ...] | None]]:
    """Where each port of a traversal's placement lands in two equivalent placements.

    For every (entry, exit) traversal: first the port at the same place when the same
    geometry is placed by the canonical traversal (a symmetric piece relabels its
    ports), then the port at each port's mirror image when the reflected geometry is
    placed by the mirror traversal, or ``None`` without a mirror twin. A joint closing
    into a junction names one of its ports, so the name must follow the traversal the
    junction is written with: the crossing's mirror traversal takes its other route,
    and its diagonal ports land on the straight ones.
    """
    return dict(_cached_port_landings(piece))


@lru_cache(maxsize=128)
def _cached_port_landings(
    piece: PieceType,
) -> tuple[tuple[tuple[int, int], tuple[tuple[int, ...], tuple[int, ...] | None]], ...]:
    def world(entry: int, mirror: bool = False) -> list[tuple]:
        frame = piece.frame_for(entry, ORIGIN)
        return [pose_key(frame.then(p.pose.x, p.pose.y, p.pose.z, p.pose.heading), mirror)
                for p in piece.ports]

    def landing(keys: list[tuple], traversal: tuple[int, int]) -> tuple[int, ...]:
        port_at = {key: port for port, key in enumerate(world(traversal[0]))}
        return tuple(port_at[key] for key in keys)

    canon = _canonical_traversals(piece)
    mirror = _mirror_traversals(piece)
    return tuple(
        (traversal, (
            landing(world(traversal[0]), canon[traversal]),
            None if mirror[traversal] is None
            else landing(world(traversal[0], mirror=True), mirror[traversal]),
        ))
        for traversal in canon
    )


def _mirror_traversals(piece: PieceType) -> dict[tuple[int, int], tuple[int, int] | None]:
    """Map each traversal to the traversal that produces its mirror image, if any.

    Derived from geometry rather than a hand-kept handedness table: a traversal's
    anchored placement is reflected across the axis of approach (y -> -y, heading
    negated) and the traversal of the same piece landing on exactly that reflected
    geometry is looked up.  This automatically pairs a curve's left and right
    readings, a switch's two branches, and even a crossing's two routes; a genuinely
    single-handed piece maps to ``None`` (its loops have no buildable mirror twin).
    """
    return dict(_cached_mirror_traversals(piece))


@lru_cache(maxsize=128)
def _cached_mirror_traversals(
    piece: PieceType,
) -> tuple[tuple[tuple[int, int], tuple[int, int] | None], ...]:
    canon = _canonical_traversals(piece)
    # Each class of equivalent traversals, by the geometry its representative places.
    representative = {_traversal_key(piece, *rep): rep for rep in dict.fromkeys(canon.values())}
    return tuple((traversal, representative.get(_traversal_key(piece, *traversal, mirror=True)))
                 for traversal in canon)


@lru_cache(maxsize=128)
def _turn_capacity(piece: PieceType) -> int:
    """Largest |heading swing| any single traversal of this piece can contribute."""
    best = 0
    for route in piece.routes:
        a = piece.ports[route.port_a].pose
        b = piece.ports[route.port_b].pose
        turn = (b.heading - a.heading - HEADING_STEPS // 2) % HEADING_STEPS
        if turn >= HEADING_STEPS // 2:
            turn -= HEADING_STEPS
        best = max(best, abs(turn))
    return best


@lru_cache(maxsize=128)
def _spare_passes(piece: PieceType) -> int:
    """Further traversals a junction still offers once the walk has passed through it.

    Each such pass turns the walk again, at most by :func:`_turn_capacity`, without
    spending a piece. (Its displacement needs no extra budget: entering at one port
    and finally leaving at another nets at most the piece's own span.)
    """
    if not piece.is_junction:
        return 0
    best = 0
    for route in piece.routes:
        free = set(range(len(piece.ports))) - piece.sealed - {route.port_a, route.port_b}
        usable = {port for other in piece.routes
                  if other.port_a in free and other.port_b in free
                  for port in (other.port_a, other.port_b)}
        best = max(best, len(usable) // 2)
    return best


@lru_cache(maxsize=128)
def _max_span(piece: PieceType) -> float:
    best = 0.0
    for i, a in enumerate(piece.ports):
        for b in piece.ports[i + 1 :]:
            best = max(best, a.pose.distance_to(b.pose))
    return best


# --------------------------------------------------------------------------------------
# Pose engines: the same search over two arithmetic backends
#
# The "field" engine is the general one: exact Q(sqrt2, sqrt3) coordinates, any
# 15-degree heading.  The "lattice" engine handles what every real DUPLO piece
# actually needs -- 30-degree turns, twentieth-millimetre lengths -- with pure
# integer arithmetic (see duplotrain.lattice), roughly an order of magnitude faster.
# solve() compiles the catalogue for the lattice engine and silently falls back to
# the field when anything (a user piece, an odd heading) doesn't fit.
# --------------------------------------------------------------------------------------


def _pose_to_lattice(pose: Pose) -> LatticePose | None:
    if pose.heading % 2:
        return None
    point = from_alg_xy(pose.x, pose.y)
    z = z_from_alg(pose.z)
    if point is None or z is None:
        return None
    return LatticePose(point, z, pose.heading // 2)


class _FieldEngine:
    """Pose operations over exact field arithmetic."""

    name = "field"

    def __init__(
        self,
        anchor: Pose,
        start_cursor: Pose,
        pieces: Mapping[str, PieceType],
        moves_by_piece: Mapping[str, list[Move]],
    ) -> None:
        self.anchor = anchor
        self._mate = anchor.reversed()
        self.start_cursor = start_cursor
        self._pieces = pieces
        ax, ay = anchor.xy()
        theta = math.radians(anchor.degrees)
        # The walk must ARRIVE at the anchor going its way; aim the search heuristic
        # one straight behind it so candidates line up from the approachable side.
        self._approach = (ax - 128.0 * math.cos(theta), ay - 128.0 * math.sin(theta))
        self.moves = {
            pid: [
                (m.entry, m.exit, self._make_apply(m.dx, m.dy, m.dz, m.dheading))
                for m in moves
            ]
            for pid, moves in moves_by_piece.items()
        }
        self._frames0: dict[tuple[str, int], Pose] = {}  # filled by frame()

    @staticmethod
    def _make_apply(dx: Alg, dy: Alg, dz: Alg, dheading: int):
        def apply(cursor: Pose) -> Pose:
            return cursor.then(dx, dy, dz, dheading)

        return apply

    @staticmethod
    def to_pose(frame: Pose) -> Pose:
        return frame

    @staticmethod
    def reverse(pose: Pose) -> Pose:
        return pose.reversed()

    @staticmethod
    def level(pose: Pose) -> Pose:
        return Pose(pose.x, pose.y, 0, pose.heading)

    @staticmethod
    def height(pose: Pose) -> Alg:
        return pose.z

    @staticmethod
    def height_of(z: Alg) -> Alg:
        """An exact elevation in this engine's height units."""
        return z

    @staticmethod
    def below(pose: Pose, height: Alg) -> bool:
        return (pose.z - height).sign() < 0

    def retarget(self, cursor: Pose, target: Pose) -> Pose:
        """Move target onto the anchor, applying the same rigid motion to cursor."""
        turn = self.anchor.heading - target.heading
        c, s = cos_sin(turn)
        dx, dy = cursor.x - target.x, cursor.y - target.y
        return Pose(
            self.anchor.x + c * dx - s * dy,
            self.anchor.y + s * dx + c * dy,
            self.anchor.z + cursor.z - target.z,
            cursor.heading + turn,
        )

    def frame(self, pid: str, entry: int, cursor: Pose) -> Pose:
        f0 = self._frames0.get((pid, entry))
        if f0 is None:
            f0 = self._pieces[pid].frame_for(entry, ORIGIN)
            self._frames0[(pid, entry)] = f0
        return cursor.then(f0.x, f0.y, f0.z, f0.heading)

    def frame_floats(self, frame: Pose) -> tuple[int, float, float, float, float, float]:
        c, s = cos_sin(frame.heading)
        fx, fy, fz = frame.xyz()
        return (frame.heading, fx, fy, fz, float(c), float(s))

    def port_world(self, pid: str, port: int, frame: Pose) -> Pose:
        local = self._pieces[pid].ports[port].pose
        return frame.then(local.x, local.y, local.z, local.heading)

    def closes(self, cursor: Pose) -> bool:
        return cursor == self.anchor

    def near_anchor(self, cursor: Pose, budget: float) -> float | None:
        return self.near_pose(cursor, self._mate, budget)

    def connects(self, cursor: Pose, pose: Pose) -> bool:
        return cursor.connects_to(pose)

    def near_pose(self, cursor: Pose, pose: Pose, budget: float) -> float | None:
        if (
            (cursor.heading - pose.heading) % HEADING_STEPS != HEADING_STEPS // 2
            or cursor.z != pose.z
        ):
            return None
        gap = cursor.distance_to(pose)
        if gap == 0.0 and not cursor.same_point(pose):
            # Exact ends apart by less than float resolution still make a forced
            # fit: it must neither pass as exact nor be dropped as no fit.
            gap = math.ulp(0.0)
        return gap if gap <= budget + 1e-12 else None

    def dist(self, a: Pose, b: Pose) -> float:
        return a.distance_to(b)

    def dist_home(self, cursor: Pose) -> float:
        return cursor.distance_to(self.anchor)

    def heur_dist(self, cursor: Pose) -> float:
        x, y = cursor.xy()
        ax, ay = self._approach
        return math.hypot(x - ax, y - ay) + 2.5 * abs(
            float(cursor.z) - float(self.anchor.z)
        )

    def need_turn24(self, cursor: Pose) -> int:
        gap = (cursor.heading - self.anchor.heading) % HEADING_STEPS
        return min(gap, HEADING_STEPS - gap)

    def stub_need24(self, cursor: Pose, stub_pose: Pose) -> int:
        gap = (cursor.heading - stub_pose.heading - HEADING_STEPS // 2) % HEADING_STEPS
        return min(gap, HEADING_STEPS - gap)

    @staticmethod
    def stub_refs(stubs: list) -> tuple:
        return tuple(pose for _index, _port, pose in stubs)

    def candidate_score(self, child: Pose, stub_refs: tuple) -> float:
        """Move-ordering score: distance plus turn penalty to the nearest target."""
        score = self.heur_dist(child) + 64.0 * self.need_turn24(child)
        for stub_pose in stub_refs:
            score = min(
                score, self.dist(child, stub_pose) + 64.0 * self.stub_need24(child, stub_pose)
            )
        return score


_SQRT3 = math.sqrt(3.0)


def _flat(pose: LatticePose) -> tuple[int, int, int, int, int, int]:
    """LatticePose as a plain int 6-tuple (a, b, c, d, z, heading12)."""
    return (*pose.p.key(), pose.z, pose.heading)


def _flat_xy(pose: tuple) -> tuple[float, float]:
    a, b, c, d, _z, _h = pose
    return (
        (a + (b * _SQRT3 + c) / 2.0) / 20.0,
        (d + (c * _SQRT3 + b) / 2.0) / 20.0,
    )


# Exact multiplication by each of the twelve lattice rotations. These expand
# R(a, b, c, d) = (-d, a, b + d, c), avoiding a rotation loop on every target query.
_RETARGET_ROTATIONS = (
    lambda a, b, c, d: (a, b, c, d),
    lambda a, b, c, d: (-d, a, b + d, c),
    lambda a, b, c, d: (-c, -d, a + c, b + d),
    lambda a, b, c, d: (-b - d, -c, b, a + c),
    lambda a, b, c, d: (-a - c, -b - d, a, b),
    lambda a, b, c, d: (-b, -a - c, -d, a),
    lambda a, b, c, d: (-a, -b, -c, -d),
    lambda a, b, c, d: (d, -a, -b - d, -c),
    lambda a, b, c, d: (c, d, -a - c, -b - d),
    lambda a, b, c, d: (b + d, c, -b, -a - c),
    lambda a, b, c, d: (a + c, b + d, -a, -b),
    lambda a, b, c, d: (b, a + c, d, -a),
)


@lru_cache(maxsize=4096)
def _lattice_pose(frame: tuple) -> Pose:
    """The exact field pose of a lattice pose: the inverse of _pose_to_lattice.

    Equal frames give the same object, so the placements assembled from them
    hit the sample and primitive caches by identity instead of comparing
    twelve exact coefficients.
    """
    a, b, c, d, z, heading = frame
    return Pose(
        Alg(Fraction(2 * a + c, 2 * SCALE), 0, Fraction(b, 2 * SCALE), 0),
        Alg(Fraction(2 * d + b, 2 * SCALE), 0, Fraction(c, 2 * SCALE), 0),
        Alg(Fraction(z, SCALE)),
        2 * heading,
    )


class _LatticeEngine:
    """Pose operations over the integer 30-degree lattice.

    Poses are plain int 6-tuples ``(a, b, c, d, z, heading12)`` and every move/frame/
    port delta is precomputed for all 12 headings, so the hot path is tuple adds and
    tuple compares -- no objects, no rotation loops.  Built by
    :func:`_compile_lattice`, which returns None (-> field fallback) when the
    catalogue or base layout doesn't fit the lattice.
    """

    name = "lattice"

    def __init__(
        self,
        anchor: LatticePose,
        start_cursor: LatticePose,
        moves: Mapping[str, list[tuple]],
        frames0: Mapping[tuple[str, int], Callable[[tuple], tuple]],
        port_locals: Mapping[tuple[str, int], Callable[[tuple], tuple]],
    ) -> None:
        self.anchor = _flat(anchor)
        self._mate = self.reverse(self.anchor)  # the pose that closes onto the anchor
        self.start_cursor = _flat(start_cursor)
        self.moves = moves
        self._frames0 = frames0  # (pid, entry) -> step from a cursor to the piece's frame
        self._port_locals = port_locals  # (pid, port) -> step from a frame to the port
        ax, ay = _flat_xy(self.anchor)
        theta = math.radians(self.anchor[5] * 30)
        self._approach = (ax - 128.0 * math.cos(theta), ay - 128.0 * math.sin(theta))

    to_pose = staticmethod(_lattice_pose)

    @staticmethod
    def reverse(pose: tuple) -> tuple:
        return (*pose[:5], (pose[5] + 6) % 12)

    @staticmethod
    def level(pose: tuple) -> tuple:
        return (*pose[:4], 0, pose[5])

    @staticmethod
    def height(pose: tuple) -> int:
        return pose[4]

    @staticmethod
    def height_of(z: Alg) -> int:
        """The lowest lattice height not under *z*: exact, on the lattice or off it."""
        if z.is_rational():
            return math.ceil(z.a * SCALE)
        scaled = z * SCALE
        height = math.ceil(float(scaled))
        while (scaled - height).sign() > 0:
            height += 1
        while (scaled - (height - 1)).sign() <= 0:
            height -= 1
        return height

    @staticmethod
    def below(pose: tuple, height: int) -> bool:
        return pose[4] < height

    def retarget(self, cursor: tuple, target: tuple) -> tuple:
        """Exact SE(2) change of target, with an independent height translation."""
        anchor = self.anchor
        turn = (anchor[5] - target[5]) % 12
        a, b, c, d = _RETARGET_ROTATIONS[turn](
            cursor[0] - target[0], cursor[1] - target[1],
            cursor[2] - target[2], cursor[3] - target[3],
        )
        return (anchor[0] + a, anchor[1] + b, anchor[2] + c, anchor[3] + d,
                anchor[4] + cursor[4] - target[4], (cursor[5] + turn) % 12)

    def frame(self, pid: str, entry: int, cursor: tuple) -> tuple:
        return self._frames0[(pid, entry)](cursor)

    def frame_floats(self, frame: tuple) -> tuple[int, float, float, float, float, float]:
        fx, fy = _flat_xy(frame)
        c, s = ROT_COS_SIN[frame[5]]
        return (frame[5], fx, fy, frame[4] / 20.0, c, s)

    def port_world(self, pid: str, port: int, frame: tuple) -> tuple:
        return self._port_locals[(pid, port)](frame)

    def closes(self, cursor: tuple) -> bool:
        return cursor == self.anchor

    def near_anchor(self, cursor: tuple, budget: float) -> float | None:
        return self.near_pose(cursor, self._mate, budget)

    def connects(self, cursor: tuple, pose: tuple) -> bool:
        return (
            cursor[0] == pose[0]
            and cursor[1] == pose[1]
            and cursor[2] == pose[2]
            and cursor[3] == pose[3]
            and cursor[4] == pose[4]
            and (cursor[5] - pose[5]) % 12 == 6
        )

    def near_pose(self, cursor: tuple, pose: tuple, budget: float) -> float | None:
        if (cursor[5] - pose[5]) % 12 != 6 or cursor[4] != pose[4]:
            return None
        gap = self.dist(cursor, pose)
        if gap == 0.0 and cursor[:4] != pose[:4]:
            # Exact ends apart by less than float resolution still make a forced
            # fit: it must neither pass as exact nor be dropped as no fit.
            gap = math.ulp(0.0)
        return gap if gap <= budget + 1e-12 else None

    def dist(self, a: tuple, b: tuple) -> float:
        ax, ay = _flat_xy(a)
        bx, by = _flat_xy(b)
        return math.hypot(ax - bx, ay - by)

    def dist_home(self, cursor: tuple) -> float:
        return self.dist(cursor, self.anchor)


    def need_turn24(self, cursor: tuple) -> int:
        gap = (cursor[5] - self.anchor[5]) % 12
        return 2 * min(gap, 12 - gap)

    def stub_need24(self, cursor: tuple, stub_pose: tuple) -> int:
        gap = (cursor[5] - stub_pose[5] - 6) % 12
        return 2 * min(gap, 12 - gap)

    @staticmethod
    def stub_refs(stubs: list) -> tuple:
        # Float positions and headings of the open stubs, converted once per node.
        return tuple((*_flat_xy(pose), pose[5]) for _index, _port, pose in stubs)

    def candidate_score(self, child: tuple, stub_refs: tuple) -> float:
        """Move-ordering score, combining approach distance and turn cost
        but converting the child pose to floats once per candidate."""
        a, b, c, d, z, h = child
        x = (a + (b * _SQRT3 + c) / 2.0) / 20.0
        y = (d + (c * _SQRT3 + b) / 2.0) / 20.0
        anchor = self.anchor
        ax, ay = self._approach
        gap = (h - anchor[5]) % 12
        score = (
            math.hypot(x - ax, y - ay) + 0.125 * abs(z - anchor[4])
            + 64.0 * (2 * min(gap, 12 - gap))
        )
        for sx, sy, sh in stub_refs:
            gap = (h - sh - 6) % 12
            score = min(score, math.hypot(x - sx, y - sy) + 64.0 * (2 * min(gap, 12 - gap)))
        return score


def _lattice_rotations(point: LatticePoint) -> tuple:
    """The point's coordinates under each of the twelve lattice rotations."""
    return tuple(point.rotated(h).key() for h in range(12))


def _lattice_step(rot12: tuple, dz: int, turn: int):
    """One move on flat lattice poses: add the delta rotated to the pose's heading."""
    def apply(cursor: tuple) -> tuple:
        a, b, c, d, z, h = cursor
        da, db, dc, dd = rot12[h]
        return (a + da, b + db, c + dc, d + dd, z + dz, (h + turn) % 12)

    return apply


def _placement_samples(eng, pieces: Mapping[str, PieceType], spacing: float):
    """Collision samples of placements, rotated once per piece and heading.

    Frames of one piece and heading differ only by a translation, so the trig runs
    once per key and a placement adds its frame's offset to the cached bounds.
    Returns ``samples(pid, frame, open_ports) -> (local points, offset, world
    bounds)``: the discs a search prunes with, those of the body's first cloud
    with the *open_ports* joined to nothing (:meth:`PieceType.body_points`).
    """
    cache: dict[tuple[str, int, frozenset[int]], tuple[list, tuple]] = {}

    def samples(
        pid: str, frame, open_ports: frozenset[int] = _NO_PORTS
    ) -> tuple[list, tuple, tuple]:
        hkey, fx, fy, fz, cos_t, sin_t = eng.frame_floats(frame)
        key = (pid, hkey, open_ports)
        cached = cache.get(key)
        if cached is None:
            points = [(cos_t * lx - sin_t * ly, sin_t * lx + cos_t * ly, lz)
                      for lx, ly, lz in pieces[pid].body_points(spacing, open_ports)]
            cached = cache[key] = (points, bounds_of(points))
        points, local = cached
        return points, (fx, fy, fz), (local[0] + fx, local[1] + fx, local[2] + fy,
                                      local[3] + fy, local[4] + fz, local[5] + fz)

    return samples


def _compile_lattice(
    anchor: Pose,
    start_cursor: Pose,
    pieces: Mapping[str, PieceType],
    moves_by_piece: Mapping[str, list[Move]],
) -> _LatticeEngine | None:
    anchor_l = _pose_to_lattice(anchor)
    start_l = _pose_to_lattice(start_cursor)
    if (anchor_l is None or start_l is None
            or not _packable(_flat(anchor_l)) or not _packable(_flat(start_l))):
        return None

    moves: dict[str, list[tuple]] = {}
    frames0: dict[tuple[str, int], Callable[[tuple], tuple]] = {}
    port_locals: dict[tuple[str, int], Callable[[tuple], tuple]] = {}

    def as_step(pose: LatticePose):
        return _lattice_step(_lattice_rotations(pose.p), pose.z, pose.heading)

    for pid, piece in pieces.items():
        for port_index, port in enumerate(piece.ports):
            local = _pose_to_lattice(port.pose)
            if local is None:
                return None
            port_locals[(pid, port_index)] = as_step(local)
        # Frames for every unsealed entry: the network enumerator attaches pieces
        # (a buffer, say) that contribute no traversal moves at all.
        for entry in range(len(piece.ports)):
            if entry in piece.sealed:
                continue
            f0 = _pose_to_lattice(piece.frame_for(entry, ORIGIN))
            if f0 is None:
                return None
            frames0[(pid, entry)] = as_step(f0)

    for pid, piece_moves in moves_by_piece.items():
        compiled = []
        for m in piece_moves:
            if m.dheading % 2:
                return None
            delta = from_alg_xy(m.dx, m.dy)
            dz = z_from_alg(m.dz)
            if delta is None or dz is None:
                return None
            rotations = _lattice_rotations(delta)
            if any(abs(value) >= _MOVE_LIMIT for rotation in rotations for value in rotation):
                return None
            compiled.append((m.entry, m.exit, _lattice_step(rotations, dz, m.dheading // 2)))
        moves[pid] = compiled

    return _LatticeEngine(anchor_l, start_l, moves, frames0, port_locals)


# --------------------------------------------------------------------------------------
# Bounded completion reachability, followed by step traces and their signatures
# --------------------------------------------------------------------------------------


# Outward rational enclosures of physical millimetres. Unlike the exact search's
# coefficient projections, these remain valid when a tiny real gap has large,
# cancelling radical coefficients. Integer arithmetic keeps rounding one-sided.
_MM_SCALE = 10**9
_ROOT_BOUNDS = tuple((math.isqrt(n * _MM_SCALE**2), math.isqrt(n * _MM_SCALE**2) + 1)
                     for n in (2, 3, 6))
_SLIP_AXES = ((1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (2, -1), (1, 2), (1, -2))
_SLIP_NORMS = tuple(math.isqrt((a * a + b * b) * _MM_SCALE**2) + 1
                    for a, b in _SLIP_AXES)

#: Reverse-table preprocessing is paid for progressively: every search gets a
#: small base allowance, each DFS node spent earns more, and a hard cap bounds
#: the total. Short searches never pay for deep tables; long ones earn them.
_TABLE_WORK_PER_NODE = 24
_TABLE_WORK_CAP = 1 << 18
#: A query a few moves beyond the deepest built layer is decided by expanding
#: the queried pose forward that many moves and testing the frontier against
#: that layer; this bounds the depth and the poses one probe may expand.
_PROBE_DEPTH = 3
_PROBE_WORK = 1024


def _slack_padding(slack: float) -> int:
    """Outward integer enclosure of a millimetre budget, in physical units."""
    numerator, denominator = slack.as_integer_ratio()
    return -(-numerator * _MM_SCALE // denominator) + 2


def _completion_budget(nodes: int, max_nodes: int) -> int:
    """Table expansions a search may have spent after *nodes* DFS nodes."""
    return min(_TABLE_WORK_CAP, min(4096, max_nodes // 8) + _TABLE_WORK_PER_NODE * nodes)


def _alg_interval(value: Alg) -> tuple[int, int]:
    # The same enclosure as summing Fraction coefficients times the radical
    # bounds, over one common denominator in integers: floor and ceiling of the
    # exact rational sums, then the outward guard. Fraction arithmetic would
    # normalise by a gcd at every step.
    fractions = value.coeffs()
    denominator = 1
    for coefficient in fractions:
        denominator = denominator * coefficient.denominator // math.gcd(
            denominator, coefficient.denominator)
    numerators = [coefficient.numerator * (denominator // coefficient.denominator)
                  for coefficient in fractions]
    low = high = numerators[0] * _MM_SCALE
    for numerator, (a, b) in zip(numerators[1:], _ROOT_BOUNDS, strict=True):
        if numerator >= 0:
            low += numerator * a
            high += numerator * b
        else:
            low += numerator * b
            high += numerator * a
    low, high = low // denominator, -(-high // denominator)
    guard = (abs(low) + abs(high)) // 2**40 + 2
    return low - guard, high + guard


def _physical_envelope(x, y, height) -> tuple[tuple, tuple]:
    return (tuple(a * x[0] + b * y[0 if b >= 0 else 1] for a, b in _SLIP_AXES) + height,
            tuple(a * x[1] + b * y[1 if b >= 0 else 0] for a, b in _SLIP_AXES) + height)


class _CompletionBounds:
    """Conservative linear envelopes, indexed by heading and maximum tail length.

    A move adds a fixed displacement at a given heading. Minimum/maximum linear
    projections therefore compose without enumerating positions: translate every
    interval, then take the union's bounds. Intervals may describe different walks,
    so membership is only necessary. Exact searches project coefficients; slippage
    searches enclose physical distances. Both remain useful beyond the short table.
    """

    def __init__(self, eng, *, slippage: bool = False) -> None:
        if eng.name == "lattice":
            self.project = self._lattice_projection
            physical = self._lattice_envelope
            self.heading = lambda pose: pose[5]
            zeros = [(0, 0, 0, 0, 0, heading) for heading in range(12)]
        else:
            self.project = self._field_projection
            physical = self._field_envelope
            self.heading = lambda pose: pose.heading
            zeros = [Pose.make(heading=heading) for heading in range(HEADING_STEPS)]
        self.enclose = physical if slippage else lambda pose: (self.project(pose),) * 2
        # Include full 3D deltas of stock and usable preplaced routes.
        moves = {apply_move(zeros[0]): apply_move
                 for routes in eng.moves.values() for _entry, _exit, apply_move in routes}
        self.deltas = []
        for zero in zeros:
            predecessors = (eng.reverse(move(eng.reverse(zero))) for move in moves.values())
            self.deltas.append(tuple({
                (self.heading(pose), *self.enclose(pose)) for pose in predecessors
            }))
        self.layers = [{self.heading(eng.anchor): self.enclose(eng.anchor)}]
        self.saturated = False
        self._paddings: dict[int, tuple] = {}

    @staticmethod
    def _lattice_envelope(pose) -> tuple[tuple, tuple]:
        # The same arithmetic as _alg_interval and _physical_envelope over the lattice
        # coordinates x = (2a + c + b*sqrt3) / 40 and y = (2d + b + c*sqrt3) / 40,
        # written out flat: this runs once for every pose of every slippage layer.
        a, b, c, d, z, _heading = pose
        root_low, root_high = _ROOT_BOUNDS[1]
        rational = (2 * a + c) * _MM_SCALE
        if b >= 0:
            low, high = rational + b * root_low, rational + b * root_high
        else:
            low, high = rational + b * root_high, rational + b * root_low
        # Avoid float division, including for very large integer coefficients.
        low, high = low // 40, -(-high // 40)
        guard = (abs(low) + abs(high)) // 2**40 + 2
        x0, x1 = low - guard, high + guard
        rational = (2 * d + b) * _MM_SCALE
        if c >= 0:
            low, high = rational + c * root_low, rational + c * root_high
        else:
            low, high = rational + c * root_high, rational + c * root_low
        low, high = low // 40, -(-high // 40)
        guard = (abs(low) + abs(high)) // 2**40 + 2
        y0, y1 = low - guard, high + guard
        return (
            (x0, y0, x0 + y0, x0 - y1, 2 * x0 + y0, 2 * x0 - y1, x0 + 2 * y0, x0 - 2 * y1, z),
            (x1, y1, x1 + y1, x1 - y0, 2 * x1 + y1, 2 * x1 - y0, x1 + 2 * y1, x1 - 2 * y0, z),
        )

    @staticmethod
    def _field_envelope(pose: Pose) -> tuple[tuple, tuple]:
        return _physical_envelope(_alg_interval(pose.x), _alg_interval(pose.y), pose.z.coeffs())

    @staticmethod
    def _lattice_projection(pose) -> tuple:
        a, b, c, d, _z, _heading = pose
        # 26/15 approximates sqrt(3), making these projections nearly horizontal
        # and vertical. They are EXACT integer linear forms, not rounded positions:
        # the same forms bound moves and query cursors, so no tolerance is needed.
        x, y = 30 * a + 26 * b + 15 * c, 15 * b + 26 * c + 30 * d
        return (*pose[:5], x, y, x + y, x - y)

    @staticmethod
    def _field_projection(pose: Pose) -> tuple:
        # Rational surrogates for 1, sqrt(2), sqrt(3), sqrt(6), scaled by 60.
        # As above, any fixed rational linear forms are conservative. Retain all
        # individual coefficients too, including exact height coefficients.
        weights = (60, 85, 104, 147)
        x = sum(w * c for w, c in zip(weights, pose.x.coeffs(), strict=True))
        y = sum(w * c for w, c in zip(weights, pose.y.coeffs(), strict=True))
        return (*pose.x.coeffs(), *pose.y.coeffs(), *pose.z.coeffs(), x, y, x + y, x - y)

    def extend(self, traversals: int, max_work: int) -> int:
        """Publish only complete layers and return the move expansions spent."""
        spent = 0
        while len(self.layers) <= traversals and not self.saturated:
            previous = self.layers[-1]
            work = sum(len(self.deltas[heading]) for heading in previous)
            if work > max_work - spent:
                break
            spent += work
            layer = dict(previous)  # at most k traversals also includes k - 1
            for heading, (low, high) in previous.items():
                for next_heading, delta_low, delta_high in self.deltas[heading]:
                    next_low = tuple(a + b for a, b in zip(low, delta_low, strict=True))
                    next_high = tuple(a + b for a, b in zip(high, delta_high, strict=True))
                    if next_heading in layer:
                        old_low, old_high = layer[next_heading]
                        next_low = tuple(map(min, old_low, next_low))
                        next_high = tuple(map(max, old_high, next_high))
                    layer[next_heading] = next_low, next_high
            if layer == previous:
                # Empty/zero-motion move pools can stabilize without spending any
                # work. Reuse this fixed point for all depths instead of allocating
                # unbounded identical layers for a large inventory.
                self.saturated = True
            else:
                self.layers.append(layer)
        return spent

    def allows(self, cursor, traversals: int) -> bool:
        if traversals >= len(self.layers) and not self.saturated:
            return True  # the shared preprocessing budget could not finish this depth
        layer = self.layers[min(traversals, len(self.layers) - 1)]
        interval = layer.get(self.heading(cursor))
        return interval is not None and all(
            low <= value <= high
            for low, value, high in zip(interval[0], self.project(cursor), interval[1], strict=True)
        )

    def allows_near(self, cursor, traversals: int, slack: int) -> bool:
        if traversals >= len(self.layers) and not self.saturated:
            return True
        interval = self.layers[min(traversals, len(self.layers) - 1)].get(self.heading(cursor))
        if interval is None:
            return False
        low, high = self.enclose(cursor)
        padding = self._paddings.get(slack)
        if padding is None:
            padding = tuple(-(-slack * norm // _MM_SCALE) for norm in _SLIP_NORMS)
            padding += (0,) * (len(low) - len(_SLIP_AXES))
            self._paddings[slack] = padding
        return all(a - pad <= d and c <= b + pad
                   for a, b, c, d, pad in zip(*interval, low, high, padding, strict=True))


# A planar lattice pose packed into one int: the four coordinates, offset by
# _PACK_BIAS, in 32-bit fields above the heading. Keys are equal exactly when the
# planar poses are, and a move adds a constant per heading, so a reverse layer
# grows by one int addition per pose and move instead of building a tuple.
# Coordinates beyond 2^31 lattice units (107 km) would not fit.
_PACK_BIAS = 1 << 31
_PACK_MASK = (1 << 32) - 1
#: A problem whose anchor, start or base junction lies beyond this many lattice
#: units (53 km) runs on the field engine, as does one with a move of _MOVE_LIMIT
#: units (3.4 km) or more: the reverse tables hold poses at most fifteen moves
#: from the anchor (twelve layers and a three-move probe), so their packed keys
#: keep clear of the 2^31 field limit.
_PACK_LIMIT = 1 << 30
_MOVE_LIMIT = _PACK_LIMIT >> 4


def _packable(pose: tuple) -> bool:
    return all(-_PACK_LIMIT < value < _PACK_LIMIT for value in pose[:4])


def _pack_lattice(pose: tuple) -> int:
    """The key of a lattice pose's planar part, whatever its height."""
    a, b, c, d, _z, heading = pose
    return (((a + _PACK_BIAS) << 100) + ((b + _PACK_BIAS) << 68)
            + ((c + _PACK_BIAS) << 36) + ((d + _PACK_BIAS) << 4) + heading)


def _unpack_lattice(key: int) -> tuple:
    """The planar lattice pose of a key: the inverse of :func:`_pack_lattice`."""
    return ((key >> 100) - _PACK_BIAS, ((key >> 68) & _PACK_MASK) - _PACK_BIAS,
            ((key >> 36) & _PACK_MASK) - _PACK_BIAS, ((key >> 4) & _PACK_MASK) - _PACK_BIAS,
            0, key & 15)


class _CompletionReachability:
    """Bounded reverse reachability for planar poses and heights independently.

    Each complete layer contains ALL projections of cursors that can reach the
    anchor in at most that many traversals. The anchor is the closing target of
    either search mode: a fresh loop must return to the origin face exactly as a
    completion must reach its selected end. Separating height from planar geometry
    avoids multiplying states for bridge routes. The two projections may use
    different routes; that only enlarges the set allowed by this check.

    Reversing a physical route is always another legal route,
    so reversing the cursor, taking a move, and reversing again enumerates every
    predecessor. Ignoring placement constraints makes this an overapproximation:
    absence proves impossibility, while membership still needs the full DFS audit.

    Never use a partly built layer: a depth the table budget cannot yet afford
    stays permissive and is asked again later.

    The same layers bound the loop a walk must drive before it can pass through
    a junction it places itself: ``transit_floor`` proves how many traversals such
    a return loop needs at least, and a free transit through a junction still in
    stock is only granted when the remaining placements can fit both.
    """

    def __init__(self, eng, horizon: int, max_work: int, *, slippage: bool = False,
                 slop: float = 0.0, budget=None) -> None:
        self.eng = eng
        self.horizon = horizon
        #: In slippage mode the return-loop floors ask with the whole gap budget.
        self.padding = _slack_padding(slop) if slippage and slop > 0 else None
        #: *max_work* caps the total; *budget*, when given, is called for the
        #: allowance currently earned (it only grows during one search).
        self.work_limit = max_work
        self.work_used = 0
        self._budget = budget
        #: Whether the latest answer is final. A rejection always is, and so is a
        #: membership found in a published layer; an answer that is permissive only
        #: because a layer was not yet affordable must be asked again later.
        self.decided = True
        # Different geometries can share an endpoint transform. Geometry is not a
        # constraint here, so expand each distinct transform only once.
        endpoints = [
            (apply_move(eng.anchor), apply_move)
            for moves in eng.moves.values()
            for _entry, _exit, apply_move in moves
        ]
        unique = {eng.level(pose): move for pose, move in endpoints}
        self.moves = tuple(unique.values())
        self.rises = {eng.height(pose) - eng.height(eng.anchor) for pose, _ in endpoints}
        # Lattice tables hold packed planar poses (see _pack_lattice) and key()
        # maps a cursor into them; the field keeps exact levelled Pose objects.
        self._lattice = eng.name == "lattice"
        self.key = _pack_lattice if self._lattice else eng.level
        self.layers = [frozenset((self.key(eng.anchor),))]
        self.frontiers = [self.layers[0]]  # the poses each layer added
        self.height_layers = [frozenset((eng.height(eng.anchor),))]
        self.height_frontier = self.height_layers[0]
        self.bounds = _CompletionBounds(eng, slippage=slippage)
        self.near_indices: dict[int, dict] = {}
        self._boxes: dict = {}  # pose -> physical box, computed once per pose
        # Slippage reads a table entry's heading and box through its key; a
        # queried cursor keeps its own entry under its own tuple.
        if self._lattice:
            enclose = self.bounds.enclose
            self._heading = lambda key: key & 15
            self._enclose = lambda key: enclose(_unpack_lattice(key))
        else:
            self._heading, self._enclose = self.bounds.heading, self.bounds.enclose
        # Moves are rigid, so a predecessor is the pose plus a delta that depends
        # only on the heading. Tabulate it once instead of reversing, moving and
        # reversing again for every expansion. A lattice delta is the difference
        # of two packed poses, so one int addition applies it; the field keeps
        # exact Pose deltas.
        headings = range(12) if self._lattice else range(HEADING_STEPS)
        zero = ((lambda h: (0, 0, 0, 0, 0, h)) if self._lattice
                else (lambda h: Pose.make(heading=h)))
        self.predecessors = []
        self.successors = []
        for heading in headings:
            pose = zero(heading)
            deltas = set()
            forward = set()
            for apply_move in self.moves:
                predecessor = eng.level(eng.reverse(apply_move(eng.reverse(pose))))
                successor = eng.level(apply_move(pose))
                if self._lattice:
                    origin = _pack_lattice(pose)
                    deltas.add(_pack_lattice(predecessor) - origin)
                    forward.add(_pack_lattice(successor) - origin)
                else:
                    deltas.add((predecessor.x, predecessor.y, predecessor.heading))
                    forward.add((successor.x, successor.y, successor.heading))
            self.predecessors.append(tuple(deltas))
            self.successors.append(tuple(forward))
        # Geometry-only answers are independent of stock, stubs, and collisions.
        # Keep this cache on the search object; keys contain only immutable poses.
        self.cache: OrderedDict[tuple, bool] = OrderedDict()
        self.cache_hits = 0
        self.checks = 0
        #: Per junction type the solver may place: from the exit of each of its
        #: routes, the reversed pose of every spare port a later transit could
        #: enter, retargeted onto the anchor.
        self.return_queries: dict[str, tuple] = {}
        self._floors: dict[str, tuple[int, int, bool]] = {}

    @property
    def work_left(self) -> int:
        allowance = self.work_limit
        if self._budget is not None:
            allowance = min(allowance, self._budget())
        return allowance - self.work_used

    def transit_floor(self, pid: str) -> int:
        """Traversals proven too few for a loop back to a junction of type *pid*.

        No return query lies in any complete layer up to the returned depth, so
        such a loop needs more traversals than that. Grows as layers are published
        until the first layer containing a return query fixes it for good.
        """
        queries = self.return_queries.get(pid)
        if not queries:
            return -1
        known, floor, final = self._floors.get(pid, (0, -1, False))
        depth = len(self.layers)
        if final or known >= depth:
            return floor
        key, height = self.key, self.eng.height
        for k in range(known, depth):
            layer, heights = self.layers[k], self.height_layers[k]
            if any(
                height(query) in heights and (
                    key(query) in layer if self.padding is None
                    else self._near_layer(query, k, self.padding)
                )
                for query in queries
            ):
                floor, final = k - 1, True
                break
            floor = k
        self._floors[pid] = (depth, floor, final)
        return floor

    def allows(self, cursor, traversals: int, slack: float | None = None) -> bool:
        # Published layers never change, so a decided answer is exactly what a
        # fresh evaluation would return; only decided answers are cached.
        key = (cursor, traversals) if slack is None else (cursor, traversals, slack)
        result = self.cache.get(key)
        if result is not None:
            self.cache_hits += 1
            self.cache.move_to_end(key)
            self.decided = True
            return result
        result = self._allows(cursor, traversals, slack)
        if self.decided:
            if len(self.cache) >= 4096:
                self.cache.popitem(last=False)
            self.cache[key] = result
        return result

    def _ensure_heights(self, traversals: int) -> bool:
        """Publish height layers up to *traversals*; they stay small and cheap."""
        while len(self.height_layers) <= traversals:
            work = len(self.height_frontier) * len(self.rises)
            if work > self.work_left:
                return False
            self.work_used += work
            previous = self.height_layers[-1]
            frontier = {
                height + rise for height in self.height_frontier for rise in self.rises
            } - previous
            self.height_frontier = frontier
            self.height_layers.append(previous | frontier)
        return True

    def _ensure_layers(self, traversals: int) -> bool:
        """Publish planar layers up to *traversals*; False leaves the query permissive."""
        predecessors = self.predecessors
        while len(self.layers) <= traversals:
            work = len(self.frontiers[-1]) * len(self.moves)
            if work > self.work_left:
                return False
            self.work_used += work
            previous = self.layers[-1]
            frontier = set()
            if self._lattice:
                for key in self.frontiers[-1]:
                    for delta in predecessors[key & 15]:
                        predecessor = key + delta
                        if predecessor not in previous:
                            frontier.add(predecessor)
            else:
                for pose in self.frontiers[-1]:
                    x, y = pose.x, pose.y
                    for dx, dy, next_heading in predecessors[pose.heading]:
                        predecessor = Pose(x + dx, y + dy, 0, next_heading)
                        if predecessor not in previous:
                            frontier.add(predecessor)
            self.frontiers.append(frontier)
            self.layers.append(previous | frontier)
        return True

    def _probe(self, cursor, depth: int, gap: int, padding: int | None) -> bool | None:
        """Decide membership in the layer *gap* beyond *depth* by expanding forward.

        A pose reaches the anchor within depth + gap moves exactly when some pose
        at most gap forward moves ahead of it lies in the layer of depth: a route
        of at least gap moves passes such a pose after gap moves, and a shorter
        route ends at the anchor, which every layer contains. Slippage translates
        the remainder of a route, never its first moves, so the near test at the
        built depth serves the same purpose. None means the work cap was hit.
        """
        layer = self.layers[depth]
        successors = self.successors
        lattice = self._lattice
        boxes, enclose, heading_of = self._boxes, self._enclose, self._heading
        near_group = self._near_group
        frontier = {self.key(cursor)}
        expanded = 0
        for step in range(gap + 1):
            if step:
                grown = set()
                if lattice:
                    for key in frontier:
                        for delta in successors[key & 15]:
                            grown.add(key + delta)
                else:
                    for pose in frontier:
                        x, y = pose.x, pose.y
                        for dx, dy, next_heading in successors[pose.heading]:
                            grown.add(Pose(x + dx, y + dy, 0, next_heading))
                frontier = grown
                expanded += len(grown)
                if expanded > _PROBE_WORK:
                    return None
            if padding is None:
                if not frontier.isdisjoint(layer):
                    return True
                continue
            index = self.near_indices.get(depth)
            if index is None:
                index = self._near_index(depth)
            for pose in frontier:
                group = index.get(heading_of(pose))
                if group is None:
                    continue
                box = boxes.get(pose)
                if box is None:
                    low, high = enclose(pose)
                    box = boxes[pose] = (low[0], high[0], low[1], high[1])
                if near_group(box, group, padding):
                    return True
        return False

    def _allows(self, cursor, traversals: int, slack: float | None = None) -> bool:
        self.checks += 1
        self.decided = True
        self.work_used += self.bounds.extend(traversals, self.work_left)
        # One accumulated budget covers every remaining forced transit and the
        # final joint. Translations add; heading and height never acquire tolerance.
        padding = None if slack is None else _slack_padding(slack)
        if padding is None:
            possible = self.bounds.allows(cursor, traversals)
        else:
            possible = self.bounds.allows_near(cursor, traversals, padding)
        if not possible:
            return False
        # An envelope depth not yet affordable leaves its permissive answer open.
        envelope_decided = traversals < len(self.bounds.layers) or self.bounds.saturated
        if traversals > self.horizon + _PROBE_DEPTH:
            self.decided = envelope_decided
            return True
        if not self._ensure_heights(traversals):
            self.decided = False
            return True
        if self.eng.height(cursor) not in self.height_layers[traversals]:
            return False
        # A pose the exact table reaches lies inside every envelope of that depth,
        # so a membership answer is final whether or not the envelope was built.
        if self._ensure_layers(min(traversals, self.horizon)) and traversals <= self.horizon:
            if padding is None:
                return self.key(cursor) in self.layers[traversals]
            return self._near_layer(cursor, traversals, padding)
        depth = len(self.layers) - 1
        gap = traversals - depth
        if gap > _PROBE_DEPTH:
            self.decided = False
            return True
        answer = self._probe(cursor, depth, gap, padding)
        if answer is None:
            self.decided = False
            return True
        return answer

    def _near_index(self, traversals: int) -> dict:
        """Boxes of a layer by heading, sorted by their left edge.

        Layers are cumulative, so the index of depth k is the index of depth k-1
        plus the boxes of the poses that depth added; each pose's box is computed
        once and shared by every depth that contains it.
        """
        boxes, enclose, heading_of = self._boxes, self._enclose, self._heading
        start = max(k for k in range(traversals + 1) if k in self.near_indices or k == 0)
        grouped: dict[int, list] = {}
        if start in self.near_indices:
            grouped = {heading: list(group[0])
                       for heading, group in self.near_indices[start].items()}
            start += 1
        for depth in range(start, traversals + 1):
            for pose in self.frontiers[depth]:
                box = boxes.get(pose)
                if box is None:
                    low, high = enclose(pose)
                    box = boxes[pose] = (low[0], high[0], low[1], high[1])
                grouped.setdefault(heading_of(pose), []).append(box)
            index = {}
            for heading, group in grouped.items():
                group.sort()
                index[heading] = (group, tuple(box[0] for box in group),
                                  max(box[1] - box[0] for box in group),
                                  (group[0][0], max(box[1] for box in group),
                                   min(box[2] for box in group), max(box[3] for box in group)))
            self.near_indices[depth] = index
            grouped = {heading: list(group) for heading, group in grouped.items()}
        return self.near_indices[traversals]

    def _near_layer(self, cursor, traversals: int, slack: int) -> bool:
        """Query a complete short layer by physical bounding boxes, not coefficients.

        Sorted x intervals avoid scanning the whole layer for every candidate.
        Box-to-box distance bounds the Euclidean gap from below. The DFS still
        decides the actual fit and audits all of its links and collisions.
        """
        index = self.near_indices.get(traversals)
        if index is None:
            index = self._near_index(traversals)
        group = index.get(self.bounds.heading(cursor))
        if group is None:
            return False
        box = self._boxes.get(cursor)
        if box is None:
            low, high = self.bounds.enclose(cursor)
            box = self._boxes[cursor] = (low[0], high[0], low[1], high[1])
        return self._near_group(box, group, slack)

    @staticmethod
    def _near_group(box: tuple, group: tuple, slack: int) -> bool:
        """Is *box*, grown by *slack*, within reach of some box of one heading group?

        The group's extremes reject most far-away queries with four comparisons;
        the sorted scan then decides the rest exactly as before.
        """
        x0, x1, y0, y1 = box
        left, right = x0 - slack, x1 + slack
        bottom, top = y0 - slack, y1 + slack
        boxes, starts, width, (gx0, gx1, gy0, gy1) = group
        if gx1 < left or gx0 > right or gy1 < bottom or gy0 > top:
            return False
        for i in range(bisect_left(starts, left - width), bisect_right(starts, right)):
            b = boxes[i]
            if b[1] >= left and b[2] <= top and b[3] >= bottom:
                dx = max(0, b[0] - x1, x0 - b[1])
                dy = max(0, b[2] - y1, y0 - b[3])
                if dx * dx + dy * dy <= slack * slack:
                    return True
        return False


@dataclass(frozen=True, slots=True)
class _Place:
    piece_id: str
    entry: int
    exit: int


@dataclass(frozen=True, slots=True)
class _Transit:
    placement: int  # layout index of the piece re-entered: base placements come first
    entry: int
    exit: int


def _canonical_signature(
    steps: Sequence[object],
    canon_for: Mapping[str, Mapping[tuple[int, int], tuple[int, int]]],
    base_pids: Sequence[str] = (),
    cyclic: bool = True,
    mirror_for: Mapping[str, Mapping[tuple[int, int], tuple[int, int] | None]] | None = None,
    closing_stub: tuple[int, int] | None = None,
    landings_for: Mapping[str, Mapping[tuple[int, int], tuple]] | None = None,
    exact: bool = False,
) -> tuple:
    """Loop signature invariant to starting piece, direction, and reflection.

    Three normalisations make the comparison sound:

    * every (entry, exit) is mapped through the piece's canonical-traversal table, so
      a reversed straight -- mechanically ``(1, 0)`` -- matches the ``(0, 1)`` the
      forward search emits;
    * pieces visited more than once (a figure-eight's crossing) are identified by a
      per-candidate ordinal of *first appearance*, not by which visit the search
      happened to place them on -- rotation and reversal both move that visit around;
    * the mirror image is generated explicitly via each piece's mirror-traversal
      table.  (Walking a chiral loop backwards is NOT its mirror image -- reversal
      alone only collapses reflection twins of loops that are themselves symmetric.)

    Completion searches (growing between two fixed ends of an existing layout) pass
    ``cyclic=False``: their step sequences are paths anchored to the base, so
    rotation, reversal and mirroring would all conflate genuinely different
    completions.  ``base_pids`` names the pre-existing placements so transits through
    them resolve to a piece id. Their placement indices remain fixed, including
    the closing stub: distinct junctions in a fixed base are not interchangeable.
    """
    # (instance, pid, entry, exit): `instance` identifies the physical piece.  Instance
    # ids share one space: base placements keep their layout index; grown pieces get
    # n_base + (placement ordinal); transits reference either kind directly.
    n_base = len(base_pids)
    place_pids = [s.piece_id for s in steps if isinstance(s, _Place)]

    def pid_of(instance: int) -> str:
        return base_pids[instance] if instance < n_base else place_pids[instance - n_base]

    visits: list[tuple[int, str, int, int]] = []
    ordinal = 0
    for s in steps:
        if isinstance(s, _Place):
            visits.append((n_base + ordinal, s.piece_id, s.entry, s.exit))
            ordinal += 1
        else:
            visits.append((s.placement, pid_of(s.placement), s.entry, s.exit))

    def normalise(seq: list[tuple[int, str, int, int]], fresh: dict | None = None) -> tuple:
        if fresh is None:
            fresh = {} if cyclic else {i: i for i in range(n_base)}
        out = []
        for inst, pid, entry, exit_ in seq:
            if inst not in fresh:
                fresh[inst] = len(fresh)
            table = canon_for.get(pid)
            if table is not None:
                entry, exit_ = table.get((entry, exit_), (entry, exit_))
            out.append((fresh[inst], pid, entry, exit_))
        return tuple(out)

    def mirror_of(seq: list[tuple[int, str, int, int]]):
        out: list[tuple[int, str, int, int]] = []
        for inst, pid, entry, exit_ in seq:
            partner = mirror_for.get(pid, {}).get((entry, exit_)) if mirror_for else None
            if partner is None:
                return None  # a single-handed piece: no buildable mirror twin
            out.append((inst, pid, partner[0], partner[1]))
        return out

    if closing_stub is not None:
        # A fresh reversing loop is anchored at its open tail: only reflection
        # is a symmetry. A completion is anchored to the entire fixed base, so
        # even reflection can change the resulting layout. In both modes the
        # closing joint is part of the identity, appended as a final token.
        stub_inst, stub_port = closing_stub

        def landings(seq) -> tuple | None:
            # A base junction's ports are fixed by the base; a grown one's are
            # numbered by the traversal that places it in *seq*.
            if stub_inst < n_base or landings_for is None:
                return None
            visit = next((v for v in seq if v[0] == stub_inst), None)
            return None if visit is None else landings_for.get(visit[1], {}).get(visit[2:])

        def with_join(seq, port: int) -> tuple:
            placed = landings(seq)
            if placed is not None:
                port = placed[0][port]  # the port as the canonical traversal numbers it
            fresh: dict[int, int] = {} if cyclic else {i: i for i in range(n_base)}
            out = normalise(seq, fresh)
            ordinal = fresh.setdefault(stub_inst, len(fresh))
            return out + (("J", ordinal, port),)

        walks = [(visits, stub_port)]
        # The lobe after the closing junction can be driven either way round:
        # entering the junction the same way, the walk leaves by the stub port
        # instead and closes into the old exit. An exact closure builds the same
        # layout both ways; a forced fit has its misfit at the closing joint, so
        # its two walks are different layouts.
        first = next((k for k, visit in enumerate(visits) if visit[0] == stub_inst), None)
        if exact and first is not None:
            inst, pid, entry, exit_ = visits[first]
            if (entry, stub_port) in canon_for.get(pid, {}):
                lobe = [(i, p, x, e) for (i, p, e, x) in reversed(visits[first + 1:])]
                walks.append((visits[:first] + [(inst, pid, entry, stub_port)] + lobe, exit_))
        # A fresh walk may as well start by another open port of its first piece
        # that is routed to the port it leaves by: the same layout, anchored there.
        if cyclic:
            for walk, port in list(walks):
                inst, pid, entry, exit_ = walk[0]
                used = {entry, exit_, *(p for i, _pid, e, x in walk[1:] if i == inst
                                        for p in (e, x))}
                if stub_inst == inst:
                    used.add(port)
                for other, leaves in canon_for.get(pid, {}):
                    if leaves == exit_ and other not in used:
                        walks.append(([(inst, pid, other, exit_)] + walk[1:], port))
        candidates = []
        for walk, port in walks:
            candidates.append(with_join(walk, port))
            mirrored = mirror_of(walk) if cyclic else None
            placed = landings(walk)
            if mirrored is not None and placed is not None and placed[1] is not None:
                candidates.append(with_join(mirrored, placed[1][port]))
        return min(candidates)

    if not cyclic:
        return normalise(visits)

    sequences = [visits, [(inst, pid, x, e) for (inst, pid, e, x) in reversed(visits)]]
    mirrored = mirror_of(visits)
    if mirrored is not None:
        sequences.append(mirrored)
        sequences.append([(inst, pid, x, e) for (inst, pid, e, x) in reversed(mirrored)])

    n = len(visits)
    # The lexicographic minimum over every rotation of every sequence, built
    # one element at a time: only the rotations still tied on the prefix are
    # extended, so a rotation that loses on an early element is never
    # normalised in full. The result is exactly min(normalise(rotation)).
    live = [(seq, start, {}) for seq in sequences for start in range(n)]
    prefix = []
    for k in range(n):
        best = None
        keep = []
        for candidate in live:
            seq, start, fresh = candidate
            inst, pid, entry, exit_ = seq[(start + k) % n]
            ordinal = fresh.get(inst)
            if ordinal is None:
                ordinal = fresh[inst] = len(fresh)
            table = canon_for.get(pid)
            if table is not None:
                entry, exit_ = table.get((entry, exit_), (entry, exit_))
            element = (ordinal, pid, entry, exit_)
            if best is None or element < best:
                best = element
                keep = [candidate]
            elif element == best:
                keep.append(candidate)
        prefix.append(best)
        live = keep
    return tuple(prefix)


_NO_LINKS: frozenset[int] = frozenset()


def _overlapped(
    field: CollisionField, placements: Sequence[Placement], bodies: Sequence[tuple],
    index: int, ignore: set[int] | frozenset[int], clearance: float,
) -> frozenset[int]:
    """The placements that the one at *index* overlaps, besides those in *ignore*,
    itself among them: *bodies* has the clouds of each, and *field* exactly those."""
    arch = placements[index].piece.underpass
    if not any(field.clashes(pts, half, ignore, underpass=arch) for pts, half in bodies[index]):
        return _NO_LINKS
    own = CollisionField(clearance=clearance)
    for pts, half in bodies[index]:
        own.add(index, pts, half, underpass=arch)
    return frozenset(
        other for other, clouds in enumerate(bodies)
        if other not in ignore and any(
            own.clashes(pts, half, _NO_LINKS, underpass=placements[other].piece.underpass)
            for pts, half in clouds))


def _solution_overlaps(
    layout: Layout, n_base: int, clearance: float, spacing: float
) -> bool:
    """Independent overlap audit of a finished solution.

    The search prunes colliding placements as it goes, but its exemption
    bookkeeping is intricate (anchors, stubs, transits, forced fits).  This
    checks the assembled layout against its real link graph: a solution is
    rejected if any piece the search added (index >= *n_base*) overlaps a
    placement it is not directly joined to.  A placement's body is the one the
    links leave it: past a connector nothing is joined to it reaches as far as a
    tab, not half its width (:meth:`PieceType.body_clouds`).

    Contact inside the base, the first *n_base* placements as they are joined
    among themselves, is the caller's business and stays exempt.  A placement of
    the base that an added piece is joined to has its half disc at that end
    again: it is checked with it as the added pieces are, but for the placements
    it overlaps in the base already.  Over a base free of overlaps, so is every
    solution that passes.
    """
    placements = layout.placements
    count = len(placements)
    n_base = min(n_base, count)
    neighbours: dict[int, set[int]] = {}
    within = [0] * n_base  # per base placement, a bit for each connector joined inside the base
    grown: set[int] = set()  # the base's placements that an added piece is joined to
    for (ai, ap), (bi, _bp) in layout.links.items():
        neighbours.setdefault(ai, set()).add(bi)
        if 0 <= ai < n_base and ap >= 0:
            if n_base <= bi < count:
                grown.add(ai)
            else:
                within[ai] |= 1 << ap
    open_ports = layout.open_ports()
    check = CollisionField(clearance=clearance)
    # The base as it lies without the added pieces, unchecked.
    bodies = []
    for index in range(n_base):
        placement = placements[index]
        ports = _open_ports(placement.piece, within[index]) if index in grown else open_ports[index]
        bodies.append(placement.body_clouds(spacing, ports))
        for pts, half in bodies[index]:
            check.add(index, pts, half, underpass=placement.piece.underpass)
    known = {index: _overlapped(check, placements, bodies, index,
                                neighbours[index] | {index}, clearance)
             for index in sorted(grown)}
    # Then its placements that grew, as they now are, and the added pieces.
    for index in (*sorted(grown), *range(n_base, count)):
        placement = placements[index]
        clouds = placement.body_clouds(spacing, open_ports[index])
        arch = placement.piece.underpass
        ignore: set[int] | frozenset[int] = neighbours.get(index, _NO_LINKS)
        if index < n_base:
            ignore = ignore | known[index] | {index}
        if any(check.clashes(pts, half, ignore, underpass=arch) for pts, half in clouds):
            return True
        for pts, half in clouds:
            check.add(index, pts, half, underpass=arch)
    return False


class _OverlapAudit:
    """The overlap audit of :func:`_solution_overlaps` over one fixed base.

    A closing problem audits every candidate over the same base placements, so
    they are sampled and binned once. Consecutive candidates of one search
    share their first placements, so the field keeps a candidate's placements
    and the next candidate pops only those it does not share. A placement's
    verdict depends on the placements before it, its own samples and the
    indices it is linked to, so a kept placement, identified by its piece and
    frame objects, an unchanged link set and the same connectors joined to
    nothing, has already seen exactly the point tests the standalone audit runs.

    The base lies in the field as its own links leave it. A placement of the
    base that an added piece is joined to reaches half a width past that end
    again: it enters the field once more as it then is, ahead of the candidate's
    own placements and checked as they are, and stays for the candidates that
    join the same ends. A layout that does not start with the base, lacks one of
    its links or joins two of its ends to each other is audited standalone.
    """

    def __init__(self, base: Layout | None, clearance: float, spacing: float) -> None:
        self.base = base.placements if base is not None else ()
        self.clearance, self.spacing = clearance, spacing
        self.field = CollisionField(clearance=clearance)
        #: The base's links, and per placement of the base a bit for each connector
        #: they join.
        self.base_links: Mapping[tuple[int, int], tuple[int, int]] = (
            base.links if base is not None else {})
        self.base_joined = _joined_ports(self.base_links, len(self.base))
        beside: dict[int, set[int]] = {}
        for (ai, _ap), (bi, _bp) in self.base_links.items():
            beside.setdefault(ai, set()).add(bi)
        bodies = []
        for index, placement in enumerate(self.base):
            ports = _open_ports(placement.piece, self.base_joined[index])
            bodies.append(placement.body_clouds(spacing, ports))
            for pts, half in bodies[index]:
                self.field.add(index, pts, half, underpass=placement.piece.underpass)
        #: Per placement of the base with a connector open, what it is not checked
        #: against once an added piece is joined to it: itself, the placements the
        #: base joins it to and those it overlaps in the base already, which is the
        #: caller's business.
        self.base_exempt: dict[int, frozenset[int]] = {}
        for index, placement in enumerate(self.base):
            if _open_ports(placement.piece, self.base_joined[index]):
                ignore = beside.get(index, set()) | {index}
                self.base_exempt[index] = frozenset(ignore) | _overlapped(
                    self.field, self.base, bodies, index, ignore, clearance)
        #: What lies in the field beyond the base, in field order: its index, the
        #: placement, the placements it was not checked against, its open
        #: connectors, its clouds.
        self.pushed: list[tuple[int, Placement, frozenset[int] | set[int],
                                frozenset[int], int]] = []

    def overlaps(self, layout: Layout) -> bool:
        placements = layout.placements
        n_base = len(self.base)
        count = len(placements)
        # Assembled and expanded layouts carry the base's own placement objects,
        # so identity settles the prefix without comparing exact frames.
        if count < n_base or (
            any(p is not q for p, q in zip(placements, self.base, strict=False))
            and placements[:n_base] != self.base
        ):
            return _solution_overlaps(layout, n_base, self.clearance, self.spacing)
        base_links = self.base_links
        kept_links = 0  # the base's links that the layout has
        joined = [0] * (count - n_base)  # per added placement, a bit for each connector joined
        linked: dict[int, set[int]] = {}  # the placements each of those is linked to
        grown: dict[int, int] = {}  # per base placement, a bit for each connector they join
        for end, other in layout.links.items():
            ai, ap = end
            bi = other[0]
            if ai >= n_base:
                if ai < count and ap >= 0:
                    joined[ai - n_base] |= 1 << ap
                linked.setdefault(ai, set()).add(bi)
            elif n_base <= bi < count and ai >= 0 and ap >= 0:
                grown[ai] = grown.get(ai, 0) | 1 << ap
            elif base_links.get(end) == other:
                kept_links += 1
            else:  # two ends of the base joined to each other, or a link to no placement
                return _solution_overlaps(layout, n_base, self.clearance, self.spacing)
        if kept_links != len(base_links):
            return _solution_overlaps(layout, n_base, self.clearance, self.spacing)
        # The base's placements that grew come again as they then are, then the
        # added pieces: each checked against all before it but those it is linked to.
        # The added pieces a grown one is joined to come after it: it is exempt from
        # the same placements whatever the candidate, and kept for the next one.
        wanted: list[tuple[int, frozenset[int] | set[int], frozenset[int]]] = []
        for index in sorted(grown):
            exempt = self.base_exempt.get(index)
            if exempt is None:  # a link from a face that nothing can be joined to
                return _solution_overlaps(layout, n_base, self.clearance, self.spacing)
            wanted.append((index, exempt, _open_ports(
                placements[index].piece, self.base_joined[index] | grown[index])))
        wanted += [(index, linked.get(index, _NO_LINKS),
                    _open_ports(placements[index].piece, joined[index - n_base]))
                   for index in range(n_base, count)]
        field, spacing, pushed = self.field, self.spacing, self.pushed
        keep = 0
        for (index, ignore, ports), (was, kept, kept_ignore, kept_ports, _clouds) in zip(
                wanted, pushed, strict=False):
            placement = placements[index]
            if index != was or (placement is not kept and (
                    placement.piece is not kept.piece or placement.frame is not kept.frame)):
                break
            if ignore != kept_ignore or ports != kept_ports:
                break
            keep += 1
        while len(pushed) > keep:
            for _cloud in range(pushed.pop()[4]):
                field.pop()
        for index, ignore, ports in wanted[keep:]:
            placement = placements[index]
            clouds = placement.body_clouds(spacing, ports)
            arch = placement.piece.underpass
            if any(field.clashes(pts, half, ignore, underpass=arch) for pts, half in clouds):
                return True
            for pts, half in clouds:
                field.add(index, pts, half, underpass=arch)
            pushed.append((index, placement, ignore, ports, len(clouds)))
        return False


# --------------------------------------------------------------------------------------
# Configuration and results
# --------------------------------------------------------------------------------------

#: Placements a search stacks at most: far beyond any real box.
_MAX_SEARCH_DEPTH = 400
#: Each placement or transit of a walk is one nested generator frame. A walk stops
#: at this many, well inside Python's default recursion limit with its callers on
#: the stack too, however many base junctions it could still pass through.
_MAX_WALK_STEPS = 2 * _MAX_SEARCH_DEPTH
#: A distance and a turn no walk makes: what a search with no closing target yet
#: has to cover, so that it is pruned unless a junction's stub brings one.
_NO_TARGET = (1e300, 1 << 60)


@dataclass(frozen=True, slots=True)
class SolverConfig:
    """Knobs for the search."""

    slop: float = 0.0  # total closing gap allowed, mm; 0 = exact closures only
    #: Newly placed pieces in completion mode; zero permits existing-junction
    #: transits without spending inventory (an empty fresh loop is never emitted).
    min_pieces: int = 4
    #: Upper bound on pieces placed (loop length / grown completion length).  With a
    #: huge inventory an unbounded depth-first dive is the enemy: a 300 mm gap needs
    #: a dozen pieces, not two hundred.  None = no bound beyond the recursive search's
    #: own ``_MAX_SEARCH_DEPTH``. Either, and a walk cut at ``_MAX_WALK_STEPS``,
    #: reports ``stop_reason="piece_limit"``.
    max_pieces: int | None = None
    max_results: int = 100
    max_nodes: int = 2_000_000
    use_all_pieces: bool = False
    #: Also accept layouts that close into an open junction stub instead of the
    #: anchor -- a teardrop whose walk ends against its own switch's other branch.
    #: On a stem-tailed one the train keeps exiting through the stem toward the open
    #: tail, where a direction-change action stone turns it back (through switches
    #: the train can trail through, which the modern ones are); a branch-tailed one
    #: takes it into its lobe for good. explore's is_stem_tailed tells them apart.
    reversing_loops: bool = False
    #: Accept ordinary closed circuits. Off, a fresh search with reversing_loops
    #: looks for teardrops alone, and passes over every walk that could only close
    #: a plain loop instead of finding the loops to no purpose.
    plain_loops: bool = True
    #: Arithmetic backend: "auto" uses the integer lattice engine whenever the whole
    #: problem fits the 30-degree grid (every built-in piece does) and falls back to
    #: the general field otherwise; "lattice"/"field" force one, for tests.
    engine: str = "auto"
    #: Exact reverse reachability for this many final placements of a loop or a
    #: completion, supplemented by longer linear bounds. Zero disables both; they share
    #: a preprocessing allowance, sized by max_nodes, that grows with the DFS nodes a
    #: search spends (_completion_budget). Slop fits use physical distance
    #: enclosures with the remaining total gap budget.
    completion_lookahead: int = 10
    #: Optional extra acceptance audit, applied BEFORE the result limit. Rejected
    #: candidates do not consume result slots. Used to validate expanded bridge
    #: assemblies against their actual component joints, not macro exemptions.
    solution_filter: object = None

    def __post_init__(self) -> None:
        if self.solution_filter is not None and not callable(self.solution_filter):
            raise ValueError("solution_filter must be callable or None")
        if not math.isfinite(self.slop) or self.slop < 0:
            raise ValueError("slop must be finite and non-negative")
        for name, minimum in (("min_pieces", 0), ("max_results", 1), ("max_nodes", 1)):
            value = getattr(self, name)
            if type(value) is not int or value < minimum:
                raise ValueError(f"{name} must be an integer >= {minimum}")
        if self.max_pieces is not None and (
            type(self.max_pieces) is not int or self.max_pieces < 1
        ):
            raise ValueError("max_pieces must be a positive integer or None")
        if type(self.completion_lookahead) is not int or not 0 <= self.completion_lookahead <= 12:
            raise ValueError("completion_lookahead must be an integer from 0 to 12")


@dataclass
class SolveStats:
    nodes: int = 0
    pruned_collision: int = 0
    pruned_completion: int = 0
    completion_states: int = 0  # planar states in the largest complete reverse layer
    duration_s: float = 0.0
    aborted: bool = False  # stopped by max_nodes
    engine: str = ""  # which arithmetic backend ran
    #: Candidates rejected by the final actual-link overlap audit. A potential
    #: future joint exempted during search may not be realized in the final trace;
    #: these overlapping candidates are counted here, never returned.
    dropped_overlap: int = 0
    #: True only after exhausting the entire inventory, not a capped search.
    complete: bool = False
    stop_reason: str = "not_started"
    max_pieces_searched: int = 0
    completion_height_states: int = 0
    completion_work: int = 0
    completion_bound_depth: int = 0
    completion_bound_states: int = 0  # retained heading envelopes across all depths
    completion_checks: int = 0  # geometric queries actually evaluated
    completion_cache_hits: int = 0  # repeated queries answered by the per-search cache


@dataclass
class Solution:
    """One distinct closed layout."""

    layout: Layout
    steps: tuple[object, ...]
    gap: float  # closing gap in mm; 0.0 for exact closures
    exact: bool
    open_stubs: int
    signature: tuple
    #: "loop" -- an ordinary closed circuit; "reversing" -- closes into a junction
    #: stub, leaving a tail open (see SolverConfig.reversing_loops).
    kind: str = "loop"

    @property
    def piece_count(self) -> int:
        return len(self.layout)


@dataclass
class SolveResult:
    solutions: list[Solution]
    stats: SolveStats


# --------------------------------------------------------------------------------------
# The search
# --------------------------------------------------------------------------------------


@dataclass
class SearchLimits:
    """Mutable budgets for one explicitly owned, resumable completion iterator.

    Increasing these limits does not restart DFS. ``close()`` the iterator when
    abandoning it; retained geometry belongs to this problem, never to a global
    session cache. Checkpoints bound nodes between yields, not wall-clock latency.
    """

    max_nodes: int = 250_000
    max_results: int = 50
    max_pieces: int = 26
    quantum: int = 32

    def validate(self) -> None:
        for name in ("max_nodes", "max_results", "max_pieces", "quantum"):
            if type(getattr(self, name)) is not int or getattr(self, name) < 1:
                raise ValueError(f"{name} must be a positive integer")


def solve(
    inventory: Mapping[str, int],
    pieces: Mapping[str, PieceType],
    config: SolverConfig | None = None,
    *,
    base: Layout | None = None,
    grow_from: tuple[int, int] | None = None,
    close_onto: tuple[int, int] | None = None,
) -> SolveResult:
    """Run the exact solver to its configured limits (see :func:`solve_steps`).

    Interactive callers use ``solve_steps(..., limits=SearchLimits(...))`` instead.
    """
    iterator = solve_steps(inventory, pieces, config, base=base,
                           grow_from=grow_from, close_onto=close_onto)
    try:
        while True:
            next(iterator)
    except StopIteration as done:
        return done.value
    finally:
        iterator.close()


def solve_steps(
    inventory: Mapping[str, int],
    pieces: Mapping[str, PieceType],
    config: SolverConfig | None = None,
    *,
    base: Layout | None = None,
    grow_from: tuple[int, int] | None = None,
    close_onto: tuple[int, int] | None = None,
    limits: SearchLimits | None = None,
) -> Generator[dict, None, SolveResult]:
    """Find closed loops buildable from *inventory*.

    Loop mode (default): search fresh loops from scratch, the shortest first.

    Completion mode (*base* given): keep every placed piece of *base* where it is and
    search for ways to connect its open end *grow_from* to its open end *close_onto*
    using the inventory -- the "I built this much by hand, close it for me" question.
    When the two ends are omitted they default to the last and first open end of the
    base layout.  Base pieces participate fully: they collide, and open branches of
    base junctions may be transited through.

    Args:
        inventory: piece id -> available count (the *spare* pieces, in completion mode).
        pieces: the catalogue those ids refer to.
        config: search options; the defaults suit a shoebox of track.  In completion
            mode ``min_pieces`` counts only newly grown pieces, so callers closing a
            small gap will want ``min_pieces=1``.
        base: existing layout to complete.
        grow_from: open end of *base* the new track grows out of.
        close_onto: open end of *base* the new track must finally mate with.
        limits: mutable node, result and completion-depth bounds that replace the
            config's; ``config.max_nodes`` still sizes the reverse tables' base
            allowance.

    Yields:
        With mutable limits, progress/solution/limit checkpoints. Increase a
        budget and advance to continue, or close to release retained state.
        Piece-depth continuation applies to completion mode; fresh-loop mode
        deepens only to its configured depth. The return value is a
        SolveResult containing distinct solutions (loop mode: deduplicated up
        to rotation, reflection and starting point), each with a rebuilt
        :class:`~duplotrain.layout.Layout`, plus counters describing how the search went.
    """
    cfg = config or SolverConfig()
    if limits is not None:
        limits.validate()
    check_inventory(inventory, pieces)

    if not cfg.plain_loops and (base is not None or not cfg.reversing_loops):
        raise ValueError("plain_loops=False looks for fresh teardrops alone: "
                         "it needs reversing_loops and no base layout")
    if base is None:
        if grow_from is not None or close_onto is not None:
            raise ValueError("grow_from/close_onto only make sense with a base layout")
        base_pids: list[str] = []
    else:
        opens = base.connectable_ends()
        if grow_from is None and close_onto is None and len(opens) >= 2:
            grow_from, close_onto = opens[-1], opens[0]
        if grow_from is None or close_onto is None or grow_from == close_onto:
            raise ValueError("completion needs two distinct open ends of the base layout")
        for end in (grow_from, close_onto):
            # Later code compares indices literally: a negative alias of a real
            # port would pass the lookups below and then never match itself.
            if (not isinstance(end, tuple) or len(end) != 2
                    or any(type(value) is not int for value in end)
                    or not 0 <= end[0] < len(base.placements)
                    or not 0 <= end[1] < len(base.placements[end[0]].piece.ports)):
                raise ValueError(f"end {end!r} is not a port of the base layout")
        for end in (grow_from, close_onto):
            if end in base.links:
                raise ValueError(f"end {end} of the base layout is already connected")
        for end in (grow_from, close_onto):
            if base.is_sealed(end):
                raise ValueError(f"end {end} is a sealed buffer face; track cannot grow there")
        if base.pose_of(grow_from).connects_to(base.pose_of(close_onto)):
            base.join(grow_from, close_onto)  # names why they cannot join, if so
            raise ValueError(
                "those ends already mate exactly; join them with Layout.join instead"
            )
        base_pids = [p.piece.id for p in base.placements]

    counts, tips = _placeable(
        inventory, pieces, base,
        None if base is None else _walk_ends(base, grow_from, close_onto),
        tails=base is None and cfg.reversing_loops)
    # A walk has one open tip: of the pieces only a tail's tip takes, it places one.
    counts.update(dict.fromkeys(tips, 1))
    piece_ids = sorted(counts)
    piece_obj: dict[str, PieceType] = {pid: pieces[pid] for pid in piece_ids}
    if base is not None:
        for placement in base.placements:
            piece_obj.setdefault(placement.piece.id, placement.piece)
    # Closed base pieces are obstacles, not spare traversal moves. Base-only
    # junctions contribute just their still-usable free routes to the relaxation.
    moves_by_piece = _completion_moves(piece_obj, counts, base, grow_from, close_onto)
    # Tie-break rank for move ordering: with a broad inventory many moves share a
    # heuristic score (a level crossing "ahead" lands exactly where a straight does);
    # plain running track must win those ties or the search drowns in exotic-piece
    # subtrees.  0 = plain flat track, 1 = flat with quirks (overhang), 2 = junctions
    # and anything that changes elevation.
    def _rank(pid: str) -> int:
        piece = pieces[pid]
        if piece.is_junction:
            return 2
        if any(m.dz for m in moves_by_piece[pid]):
            return 2
        if piece.end_overhang > 0:
            return 1
        return 0

    piece_rank = {pid: _rank(pid) for pid in piece_ids}
    canon_for = {pid: _canonical_traversals(p) for pid, p in piece_obj.items()}
    mirror_for = {pid: _mirror_traversals(p) for pid, p in piece_obj.items()}

    # Loop mode explores one handedness only. The mirror image of every loop is
    # another loop with the same canonical signature, so a walk whose first
    # turning move is right-handed can only repeat what its left-handed twin
    # finds. That needs every stock traversal to have a buildable mirror twin; a
    # single-handed piece would leave the twin loop unconstructible and its
    # signature distinct. A base breaks the symmetry, so completion mode never does this.
    def _move_sign(move: Move) -> int:
        turn = move.dheading % HEADING_STEPS
        if turn and turn != HEADING_STEPS // 2:
            return 1 if turn < HEADING_STEPS // 2 else -1
        return move.dy.sign()

    chirality = {
        (move.piece_id, move.entry, move.exit): _move_sign(move)
        for pid in piece_ids for move in moves_by_piece[pid]
    }
    one_handed = base is None and all(
        twin is not None for pid in piece_ids for twin in mirror_for[pid].values()
    )
    landings_for = {pid: _port_landings(p) for pid, p in piece_obj.items()}
    span_of = {pid: _max_span(p) for pid, p in piece_obj.items()}
    turn_of = {pid: _turn_capacity(p) for pid, p in piece_obj.items()}
    overhang_of = {pid: p.end_overhang for pid, p in piece_obj.items()}
    # Connector kinds (pieces.PORT_KINDS): a ramp's top joins only an arch's foot.
    # With no such connector anywhere, every walk carries None and checks nothing.
    kinds_of = {pid: tuple(port.kind for port in p.ports) for pid, p in piece_obj.items()}
    kinds_matter = any(kind != "track" for kinds in kinds_of.values() for kind in kinds)
    total_pieces = sum(counts.values()) - max(0, len(tips) - 1)

    stats = SolveStats()
    field = CollisionField()
    solutions: dict[tuple, Solution] = {}
    started = time.perf_counter()

    # The anchor is the pose the walk must reach to close.  Loop mode: the first
    # connector face sits at the origin facing +x and the walk returns to it.
    # Completion mode: the walk starts at the grow end's outward pose and closes when
    # it faces the target end -- i.e. reaches that end's pose reversed.
    if base is None:
        anchor = ORIGIN
        start_cursor = anchor
        start_prev: int | None = None
        anchor_index = 0  # the first placed piece
    else:
        anchor = base.pose_of(close_onto).reversed()
        start_cursor = base.pose_of(grow_from)
        start_prev = grow_from[0]
        anchor_index = close_onto[0]
    # The kinds of the walk's first connector and of the anchor it closes onto; a
    # fresh loop's anchor is its first piece's entry, which the steps name.
    start_kind = target_kind = None
    if kinds_matter and base is not None:
        start_kind = kinds_of[base.placements[grow_from[0]].piece.id][grow_from[1]]
        target_kind = kinds_of[base.placements[close_onto[0]].piece.id][close_onto[1]]

    # Pick the arithmetic backend: integer lattice when everything fits, else field.
    if cfg.engine not in ("auto", "lattice", "field"):
        raise ValueError(f"unknown engine {cfg.engine!r}")
    base_stub_poses: dict[tuple[int, int], object] = {}
    eng = None
    if cfg.engine in ("auto", "lattice"):
        eng = _compile_lattice(anchor, start_cursor, piece_obj, moves_by_piece)
        if eng is not None and base is not None:
            # Base stub poses and nothing else still need converting; do it eagerly
            # so a single off-lattice base placement demotes cleanly to the field.
            for index, placement in enumerate(base.placements):
                if not placement.piece.is_junction:
                    continue
                for port in range(len(placement.piece.ports)):
                    converted = _pose_to_lattice(placement.port_pose(port))
                    if converted is None or not _packable(_flat(converted)):
                        eng = None
                        break
                    base_stub_poses[(index, port)] = _flat(converted)
                if eng is None:
                    break
    if eng is None:
        if cfg.engine == "lattice":
            raise ValueError("problem does not fit the integer lattice engine")
        eng = _FieldEngine(anchor, start_cursor, piece_obj, moves_by_piece)
        if base is not None:
            base_stub_poses = {
                (index, port): placement.port_pose(port)
                for index, placement in enumerate(base.placements)
                if placement.piece.is_junction
                for port in range(len(placement.piece.ports))
            }
    stats.engine = eng.name
    # Completion mode: the base stands on the floor (Layout.floor), and added
    # track may not go under it. A fresh loop has no floor: only the heights of
    # its pieces relative to one another are fixed.
    entry_floors = {}
    if base is not None:
        # A net-level move may still dip, or carry a lower, unused path. Compare
        # the cursor with floor + entry height - the whole piece's minimum.
        # Convert the complete threshold at once: rounding the two heights
        # separately would be unsound for off-lattice interior ramp vertices.
        offsets = {pid: tuple(port.pose.z - pieces[pid].minimum_z
                              for port in pieces[pid].ports) for pid in piece_ids}
        offsets = {pid: values for pid, values in offsets.items() if any(values)}
        if offsets:
            floor = base.floor(pieces.values())
            entry_floors = {pid: tuple(eng.height_of(floor + z) for z in values)
                            for pid, values in offsets.items()}
    placement_samples = _placement_samples(eng, pieces, 8.0)
    # The connectors a walk leaves joined to nothing when it places a piece: a
    # junction's ports besides the two it passes through. Whether such a stub is
    # joined later or stays open, the piece prunes with the first cloud of the body
    # it has with the stub open, the smaller of the two: the final audit knows
    # which it is, and checks the discs at an end that stayed open.
    left_open = {(pid, entry, exit_port): frozenset(
                     port for port in range(len(pieces[pid].ports))
                     if port not in (entry, exit_port) and port not in pieces[pid].sealed)
                 for pid in piece_ids for entry, exit_port, _apply in eng.moves[pid]}
    # A fresh loop closes onto the origin face exactly as a completion closes onto
    # its target, so the same reverse tables prune walks that cannot return with
    # the traversals left in either mode.
    completion = None
    if cfg.completion_lookahead:
        completion = _CompletionReachability(
            eng, cfg.completion_lookahead, _TABLE_WORK_CAP, slippage=cfg.slop > 0,
            slop=cfg.slop, budget=lambda: _completion_budget(stats.nodes, cfg.max_nodes))
    stub_capacity = {
        pid: max(0, len(pieces[pid].ports) - len(pieces[pid].sealed) - 2)
        if pieces[pid].is_junction else 0
        for pid in piece_ids
    }
    # A walk that closes into a stub leaves open the end it would otherwise close
    # onto: a fresh walk's first entry, a teardrop's tip then, or a completion's
    # target. With a junction to bring a stub, the piece at that end prunes with
    # the body it has with the end open, as a stub's does; with none, every
    # result joins the end.
    tip_open = base is None and cfg.reversing_loops and any(stub_capacity.values())

    eligible_cache: dict[tuple[str, frozenset[int]], frozenset[int]] = {}

    def eligible_ports(piece: PieceType, ports) -> frozenset[int]:
        # Only ports with an available route partner can participate in a transit.
        key = (piece.id, frozenset(ports))
        eligible = eligible_cache.get(key)
        if eligible is None:
            eligible = eligible_cache[key] = frozenset(
                port for route in piece.routes
                if route.port_a in ports and route.port_b in ports
                for port in (route.port_a, route.port_b)
            )
        return eligible

    future_transits: dict[str, int] = {}
    reversing_queries: dict[str, tuple] = {}
    if completion is not None:
        for pid in piece_ids:
            piece = pieces[pid]
            capacity = 0
            queries = set()
            returns = set()
            if piece.is_junction:
                for entry, exit_port, apply_move in eng.moves[pid]:
                    free = set(range(len(piece.ports))) - piece.sealed - {entry, exit_port}
                    # Each transit consumes two ports: an upper bound even when routes
                    # share a stem. Separate switches' lone stubs cannot pair.
                    capacity = max(capacity, len(eligible_ports(piece, free)) // 2)
                    frame = eng.frame(pid, entry, eng.anchor)
                    out = apply_move(eng.anchor)
                    if cfg.reversing_loops:
                        queries.update(
                            eng.retarget(out, eng.reverse(eng.port_world(pid, port, frame)))
                            for port in free
                        )
                    # A later free transit enters a spare port that still has a
                    # route partner; the walk must first loop back to it.
                    returns.update(
                        eng.retarget(out, eng.reverse(eng.port_world(pid, port, frame)))
                        for port in eligible_ports(piece, free)
                    )
            future_transits[pid] = capacity
            reversing_queries[pid] = tuple(queries)
            if capacity:
                completion.return_queries[pid] = tuple(returns)

    steps: list[object] = []
    stubs: list[tuple[int, int, object]] = []  # (placement index, port, engine pose)
    placements: list[tuple[str, object]] = []  # (piece id, engine frame), in order

    if base is not None:
        for index, placement in enumerate(base.placements):
            placements.append((placement.piece.id, None))  # base frames never re-used
            if placement.piece.is_junction:
                for port in range(len(placement.piece.ports)):
                    end = (index, port)
                    if end in base.links or end in (grow_from, close_onto):
                        continue
                    if port in placement.piece.sealed:
                        continue
                    stubs.append((index, port, base_stub_poses[(index, port)]))
        # Past its open ends the base's track reaches as far as a tab, but for those
        # that every result joins: the end the walk grows from, and its target unless
        # the walk may close into a stub. The discs at those ends go into the field
        # with the first cloud; the fill of a road plate's corners is left to the
        # final audit.
        joined = {grow_from, close_onto}
        if cfg.reversing_loops and (stubs or any(stub_capacity.values())):
            joined = {grow_from}
        for index, (placement, open_ports) in enumerate(
                zip(base.placements, base.open_ports(), strict=True)):
            if open_ports:
                open_ports = frozenset(port for port in open_ports
                                       if (index, port) not in joined)
            clouds = placement.body_clouds(8.0, open_ports)
            if placement.piece.body_radius < placement.piece.width / 2:
                clouds = clouds[:1]
            for pts, half in clouds:
                field.add(index, pts, half, underpass=placement.piece.underpass)

    remaining_span = sum(span_of[pid] * n for pid, n in counts.items())
    remaining_turn = sum(turn_of[pid] * n for pid, n in counts.items())
    # A junction from stock may be re-entered once placed and turn the walk again
    # without spending a piece. The quick turn prunes below add that whole
    # potential up front; the tail tables budget these passes exactly.
    pass_turns = sum(turn_of[pid] * n * _spare_passes(piece_obj[pid])
                     for pid, n in counts.items())

    # Admissible per-piece bounds for the IDA* contour (a loop pass's length): one piece
    # advances at most max_span_any millimetres and swings at most max_turn_any
    # heading steps, so pieces-needed >= max(dist/span, need/turn).
    max_span_any = max(span_of.values(), default=1.0) or 1.0
    max_turn_any = max(turn_of.values(), default=0)
    # Without new junctions, each remaining placement contributes at most one
    # stock span. The global longest piece is too optimistic once a scarce bridge
    # has been spent. Take the longest ACTUALLY remaining pieces that fit this
    # contour; existing free transits are discounted separately with stub_reach.
    stock_spans = sorted(((span_of[pid], pid) for pid in piece_ids), reverse=True)
    simple_stock = base is not None and all(
        not piece_obj[pid].is_junction for pid in piece_ids
    )

    def eligible(used: int) -> bool:
        return used >= cfg.min_pieces and (not cfg.use_all_pieces or used == total_pieces)

    # These queries describe a future junction's own geometry, independent of the
    # growing path: one search shares their answers, at most 4,096 (see tail_possible).
    future_closure: dict[tuple, bool] = {}

    def tail_context(cursor, used: int, slack: float | None):
        # All candidate moves at this DFS node share these allowances and targets.
        # Recursive visits build their own context after consuming stock/stubs;
        # backtracking restores this node's state before the next candidate.
        stubs_of: dict[int, list] = {}  # placement -> its open (port, pose)s
        for index, port, pose in stubs:
            stubs_of.setdefault(index, []).append((port, pose))
        slots = f_limit - used
        owned = []  # (placement, piece id, transit count, ports with a partner)
        loose = slots
        for index, open_ports in stubs_of.items():
            if len(open_ports) < 2:
                continue
            pid = placements[index][0]
            eligible = eligible_ports(piece_obj[pid], {port for port, _pose in open_ports})
            count = len(eligible) // 2
            if count:
                owned.append((index, pid, count, eligible))
                loose += count
        max_turn = 0
        future_items = []
        future_targets = []
        for pid in piece_ids:
            count = counts[pid]
            if not count:
                continue
            max_turn = max(max_turn, turn_of[pid])
            free = future_transits[pid]
            if free:
                future_items.append((pid, free, count))
                loose += count * free
            if reversing_queries[pid]:
                future_targets.append(pid)
        # A transit through a junction the walk already owns needs the walk to
        # reach one of that junction's spare entries first. Ask with the loosest
        # traversal count; a candidate one move on can reach no more than this.
        reverse, retarget, allows = eng.reverse, eng.retarget, completion.allows
        transits = transit_turns = 0
        for index, pid, count, eligible in owned:
            if any(allows(retarget(cursor, reverse(pose)), loose, slack)
                   for port, pose in stubs_of[index] if port in eligible):
                transits += count
                transit_turns += count * turn_of[pid]
        targets = (tuple(reverse(pose) for _index, _port, pose in stubs)
                   if cfg.reversing_loops else ())
        return (transits, transit_turns, targets, future_targets, max_turn, future_items)

    def tail_budget(context, used: int) -> tuple:
        """The allowances every query with this many pieces used shares."""
        transits, transit_turns, _targets, _future_targets, max_turn, future_items = context
        slots = f_limit - used
        capacity = future = max_free_turn = future_turns = 0
        for pid, free, count in future_items:
            # Placing this junction and looping back to it must fit the remaining
            # placements (existing free transits may shorten the loop); otherwise
            # the tail cannot pass through it and it lends no traversal.
            if slots - 1 + transits <= completion.transit_floor(pid):
                continue
            turn = turn_of[pid]
            capacity = max(capacity, free)
            future += count * free
            max_free_turn = max(max_free_turn, free * turn)
            future_turns += count * free * turn
        transits += min(slots * capacity, future)
        transit_turns += min(slots * max_free_turn, future_turns)
        # A free crossing traversal advances the path but cannot turn it. Keep
        # its actual turning capacity separate from the relaxed traversal count.
        return (slots, slots + transits, transit_turns, min(slots * max_turn, remaining_turn))

    def tail_possible(cursor, budget, context, slack: float | None,
                      extra_pid: str | None = None) -> bool:
        # Callers only ask with reverse tables built (completion is not None).
        if extra_pid and cfg.reversing_loops and stub_capacity[extra_pid]:
            # Its new targets need the placement frame. The recursive visit checks
            # them after placement, with its own updated context.
            return True
        slots, traversals, transit_turns, base_turns = budget
        if extra_pid:
            free = future_transits[extra_pid]
            # This move places the junction; the loop back to it must still fit
            # the placements left after it.
            if free and slots + context[0] > completion.transit_floor(extra_pid):
                traversals += free
                transit_turns += free * turn_of[extra_pid]
        turns = base_turns + transit_turns
        allows = completion.allows
        need_turn24 = eng.need_turn24
        if cfg.plain_loops and need_turn24(cursor) <= turns and allows(
                cursor, traversals, slack):
            return True
        if cfg.reversing_loops:
            targets, future_targets, max_turn = context[2], context[3], context[4]
            retarget = eng.retarget
            for target in targets:
                query = retarget(cursor, target)
                if need_turn24(query) <= turns and allows(query, traversals, slack):
                    return True
            if slots:
                # A future reversing target is created by one placement. Whatever
                # precedes that placement, its exit must reach one of its free ports
                # in at most the remaining traversals. Ignoring the prefix's stock
                # consumption and geometry keeps an overapproximation of every tail.
                for pid in future_targets:
                    # The junction creating this target consumes one placement
                    # and its stock allowance before the tail starts.
                    tail_turns = min((slots - 1) * max_turn,
                                     remaining_turn - turn_of[pid]) + transit_turns
                    key = (pid, traversals - 1, tail_turns, slack)
                    possible = future_closure.get(key)
                    if possible is None:
                        possible = any(need_turn24(query) <= tail_turns
                                       and allows(query, traversals - 1, slack)
                                       for query in reversing_queries[pid])
                        # Rejections are final; a positive is only worth keeping
                        # once the table has decided it rather than deferred it.
                        if (not possible or completion.decided) and len(future_closure) < 4096:
                            future_closure[key] = possible
                    if possible:
                        return True
        return False

    def assemble(reversing_target: tuple[int, int] | None) -> Layout:
        """The layout of the current step trace, from the engine's exact frames.

        Both engines keep exact frames and the trace records every joint, so this
        is what replaying the trace with ``Layout.attach`` and ``Layout.join``
        builds, without re-deriving frames or re-checking joints the search has
        verified; the tests replay every trace as the reference.
        """
        placed = list(base.placements) if base is not None else []
        links = dict(base.links) if base is not None else {}
        cursor, target = grow_from, close_onto
        index = len(base_pids)
        for step in steps:
            if isinstance(step, _Place):
                pid, frame = placements[index]
                placed.append(Placement(pieces[pid], eng.to_pose(frame)))
                if cursor is None:
                    target = (index, step.entry)
                else:
                    links[cursor] = (index, step.entry)
                    links[(index, step.entry)] = cursor
                cursor = (index, step.exit)
                index += 1
            else:
                joint = (step.placement, step.entry)
                links[cursor] = joint
                links[joint] = cursor
                cursor = (step.placement, step.exit)
        if reversing_target is not None:
            target = reversing_target
        links[cursor] = target
        links[target] = cursor
        return Layout(placed, links, base.accessories if base is not None else ())

    ready: list[Solution] = []
    audit: list = []  # one _OverlapAudit over the base, built on the first closure

    def emit(gap: float, reversing_target: tuple[int, int] | None = None) -> None:
        signature = _canonical_signature(
            steps,
            canon_for,
            base_pids,
            cyclic=base is None,
            mirror_for=mirror_for,
            closing_stub=reversing_target,
            landings_for=landings_for,
            exact=gap == 0.0,
        )
        if signature in solutions and solutions[signature].gap <= gap:
            return
        layout = assemble(reversing_target)
        if not audit:
            audit.append(_OverlapAudit(base, DEFAULT_CLEARANCE, 8.0))
        if audit[0].overlaps(layout):
            stats.dropped_overlap += 1
            return
        candidate = Solution(
            layout=layout,
            steps=tuple(steps),
            gap=gap,
            exact=gap == 0.0,
            open_stubs=len(layout.connectable_ends()),
            signature=signature,
            kind="loop" if reversing_target is None else "reversing",
        )
        if cfg.solution_filter is not None and not cfg.solution_filter(candidate):
            return
        solutions[signature] = candidate
        if limits is not None:
            ready.append(candidate)

    def dfs(cursor, used: int, slack_used: float, prev_index: int | None,
            handed: bool, kind: str | None) -> Generator[dict, None, bool]:
        """Depth-first over moves; returns False when global limits say stop.

        *prev_index* is the placement owning the connector the walk currently stands
        on -- the last piece placed, or the junction just transited -- which the next
        placement legitimately butts against. *handed* is False only while a
        one-handed loop search has not yet placed a turning move. *kind* is that
        connector's kind, None where no kind needs checking.
        """
        nonlocal remaining_span, remaining_turn, walk_cut
        if limits is not None:
            # Suspended generator frames own the exact DFS/backtracking state.
            # A caller may raise a limit and resume without revisiting any node.
            while len(solutions) >= limits.max_results or stats.nodes >= limits.max_nodes:
                reason = ("result_limit" if len(solutions) >= limits.max_results
                          else "node_limit")
                yield {"kind": reason, "nodes": stats.nodes}
            if stats.nodes % limits.quantum == 0:
                yield {"kind": "progress", "nodes": stats.nodes}
        elif len(solutions) >= cfg.max_results:
            return False
        elif stats.nodes >= cfg.max_nodes:
            stats.aborted = True
            return False
        stats.nodes += 1

        # -- closure ------------------------------------------------------------
        def closing_link_legal() -> bool:
            # The final join links the piece the cursor stands on to the anchor piece;
            # two overhanging plates cannot share that joint, nor two connectors
            # whose kinds do not mate.
            if prev_index is None or not placements:
                return True
            if kind is not None and not kinds_mate(
                    kind, target_kind if base is not None
                    else kinds_of[placements[0][0]][steps[0].entry]):
                return False
            return not (
                overhang_of[placements[prev_index][0]] > 0
                and overhang_of[placements[anchor_index][0]] > 0
            )

        if steps and eng.closes(cursor):
            # The anchor face is occupied; whether or not this counts as a result,
            # nothing can continue through it.
            if cfg.plain_loops and eligible(used) and closing_link_legal():
                emit(slack_used)
                while ready:
                    yield {"kind": "solution", "solution": ready.pop(), "nodes": stats.nodes}
            return True
        if cfg.plain_loops and cfg.slop > 0.0 and eligible(used) and closing_link_legal():
            gap = eng.near_anchor(cursor, cfg.slop - slack_used)
            if gap is not None and gap > 0.0:
                emit(slack_used + gap)
                while ready:
                    yield {"kind": "solution", "solution": ready.pop(), "nodes": stats.nodes}
                # A forced fit does not occupy the anchor; deeper search may still
                # find an exact closure, so carry on.

        if used == total_pieces and not stubs:
            return True

        # -- pruning ------------------------------------------------------------
        # The walk must eventually reach a closing target: the anchor, or -- in
        # reversing mode -- any open junction stub.  Prune only when no target's
        # position or heading is attainable with what remains.
        if cfg.plain_loops:
            home = eng.dist_home(cursor)
            need = eng.need_turn24(cursor)
        else:
            home, need = _NO_TARGET  # the anchor closes no teardrop: stubs alone do
        if cfg.reversing_loops:
            for _pidx, _port, stub_pose in stubs:
                home = min(home, eng.dist(cursor, stub_pose))
                need = min(need, eng.stub_need24(cursor, stub_pose))
            if any(counts[pid] and stub_capacity[pid] for pid in piece_ids):
                # A junction not placed yet can create a closing target anywhere
                # along the walk. Distance/heading to only today's targets cannot
                # rule that out. The exact tail check includes these future targets.
                home = need = 0
        stub_reach = sum(span_of[placements[s[0]][0]] for s in stubs)
        if home > remaining_span + stub_reach + (cfg.slop - slack_used) + 1e-6:
            return True
        stub_turns = sum(turn_of[placements[s[0]][0]] for s in stubs) + pass_turns
        if need > remaining_turn + stub_turns:
            return True
        if simple_stock:
            slots = f_limit - used
            reach = _stock_span_budget(counts, stock_spans, slots)
            if home > reach + stub_reach + (cfg.slop - slack_used) + 1e-6:
                return True
        # IDA* contour (a loop pass's length): at least this many more pieces are needed.
        # Transits through open stubs advance the walk without costing a piece, so
        # the admissible estimate must discount what the stubs could contribute
        # (mirroring the plain reach/turn prunes above).
        slack_left = max(0.0, cfg.slop - slack_used)
        h_dist = int(
            (max(0.0, home - slack_left - stub_reach) + max_span_any - 1e-6)
            // max_span_any
        )
        need_beyond_stubs = max(0, need - stub_turns)
        if need_beyond_stubs > 0:
            if max_turn_any == 0:
                return True
            h_turn = -(-need_beyond_stubs // max_turn_any)
        else:
            h_turn = 0
        if used + max(h_dist, h_turn) > f_limit:
            return True

        query_slack = slack_left if cfg.slop > 0 else None
        context = tail_context(cursor, used, query_slack) if completion is not None else None
        if completion is not None and not tail_possible(
            cursor, tail_budget(context, used), context, query_slack
        ):
            stats.pruned_completion += 1
            return True

        # -- transit an open stub the walk meets (exactly, or within the slop) ----
        if stubs:
            snapshot = list(stubs)
            for i, (pidx, port, pose) in enumerate(snapshot):
                if (
                    prev_index is not None
                    and overhang_of[placements[prev_index][0]] > 0
                    and overhang_of[placements[pidx][0]] > 0
                ):
                    continue  # two overhanging plates cannot share the joint
                if kind is not None and not kinds_mate(kind, kinds_of[placements[pidx][0]][port]):
                    continue
                if eng.connects(cursor, pose):
                    joint_gap = 0.0
                else:
                    gap = (
                        eng.near_pose(cursor, pose, cfg.slop - slack_used)
                        if cfg.slop > 0.0
                        else None
                    )
                    if gap is None:
                        continue
                    joint_gap = gap
                # Closing into the first piece by a port routed to the one the walk
                # left it by builds a plain loop, with a stub where it started: loop
                # mode finds that loop anyway. A fresh teardrop's tail ends where its
                # first piece was entered, and an arch's foot cannot end a tail: it
                # rests only on a ramp's top.
                if cfg.reversing_loops and steps and eligible(used) and not (
                        base is None and (pidx == 0 and any(
                            exit_port == port for exit_port, _route
                            in piece_obj[placements[0][0]].transit(steps[0].exit))
                            or kinds_of[placements[0][0]][steps[0].entry] == "arch_foot")):
                    # Closing INTO the stub (rather than driving through) makes a
                    # reversing loop: the walk's end mates this branch, and the train
                    # thereafter shuttles out through the junction's other route.
                    emit(slack_used + joint_gap, reversing_target=(pidx, port))
                    while ready:
                        yield {"kind": "solution", "solution": ready.pop(), "nodes": stats.nodes}
                stub_pid = placements[pidx][0]
                piece = piece_obj[stub_pid]  # base-only types are absent from *pieces*
                frame = placements[pidx][1]
                for exit_port, _route in piece.transit(port):
                    j = next(
                        (
                            k
                            for k, s in enumerate(snapshot)
                            if s[0] == pidx and s[1] == exit_port
                        ),
                        None,
                    )
                    if j is None:  # that exit is not open
                        continue
                    if len(steps) >= _MAX_WALK_STEPS:
                        walk_cut = True
                        continue
                    if frame is None:  # a base placement: its poses were precomputed
                        out_pose = base_stub_poses[(pidx, exit_port)]
                    else:
                        out_pose = eng.port_world(stub_pid, exit_port, frame)
                    stubs[:] = [s for k, s in enumerate(snapshot) if k not in (i, j)]
                    steps.append(_Transit(pidx, port, exit_port))
                    keep_going = yield from dfs(
                        out_pose, used, slack_used + joint_gap, pidx, handed,
                        kinds_of[stub_pid][exit_port] if kinds_matter else None)
                    steps.pop()
                    stubs[:] = snapshot
                    if not keep_going:
                        return False

        # -- place a new piece -----------------------------------------------------
        if used >= f_limit:
            return True
        if len(steps) >= _MAX_WALK_STEPS:
            walk_cut = True
            return True
        candidates: list[tuple[float, int, str, int, int, object]] = []
        cursor_overhangs = (
            prev_index is not None and overhang_of[placements[prev_index][0]] > 0
        )
        stub_refs = eng.stub_refs(stubs) if cfg.reversing_loops and stubs else ()
        candidate_score = eng.candidate_score
        for pid in piece_ids:
            if counts[pid] == 0:
                continue
            if cursor_overhangs and overhang_of[pid] > 0:
                continue  # the joint would stack two overhanging plates
            rank = piece_rank[pid]
            floors = entry_floors.get(pid)
            for entry, exit_port, apply_move in eng.moves[pid]:
                if not handed and chirality[(pid, entry, exit_port)] < 0:
                    continue
                if kind is not None and not kinds_mate(kind, kinds_of[pid][entry]):
                    continue  # say, an arch's foot on anything but a ramp's top
                if floors is not None and eng.below(cursor, floors[entry]):
                    continue  # no path of the placed piece may go under the floor
                child = apply_move(cursor)
                candidates.append(
                    (candidate_score(child, stub_refs), rank, pid, entry, exit_port, child)
                )
        # Try homeward moves first: irrelevant to completeness, decisive for how fast
        # the obvious completion of a small gap is found. (pid, entry, exit) is
        # unique per candidate, so the sort never has to compare the poses.
        candidates.sort()
        child_budget = tail_budget(context, used + 1) if completion is not None else None
        # With no free junctions or reversing targets, reject an out-of-reach
        # child before exact tail queries, collision work, or another DFS node.
        child_reach = None
        if simple_stock and not stubs and not cfg.reversing_loops:
            slots = f_limit - used - 1
            child_reach = {
                pid: _stock_span_budget(counts, stock_spans, slots, consumed=pid)
                for pid in piece_ids if counts[pid]
            }
        for _heuristic, _prio, pid, entry, exit_port, next_cursor in candidates:
            if (child_reach is not None
                    and eng.dist_home(next_cursor) > child_reach[pid] + slack_left + 1e-6):
                continue
            # Reject an impossible endpoint before sampling collision geometry or
            # spending a DFS node. Leaving this piece in counts only enlarges the
            # reachability bound, so this early check remains conservative.
            if completion is not None and not tail_possible(
                next_cursor, child_budget, context, query_slack, pid
            ):
                stats.pruned_completion += 1
                continue
            piece = pieces[pid]
            frame = eng.frame(pid, entry, cursor)
            open_ports = left_open[(pid, entry, exit_port)]
            if tip_open and not placements:
                open_ports = open_ports | {entry}
            base_pts, offset, bounds = placement_samples(pid, frame, open_ports)
            index = len(placements)
            ignore = {prev_index} if prev_index is not None else set()
            # Every free connector can become a later joint, not just the exit
            # used by this traversal. A crossing's other route may already mate
            # the target and only be linked after re-entry. Exempt these possible
            # neighbours now; the final audit still requires actual links.
            free_poses = [next_cursor]
            free_poses.extend(
                eng.port_world(pid, port, frame)
                for port in range(len(piece.ports))
                if port not in (entry, exit_port) and port not in piece.sealed
            )
            if placements and not (
                overhang_of[pid] > 0 and overhang_of[placements[anchor_index][0]] > 0
            ):
                if any(eng.closes(pose) or (
                    cfg.slop > 0.0 and eng.near_anchor(pose, slack_left) is not None
                ) for pose in free_poses):
                    ignore.add(anchor_index)
            for stub_index, _stub_port, stub_pose in stubs:
                if overhang_of[pid] > 0 and overhang_of[placements[stub_index][0]] > 0:
                    continue
                if any(eng.connects(pose, stub_pose) or (
                    cfg.slop > 0.0 and eng.near_pose(pose, stub_pose, slack_left) is not None
                ) for pose in free_poses):
                    ignore.add(stub_index)
            if not field.place(index, base_pts, offset, piece.body_radius, bounds, ignore,
                               underpass=piece.underpass):
                stats.pruned_collision += 1
                continue

            counts[pid] -= 1
            remaining_span -= span_of[pid]
            remaining_turn -= turn_of[pid]
            placements.append((pid, frame))
            new_stubs = 0
            if piece.is_junction:
                for port_index in range(len(piece.ports)):
                    if port_index in (entry, exit_port) or port_index in piece.sealed:
                        continue
                    stubs.append((index, port_index, eng.port_world(pid, port_index, frame)))
                    new_stubs += 1
            steps.append(_Place(pid, entry, exit_port))

            keep_going = yield from dfs(next_cursor, used + 1, slack_used, index,
                             handed or chirality[(pid, entry, exit_port)] != 0,
                             kinds_of[pid][exit_port] if kinds_matter else None)

            steps.pop()
            for _ in range(new_stubs):
                stubs.pop()
            field.pop()
            placements.pop()
            counts[pid] += 1
            remaining_span += span_of[pid]
            remaining_turn += turn_of[pid]
            if not keep_going:
                return False
        return True

    # Placements stop at _MAX_SEARCH_DEPTH and a walk's frames at _MAX_WALK_STEPS
    # (see dfs), inside the default recursion limit; either cut is a piece limit,
    # though a stepwise completion search reports a walk cut as walk_limit.
    depth_limit = min(total_pieces, _MAX_SEARCH_DEPTH)
    walk_cut = False
    if cfg.max_pieces is not None:
        depth_limit = min(depth_limit, cfg.max_pieces)
    # An exact closed track turns a full circle at least in all (Fenchel's theorem):
    # a fresh plain loop needs curves that can.
    turns = {pid: _circle_turn(piece_obj[pid]) for pid in piece_ids}
    no_circle = (base is None and not cfg.reversing_loops and not cfg.slop
                 and None not in turns.values()
                 and sum(turn * counts[pid] for pid, turn in turns.items()) < 360)
    try:
        # Both modes run IDA*: grow the pieces-needed contour, shortest closures
        # first; each pass finds every closure of up to f_limit pieces. Uninformed
        # depth-first dies whenever the inventory is broad (it exhausts gigantic
        # fruitless subtrees before ever backtracking), while each admissible
        # contour stays small; plain iterative deepening without the heuristic is
        # equally hopeless. A loop that must use every piece has one pass, and no
        # pass runs where the limits or the turning admit no loop. A completion
        # may only join/transit preplaced junctions: it still has a nonempty step
        # trace, but uses no inventory and needs contour zero.
        if base is None:
            f_limit = total_pieces if cfg.use_all_pieces else max(1, cfg.min_pieces)
        else:
            f_limit = 0 if cfg.min_pieces == 0 else 1
        while not no_circle:
            if limits is not None and base is not None:
                # A raised piece bound still stays within the recursion cap.
                depth_limit = min(total_pieces, _MAX_SEARCH_DEPTH, limits.max_pieces)
                while f_limit > depth_limit and depth_limit < total_pieces:
                    yield {"kind": "piece_limit", "nodes": stats.nodes}
                    depth_limit = min(total_pieces, _MAX_SEARCH_DEPTH, limits.max_pieces)
            if f_limit > depth_limit:
                break
            stats.max_pieces_searched = f_limit
            if not (yield from dfs(eng.start_cursor, 0, 0.0, start_prev, not one_handed,
                                   start_kind)):
                break
            if limits is None and len(solutions) >= cfg.max_results:
                break
            f_limit += 1
        while walk_cut and limits is not None and base is not None:
            # No bound a caller can raise lifts the walk's cap: report it on every
            # resume, never finishing as if the search had been exhausted.
            yield {"kind": "walk_limit", "nodes": stats.nodes}
    finally:
        # The recursive function owns a cell pointing to itself. Break that
        # cycle once the stack has unwound, so collision fields, geometry and
        # callbacks do not linger until cyclic GC between editor search stages.
        dfs = None
        ready.clear()
        audit.clear()
        if completion is not None:
            # Per-search answers are disposable, including on callback errors.
            completion.cache.clear()
            completion.near_indices.clear()
    if stats.aborted:
        stats.stop_reason = "node_limit"
    elif limits is None and len(solutions) >= cfg.max_results:
        stats.stop_reason = "result_limit"
    elif (depth_limit < total_pieces or walk_cut) and not no_circle:
        stats.stop_reason = "piece_limit"
    else:
        stats.complete = True
        stats.stop_reason = "exhausted"
    stats.duration_s = time.perf_counter() - started
    if completion is not None:
        stats.completion_states = len(completion.layers[-1])
        stats.completion_height_states = len(completion.height_layers[-1])
        stats.completion_work = completion.work_used
        stats.completion_checks = completion.checks
        stats.completion_cache_hits = completion.cache_hits
        stats.completion_bound_depth = len(completion.bounds.layers) - 1
        stats.completion_bound_states = sum(map(len, completion.bounds.layers))

    ordered = sorted(
        solutions.values(),
        key=lambda s: (
            not s.exact,
            s.kind != "loop",
            s.gap,
            s.open_stubs,
            s.piece_count if base is not None else -s.piece_count,
        ),
    )
    return SolveResult(solutions=ordered, stats=stats)
