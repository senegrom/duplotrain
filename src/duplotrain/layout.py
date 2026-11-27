"""Placed pieces, and the layouts they form.

A :class:`Placement` is one piece pinned down in world space.  A :class:`Layout` is a
set of placements plus the record of which port is plugged into which -- a graph, not
just a list, so that switches and crossings work as naturally as a plain oval.

Layouts are immutable: :meth:`Layout.attach` returns a new layout, so an edit
history or a candidate can keep the layouts it holds. The solver does not use
this class in its inner loop -- it runs on flat tuples for speed and only builds
a ``Layout`` once a candidate is worth keeping.
"""

from __future__ import annotations

import heapq
import math
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass
from functools import lru_cache
from types import MappingProxyType
from typing import Any

from .catalog import ACCESSORIES, STONE_MOUNTS
from .exact import ZERO, Alg
from .geometry import DEGREES_PER_STEP, HEADING_STEPS, ORIGIN, Pose, cos_sin
from .pieces import Path as TrackPath
from .pieces import PieceType, _lowest, _sample_paths, kinds_mate
from .validation import check_layout_json, rational_coefficient

#: A specific connector on a specific placed piece.
End = tuple[int, int]

#: Why two connectors whose kinds do not mate cannot join (see pieces.PORT_KINDS).
_BRIDGE_JOINT = "a ramp's top takes only an arch's foot, and an arch's foot only a ramp's top"


def _alg_to_json(value: Alg) -> list[str]:
    return [str(c) for c in value.coeffs()]


def _alg_from_json(data: list[str]) -> Alg:
    a, b, c, d = (rational_coefficient(s) for s in data)
    return Alg(a, b, c, d)


@lru_cache(maxsize=4096)
def _port_pose(frame: Pose, local: Pose) -> Pose:
    """Bounded exact transform cache; retains no Layout, Session or PieceType."""
    dx, dy, dz, dheading = _rotated_local_pose(local, frame.heading)
    return Pose(
        frame.x + dx,
        frame.y + dy,
        frame.z + dz,
        frame.heading + dheading,
    )


@lru_cache(maxsize=2048)
def _rotated_local_pose(local: Pose, heading: int) -> tuple[Alg, Alg, Alg, int]:
    """Rotate a repeated piece-local pose once for each lattice heading.

    Frames vary for every placement, but piece-local connector poses and the 24
    possible headings repeat constantly.  Splitting rotation from translation
    removes most exact field multiplication from cold port transforms.
    """
    c, s = cos_sin(heading)
    return (
        c * local.x - s * local.y,
        s * local.x + c * local.y,
        local.z,
        local.heading,
    )


@lru_cache(maxsize=HEADING_STEPS)
def _heading_trig(heading: int) -> tuple[float, float]:
    """Floating render/collision rotation for one lattice heading.

    Cache only the trig, not the transformed points: every sample keeps its
    multiply/add evaluation order, so the floats are bit-for-bit those of computing
    each point directly, including borderline collision comparisons.
    """
    theta = math.radians((heading % HEADING_STEPS) * DEGREES_PER_STEP)
    return math.cos(theta), math.sin(theta)


@lru_cache(maxsize=2048)
def _body_points(
    piece: PieceType, frame: Pose, spacing: float, open_ports: frozenset[int] = frozenset()
) -> tuple[tuple[float, float, float], ...]:
    """The body samples of one placement (:meth:`PieceType.body_points`), as an
    immutable cloud.

    The same multiply/add order as :meth:`Placement.centrelines`, so every float
    is bit-identical; only the result is kept. An editor closing audits dozens of
    candidates over the same base and starts several searches over it, so the base
    is sampled once.
    """
    cos_t, sin_t = _heading_trig(frame.heading)
    ox, oy, oz = frame.xyz()
    return tuple(
        (ox + cos_t * x - sin_t * y, oy + sin_t * x + cos_t * y, oz + z)
        for x, y, z in piece.body_points(spacing, open_ports)
    )


@lru_cache(maxsize=2048)
def _body_clouds(
    piece: PieceType, frame: Pose, spacing: float, open_ports: frozenset[int] = frozenset()
) -> tuple[tuple[tuple[tuple[float, float, float], ...], float], ...]:
    """The discs of one placement's body (:meth:`PieceType.body_clouds`) in world
    space, the first cloud the very samples of :func:`_body_points`."""
    cos_t, sin_t = _heading_trig(frame.heading)
    ox, oy, oz = frame.xyz()
    (_rows, radius), *others = piece.body_clouds(spacing, open_ports)
    return ((_body_points(piece, frame, spacing, open_ports), radius), *(
        (tuple((ox + cos_t * x - sin_t * y, oy + sin_t * x + cos_t * y, oz + z)
               for x, y, z in points), small)
        for points, small in others))


_NO_PORTS: frozenset[int] = frozenset()


def _joined_ports(links: Mapping[End, End], count: int) -> list[int]:
    """Per placement of *count*, a bit for each of its connectors that *links* joins
    (a link that names no placement of theirs joins nothing)."""
    joined = [0] * count
    for index, port in links:
        if 0 <= index < count and port >= 0:
            joined[index] |= 1 << port
    return joined


def _open_ports(piece: PieceType, joined: int) -> frozenset[int]:
    """The connectors of *piece* that nothing is joined to, *joined* holding a bit
    for each one that is: the others, but for its sealed faces."""
    count = len(piece.ports)
    if joined == (1 << count) - 1:
        return _NO_PORTS  # the usual case: one object, hashed once, for every cache key
    return frozenset(port for port in range(count)
                     if not joined >> port & 1 and port not in piece.sealed)


@lru_cache(maxsize=2048)
def _local_footprint_bounds(
    paths: tuple[TrackPath, ...], width: float, end_overhang: float, heading: int
) -> tuple[float, float, float, float]:
    """Sampled piece footprint at one heading, relative to the frame origin.

    Piece geometry and the 24 possible headings repeat across every placement. The
    expensive tangent/normal expansion therefore belongs to the piece+heading, not
    to its translation in a particular Layout.
    """
    min_x = min_y = float("inf")
    max_x = max_y = float("-inf")

    def grow(x: float, y: float) -> None:
        nonlocal min_x, min_y, max_x, max_y
        min_x, max_x = min(min_x, x), max(max_x, x)
        min_y, max_y = min(min_y, y), max(max_y, y)

    hw = width / 2.0
    cos_t, sin_t = _heading_trig(heading)
    for local_line in _sample_paths(paths, 8.0):
        line = [
            (cos_t * x - sin_t * y, sin_t * x + cos_t * y)
            for x, y, _z in local_line
        ]
        if len(line) < 2:
            for x, y in line:
                grow(x - hw, y - hw)
                grow(x + hw, y + hw)
            continue
        n = len(line)
        for i, (x, y) in enumerate(line):
            ax, ay = line[max(0, i - 1)]
            bx, by = line[min(n - 1, i + 1)]
            dx, dy = bx - ax, by - ay
            norm = math.hypot(dx, dy) or 1.0
            nx, ny = -dy / norm, dx / norm
            grow(x + nx * hw, y + ny * hw)
            grow(x - nx * hw, y - ny * hw)
            if end_overhang and i in (0, n - 1):
                direction = -1.0 if i == 0 else 1.0
                ox = x + direction * dx / norm * end_overhang
                oy = y + direction * dy / norm * end_overhang
                grow(ox + nx * hw, oy + ny * hw)
                grow(ox - nx * hw, oy - ny * hw)
    if min_x > max_x:
        return (0.0, 0.0, 0.0, 0.0)
    return (min_x, min_y, max_x, max_y)


@dataclass(frozen=True, slots=True)
class Placement:
    """One piece, positioned in world space.

    ``frame`` is the world pose of the piece's local origin; every port and centreline
    point is derived from it, so a placement is fully determined by the piece and the
    frame.
    """

    piece: PieceType
    frame: Pose

    def port_pose(self, port: int) -> Pose:
        """World pose of one of this piece's connectors (heading points outward)."""
        local = self.piece.ports[port].pose
        return _port_pose(self.frame, local)

    def body_points(
        self, spacing: float = 8.0, open_ports: frozenset[int] = frozenset()
    ) -> tuple[tuple[float, float, float], ...]:
        """The centres of the discs the piece's body is sampled with in overlap checks
        (radius :attr:`PieceType.body_radius`), cached per piece, frame, spacing and
        the *open_ports*, its connectors nothing is joined to (:meth:`Layout.open_ports`)."""
        return _body_points(self.piece, self.frame, spacing, open_ports)

    def body_clouds(
        self, spacing: float = 8.0, open_ports: frozenset[int] = frozenset()
    ) -> tuple[tuple[tuple[tuple[float, float, float], ...], float], ...]:
        """Every disc of the piece's body in world space, for an overlap audit:
        ``(centres, radius)`` for :meth:`body_points`, then for the discs at the ends
        nothing is joined to and for its corners' fill, where the piece has them
        (:meth:`PieceType.body_clouds`)."""
        return _body_clouds(self.piece, self.frame, spacing, open_ports)

    def centrelines(self, spacing: float = 8.0) -> list[list[tuple[float, float, float]]]:
        """Every route through the piece, sampled in world coordinates."""
        cos_t, sin_t = _heading_trig(self.frame.heading)
        ox, oy, oz = self.frame.xyz()
        return [
            [
                (ox + cos_t * x - sin_t * y, oy + sin_t * x + cos_t * y, oz + z)
                for x, y, z in line
            ]
            for line in self.piece.all_centrelines(spacing)
        ]

    def __repr__(self) -> str:
        return f"Placement({self.piece.id}, {self.frame!r})"


@dataclass(frozen=True, slots=True, eq=False)
class Layout:
    """A set of connected placements.

    ``links`` maps each occupied end to the end it is plugged into.  It is symmetric:
    if ``links[a] == b`` then ``links[b] == a``.  ``accessories`` records action
    stones clipped onto placements as ``(placement index, accessory id)`` pairs --
    they carry no geometry, but they are part of the build.
    """

    placements: tuple[Placement, ...] = ()
    links: Mapping[End, End] = None  # type: ignore[assignment]
    #: (placement, stone id) for a mid-piece stone, (placement, stone id, port) for
    #: one positioned at that connector's face.
    accessories: tuple[tuple, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "placements", tuple(self.placements))
        object.__setattr__(self, "links", MappingProxyType(dict(self.links or {})))
        object.__setattr__(self, "accessories", tuple(tuple(a) for a in self.accessories))

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Layout):
            return NotImplemented
        return (
            self.placements == other.placements
            and dict(self.links) == dict(other.links)
            and sorted(self.accessories) == sorted(other.accessories)
        )

    # -- inspection ------------------------------------------------------------

    def __len__(self) -> int:
        return len(self.placements)

    def __iter__(self) -> Iterator[Placement]:
        return iter(self.placements)

    def is_sealed(self, end: End) -> bool:
        """True when *end* is a dead face (a buffer's bumper) that can never mate."""
        return end[1] in self.placements[end[0]].piece.sealed

    def _kinds_mate(self, a: End, b: End) -> bool:
        """Do the connector kinds at *a* and *b* mate (see pieces.PORT_KINDS)?"""
        return kinds_mate(self.placements[a[0]].piece.ports[a[1]].kind,
                          self.placements[b[0]].piece.ports[b[1]].kind)

    def _plates_clash(self, a: End, b: End) -> bool:
        """Do both pieces overhang their connectors, so that their road plates overlap?"""
        return (self.placements[a[0]].piece.end_overhang > 0
                and self.placements[b[0]].piece.end_overhang > 0)

    def _could_join(self, a: End, b: End) -> bool:
        """Could open ends *a* and *b* join, were they to meet?

        Never a piece's own two ends, two overhanging road plates, or bridge
        connectors of kinds that do not mate.
        """
        return a[0] != b[0] and not self._plates_clash(a, b) and self._kinds_mate(a, b)

    def connectable_ends(self) -> list[End]:
        """Open ends something could actually plug into."""
        links = self.links
        return [
            (i, p)
            for i, placement in enumerate(self.placements)
            for p in range(len(placement.piece.ports))
            if (i, p) not in links and p not in placement.piece.sealed
        ]

    def open_ports(self) -> tuple[frozenset[int], ...]:
        """Per placement, its connectors that nothing is joined to: past them its
        body reaches only as far as a tab (:meth:`Placement.body_clouds`)."""
        joined = _joined_ports(self.links, len(self.placements))
        return tuple(_open_ports(placement.piece, mask)
                     for placement, mask in zip(self.placements, joined, strict=True))

    def meeting_pairs(
        self, port_poses: Mapping[End, Pose] | None = None
    ) -> list[tuple[End, End]]:
        """Exactly coincident, oppositely facing open ends, in endpoint order.

        Their pieces touch as a joint's do, whether or not the connectors could
        join -- except two overhanging road plates, which overlap. Index each exact
        pose once instead of reconstructing it for every pair.
        ``port_poses`` lets serializers that already need every connector reuse those
        transforms instead of hashing/rebuilding them a second time.
        """
        ends = self.connectable_ends()
        poses = [
            (end, self.pose_of(end) if port_poses is None else port_poses[end])
            for end in ends
        ]
        by_pose: dict[Pose, list[End]] = {}
        for end, pose in poses:
            by_pose.setdefault(pose, []).append(end)
        return [
            (a, b)
            for a, pose in poses
            for b in by_pose.get(pose.reversed(), ())
            if a < b and not self._plates_clash(a, b)
        ]

    def matable_pairs(
        self, port_poses: Mapping[End, Pose] | None = None
    ) -> list[tuple[End, End]]:
        """The :meth:`meeting_pairs` that could join: their connector kinds mate."""
        return [(a, b) for a, b in self.meeting_pairs(port_poses) if self._kinds_mate(a, b)]

    def pose_of(self, end: End) -> Pose:
        i, p = end
        return self.placements[i].port_pose(p)

    def floor(self, pieces: Iterable[PieceType] = ()) -> Alg:
        """The height the layout stands on: its lowest track, every path of every piece
        (:attr:`PieceType.minimum_z`), not only their connectors.

        An open arch foot is the exception: it rests on a ramp's top, never on the
        floor, so the floor lies as low as the lowest track of whichever of
        *pieces* could carry it. An empty layout stands at 0.
        """
        pieces = tuple(pieces)  # read once per kind of open end
        reach: dict[str, Alg | None] = {}  # per kind, how far below it a mate reaches
        heights = [placement.frame.z + placement.piece.minimum_z for placement in self.placements]
        for index, port in self.connectable_ends():
            placement = self.placements[index]
            spec = placement.piece.ports[port]
            if spec.kind == "track":
                continue
            if spec.kind not in reach:
                reach[spec.kind] = _lowest(
                    piece.minimum_z - mate.pose.z
                    for piece in pieces for mate in piece.ports
                    if kinds_mate(spec.kind, mate.kind)
                )
            if reach[spec.kind] is not None:
                heights.append(placement.frame.z + spec.pose.z + reach[spec.kind])
        low = _lowest(heights)
        return ZERO if low is None else low

    @property
    def is_closed(self) -> bool:
        """True when every real connector is mated -- no loose ends anywhere.

        Sealed faces (buffer bumpers) are not connectors, so a siding properly
        terminated by a buffer stop does not count as loose. This is topological:
        use :meth:`joint_issues` as well before claiming exact geometric closure.
        """
        return bool(self.placements) and not self.connectable_ends()

    def joint_issues(
        self, port_poses: Mapping[End, Pose] | None = None
    ) -> list[dict[str, Any]]:
        """Audit each recorded joint once, independently of topological closure.

        Nonzero planar gaps may be deliberate forced fits; importing them is
        allowed, but they must never be called exact. Elevation/heading mismatches
        and incompatible connector bodies cannot be excused by planar slop.
        This checks joints, not collisions elsewhere along the pieces.
        """
        issues = []
        for a, b in sorted(self.links.items()):
            if a >= b:
                continue
            if port_poses is None:
                pa, pb = self.pose_of(a), self.pose_of(b)
            else:
                pa, pb = port_poses[a], port_poses[b]
            half_turn = HEADING_STEPS // 2
            heading_error = (pa.heading - pb.heading - half_turn) % HEADING_STEPS
            heading_error = min(heading_error, HEADING_STEPS - heading_error)
            problems = []
            if not pa.same_point(pb):
                problems.append("planar gap")
            if pa.z != pb.z:
                problems.append("elevation mismatch")
            if heading_error:
                problems.append("heading mismatch")
            if self.is_sealed(a) or self.is_sealed(b):
                problems.append("sealed face")
            if self._plates_clash(a, b):
                problems.append("overlapping connector plates")
            if not self._kinds_mate(a, b):
                problems.append("mismatched bridge joint")
            if problems:
                issues.append({
                    "a": list(a), "b": list(b),
                    "gap_mm": pa.distance_to(pb),
                    "height_mm": abs(float(pa.z - pb.z)),
                    "heading_error_deg": heading_error * DEGREES_PER_STEP,
                    "problems": problems,
                })
        return issues

    @property
    def piece_counts(self) -> dict[str, int]:
        counts: dict[str, int] = {}
        for placement in self.placements:
            counts[placement.piece.id] = counts.get(placement.piece.id, 0) + 1
        return counts

    def bounds(self) -> tuple[float, float, float, float]:
        """Outer envelope ``(min_x, min_y, max_x, max_y)`` in mm.

        Centreline samples are grown by each piece's half-width *perpendicular to the
        direction of travel* (plus any declared end overhang along it at the line
        ends). The sampled local footprint is cached by immutable geometry+heading;
        placements then differ only by translation.
        """
        if not self.placements:
            return (0.0, 0.0, 0.0, 0.0)
        min_x = min_y = float("inf")
        max_x = max_y = float("-inf")
        for placement in self.placements:
            piece = placement.piece
            x0, y0 = placement.frame.xy()
            bx0, by0, bx1, by1 = _local_footprint_bounds(
                piece.paths, piece.width, piece.end_overhang, placement.frame.heading
            )
            min_x = min(min_x, x0 + bx0)
            min_y = min(min_y, y0 + by0)
            max_x = max(max_x, x0 + bx1)
            max_y = max(max_y, y0 + by1)
        return (min_x, min_y, max_x, max_y)

    def size(self) -> tuple[float, float]:
        """Footprint ``(width, height)`` in mm."""
        min_x, min_y, max_x, max_y = self.bounds()
        return (max_x - min_x, max_y - min_y)

    def track_length(self) -> float:
        """Length of the complete 3D centreline union, in mm.

        Count every junction route, but count shared line/arc sections only once.
        Unknown Segment subclasses contribute their declared length.
        """
        # Desktop/library metric; the editor does not need congruence machinery.
        from ._congruence import curve_length

        return curve_length(self)

    # -- construction ----------------------------------------------------------

    def with_piece(self, piece: PieceType, frame: Pose) -> tuple[Layout, int]:
        """Add a free-standing piece; returns the new layout and its placement index."""
        placements = self.placements + (Placement(piece, frame),)
        return Layout(placements, dict(self.links), self.accessories), len(placements) - 1

    def attach(self, piece: PieceType, entry_port: int, at: End) -> tuple[Layout, int]:
        """Plug *piece* into the open end *at*, entering through *entry_port*.

        Raises:
            ValueError: if *at* is already occupied, both mating ends carry a body
                overhang (two level-crossing plates cannot share a joint), or their
                connector kinds do not mate (a ramp's top takes only an arch's foot).
        """
        if at in self.links:
            raise ValueError(f"end {at} is already connected to {self.links[at]}")
        if self.is_sealed(at):
            raise ValueError(f"end {at} is a sealed buffer face; nothing can mate there")
        if entry_port in piece.sealed:
            raise ValueError(f"port {entry_port} of {piece.id} is sealed and cannot mate")
        host = self.placements[at[0]].piece
        if host.end_overhang > 0 and piece.end_overhang > 0:
            raise ValueError(
                f"{host.id} and {piece.id} both overhang their connectors; their "
                "plates would overlap, so they cannot join directly"
            )
        if not kinds_mate(host.ports[at[1]].kind, piece.ports[entry_port].kind):
            raise ValueError(f"{host.id} and {piece.id} cannot join there: {_BRIDGE_JOINT}")
        # pose_of() already points outward from the existing piece, which is exactly the
        # direction the layout continues in -- what frame_for() wants.
        frame = piece.frame_for(entry_port, self.pose_of(at))
        placements = self.placements + (Placement(piece, frame),)
        new_index = len(placements) - 1
        links = dict(self.links)
        links[at] = (new_index, entry_port)
        links[(new_index, entry_port)] = at
        return Layout(placements, links, self.accessories), new_index

    def remove(self, index: int) -> Layout:
        """Take one placed piece off the floor.

        Its joints open up, its stones come off with it, and later placements shift
        down one index (links and accessories are remapped accordingly).
        """
        if not 0 <= index < len(self.placements):
            raise ValueError(f"no placement {index}")
        placements = self.placements[:index] + self.placements[index + 1 :]

        def remap(i: int) -> int:
            return i - 1 if i > index else i

        links: dict[End, End] = {}
        for (ai, ap), (bi, bp) in self.links.items():
            if ai == index or bi == index:
                continue
            links[(remap(ai), ap)] = (remap(bi), bp)
        accessories = tuple(
            (remap(entry[0]), *entry[1:])
            for entry in self.accessories
            if entry[0] != index
        )
        return Layout(placements, links, accessories)

    def join(self, a: End, b: End, force: bool = False) -> Layout:
        """Record that two existing open ends mate -- the move that closes a loop.

        With ``force`` the geometric check is skipped, recording a *forced* fit: a join
        the designed-in play of real DUPLO connectors can absorb even though the maths
        says the ends do not exactly coincide.

        Raises:
            ValueError: if either end is occupied, their connector kinds do not mate,
                or (unless forced) the two do not physically meet.
        """
        if a == b:
            raise ValueError("a connector cannot join to itself")
        for end in (a, b):
            if end in self.links:
                raise ValueError(f"end {end} is already connected")
            if self.is_sealed(end):
                raise ValueError(f"end {end} is a sealed buffer face; it cannot mate")
        piece_a = self.placements[a[0]].piece
        piece_b = self.placements[b[0]].piece
        if self._plates_clash(a, b):
            raise ValueError(
                f"{piece_a.id} and {piece_b.id} both overhang their connectors; "
                "their plates would overlap, so they cannot join directly"
            )
        # Not even forced: a play in the connectors cannot make an overlap joint.
        if not self._kinds_mate(a, b):
            raise ValueError(f"{piece_a.id} and {piece_b.id} cannot join there: "
                             f"{_BRIDGE_JOINT}")
        pose_a, pose_b = self.pose_of(a), self.pose_of(b)
        if not force and not pose_a.connects_to(pose_b):
            raise ValueError(
                f"ends do not meet: {pose_a!r} vs {pose_b!r} "
                f"(gap {pose_a.distance_to(pose_b):.3f} mm)"
            )
        links = dict(self.links)
        links[a] = b
        links[b] = a
        return Layout(self.placements, links, self.accessories)

    # -- accessories -------------------------------------------------------------

    def with_accessory(
        self, placement: int, accessory_id: str, at_port: int | None = None
    ) -> Layout:
        """Clip an action stone onto a placement.

        ``at_port`` positions the stone at that connector's face instead of
        mid-piece.  A face stone only acts on trains RUNNING INTO that face (a train
        setting off away from it sits past the trigger already) -- which is exactly
        what makes a direction stone at a buffer face a safe reversing terminator.
        """
        if not 0 <= placement < len(self.placements):
            raise ValueError(f"no placement {placement}")
        if at_port is not None and not (
            0 <= at_port < len(self.placements[placement].piece.ports)
        ):
            raise ValueError(f"placement {placement} has no port {at_port}")
        _check_stone(self.placements[placement].piece, accessory_id)
        entry = (placement, accessory_id) if at_port is None else (
            placement,
            accessory_id,
            at_port,
        )
        return Layout(
            self.placements,
            dict(self.links),
            self.accessories + (entry,),
        )

    def without_accessory(
        self, placement: int, accessory_id: str, *, at_port: int | None,
    ) -> Layout:
        """Remove one matching stone, preserving other stones of the same colour.

        ``at_port`` None selects the midpoint; an integer selects that connector
        face only.
        """
        if not 0 <= placement < len(self.placements):
            raise ValueError(f"no placement {placement}")
        if at_port is not None and (
            type(at_port) is not int
            or not 0 <= at_port < len(self.placements[placement].piece.ports)
        ):
            raise ValueError(f"placement {placement} has no port {at_port}")
        accessories = list(self.accessories)
        for i in range(len(accessories) - 1, -1, -1):
            entry = accessories[i]
            position = entry[2] if len(entry) > 2 else None
            if entry[0] == placement and entry[1] == accessory_id and position == at_port:
                accessories.pop(i)
                break
        else:
            raise ValueError(f"no {accessory_id!r} on placement {placement}")
        return Layout(self.placements, dict(self.links), tuple(accessories))

    def stone_entries_on(self, placement: int) -> list[tuple[str, int | None]]:
        """``(stone id, port position or None)`` for one placement."""
        return [
            (entry[1], entry[2] if len(entry) > 2 else None)
            for entry in self.accessories
            if entry[0] == placement
        ]

    def gaps(self, limit: int | None = None) -> list[tuple[End, End, float]]:
        """Pairs of connectable ends that could join, closest first, with the planar gap in mm.

        Useful for reporting near-misses: a layout that is 4 mm from closing is a
        different kind of answer from one that is 400 mm away. A buffer's sealed
        face mates with nothing and is never paired, nor are ends that could never
        join (a piece's own two, say). Equal gaps keep end order.

        Without *limit* every pair is listed. With it, only that many of the
        closest, found by a sweep along the wider axis that measures only pairs
        still able to beat the worst one kept.
        """
        ends = self.connectable_ends()
        poses = [self.pose_of(end) for end in ends]  # once per end, not per pair
        if limit is None:
            out = [(ends[i], ends[j], poses[i].distance_to(poses[j]))
                   for i in range(len(ends)) for j in range(i + 1, len(ends))
                   if self._could_join(ends[i], ends[j])]
            out.sort(key=lambda t: t[2])
            return out
        if limit < 1 or len(ends) < 2:
            return []
        # A gap is at least the pair's distance along either axis, less the error of
        # converting each end's exact coordinates to float, which `slack` bounds.
        points = [(float(pose.x), float(pose.y)) for pose in poses]
        slack = [2 * (_float_error(pose.x) + _float_error(pose.y)) for pose in poses]
        spans = [max(p[k] for p in points) - min(p[k] for p in points) for k in (0, 1)]
        along = 0 if spans[0] >= spans[1] else 1
        order = sorted(range(len(ends)), key=lambda k: points[k][along])
        shrink = 1 - 2.0 ** -50  # a float difference's own rounding
        kept: list[tuple[float, int, int]] = []  # the worst kept (gap, i, j), negated, on top
        for position, first in enumerate(order):
            for second in order[position + 1:]:
                if len(kept) == limit:
                    bound = -kept[0][0] + slack[first] + slack[second]
                    if (points[second][along] - points[first][along]) * shrink > bound:
                        break  # every later end lies farther along the sweep
                    if abs(points[second][1 - along] - points[first][1 - along]) * shrink > bound:
                        continue
                i, j = sorted((first, second))
                if not self._could_join(ends[i], ends[j]):
                    continue
                candidate = (-poses[i].distance_to(poses[j]), -i, -j)
                if len(kept) < limit:
                    heapq.heappush(kept, candidate)
                elif candidate > kept[0]:
                    heapq.heapreplace(kept, candidate)
        return [(ends[-i], ends[-j], -gap) for gap, i, j in sorted(kept, reverse=True)]


def _float_error(value: Alg) -> float:
    """A bound on ``|float(value) - value|``: float() rounds four terms and three sums."""
    a, b, c, d = (abs(float(coefficient)) for coefficient in value.coeffs())
    return 2.0 ** -48 * (a + 1.5 * b + 1.8 * c + 2.5 * d)


# --------------------------------------------------------------------------------------
# Serialisation
# --------------------------------------------------------------------------------------


def layout_to_dict(layout: Layout) -> dict[str, Any]:
    """Serialise a layout, preserving exact geometry.

    Frames are written as their four exact rational coefficients rather than decimals,
    so a saved layout reloads bit-identical and still passes the closure test.
    """
    return {
        "format": "duplotrain-layout/1",
        "placements": [
            {
                "piece": p.piece.id,
                "frame": {
                    "x": _alg_to_json(p.frame.x),
                    "y": _alg_to_json(p.frame.y),
                    "z": _alg_to_json(p.frame.z),
                    "heading": p.frame.heading,
                },
            }
            for p in layout.placements
        ],
        "links": sorted(
            [list(a) + list(b) for a, b in layout.links.items() if a < b]
        ),
        "accessories": [list(entry) for entry in layout.accessories],
    }


def layout_from_dict(data: Mapping[str, Any], pieces: Mapping[str, PieceType]) -> Layout:
    """Rebuild a layout from :func:`layout_to_dict` output."""
    check_layout_json(data)

    placements = []
    for entry in data["placements"]:
        piece_id = entry["piece"]
        if piece_id not in pieces:
            raise ValueError(f"layout uses unknown piece {piece_id!r}")
        frame_spec = entry["frame"]
        frame = Pose(
            _alg_from_json(frame_spec["x"]),
            _alg_from_json(frame_spec["y"]),
            _alg_from_json(frame_spec["z"]),
            frame_spec["heading"],
        )
        placements.append(Placement(pieces[piece_id], frame))

    def check_end(index: int, port: int) -> None:
        if not 0 <= index < len(placements):
            raise ValueError(f"layout refers to placement {index}, which does not exist")
        if not 0 <= port < len(placements[index].piece.ports):
            raise ValueError(f"placement {index} has no port {port}")

    links: dict[End, End] = {}
    for ai, ap, bi, bp in data.get("links", []):
        check_end(ai, ap)
        check_end(bi, bp)
        if ap in placements[ai].piece.sealed or bp in placements[bi].piece.sealed:
            raise ValueError("sealed faces cannot be linked")
        if (ai, ap) in links or (bi, bp) in links or (ai, ap) == (bi, bp):
            raise ValueError(f"end ({ai}, {ap}) or ({bi}, {bp}) is linked twice")
        links[(ai, ap)] = (bi, bp)
        links[(bi, bp)] = (ai, ap)
    accessories = data.get("accessories", [])
    for entry in accessories:
        check_end(entry[0], entry[2] if len(entry) > 2 else 0)
        _check_stone(placements[entry[0]].piece, entry[1])
    return Layout(tuple(placements), links, accessories)


def _check_stone(piece: PieceType, accessory_id: str) -> None:
    """The one rule for every way a stone reaches a layout: a known stone, on a straight.

    A file from elsewhere, or a caller of :meth:`Layout.with_accessory`, must not
    bring in a stone that no drive, check or removal understands.
    """
    if accessory_id not in ACCESSORIES:
        raise ValueError(f"unknown action stone {accessory_id!r}")
    if piece.id not in STONE_MOUNTS:
        raise ValueError(f"action stones clip onto straights, not {piece.id!r}")


def build_chain(
    pieces: Iterable[tuple[PieceType, int, int]], start: Pose | None = None
) -> Layout:
    """Build a simple chain from ``(piece, entry_port, exit_port)`` triples.

    Handy in tests and at the REPL: ``build_chain([(curve, 0, 1)] * 12)`` lays twelve
    curves nose to tail.
    """
    layout = Layout()
    cursor: End | None = None
    for piece, entry, exit_port in pieces:
        if cursor is None:
            frame = piece.frame_for(entry, start or ORIGIN)
            layout, index = layout.with_piece(piece, frame)
        else:
            layout, index = layout.attach(piece, entry, cursor)
        cursor = (index, exit_port)
    return layout
