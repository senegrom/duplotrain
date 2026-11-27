"""Track piece definitions.

A piece is described by the *paths a train can take through it*, not by its outline.
Each path is a chain of primitive segments -- a straight run, a circular arc, or a
ramp -- laid out in the piece's own local frame.  Everything else is derived:

* **Ports** are the endpoints of those paths.  Endpoints that land on the same point
  facing the same way are merged, which is what turns two paths sharing a stem into a
  three-port switch.
* **Routes** are the port pairs a train can actually run between.
* **Centrelines** are sampled from the segments for collision checking and drawing.

The payoff is that a new piece is a few lines of JSON.  Describe where its paths go and
the rest of the program -- solver, collision, renderer -- picks it up with no changes.

Lengths and radii are exact :class:`~duplotrain.exact.Alg` values rather than plain
decimals.  That matters more than it looks: if a straight piece happens to be exactly as
long as the chord of a curve (a natural way to design a toy track system), that length is
irrational, and rounding it to a decimal would make genuinely closed loops fail the
closure test.  Writing it as an exact field element keeps the test honest.
"""

from __future__ import annotations

import math
import re
from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from functools import lru_cache
from typing import Any

from .exact import Alg, alg
from .geometry import DEGREES_PER_STEP, HEADING_STEPS, Pose, cos_sin, degrees_to_steps
from .validation import MAX_ID_LENGTH

#: Catalogue numbers: an integer ratio, or a decimal whose exponent stays small.
_INTEGER = re.compile(r"[+-]?\d+")
_DECIMAL = re.compile(r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE]([+-]?\d+))?")
#: Control characters but tab and newline, and unpaired surrogates, which no
#: terminal can print.
_CONTROL = re.compile(r"[\x00-\x08\x0b-\x1f\x7f-\x9f\ud800-\udfff]")
#: Longest path of a catalogue piece, and the farthest a path may start from the
#: piece's origin along each axis, mm: sampling cost grows with a piece's track.
MAX_PATH_LENGTH = 10_000.0
#: Largest coefficient of an {"alg": ...} or {"chord": ...} length. The float images
#: that bound a path's length and start then stay within a nanometre; signs are
#: decided exactly.
MAX_ALG_COEFFICIENT = 1_000_000
#: A JSON integer escapes the text limits above: bound every numerator and
#: denominator, which still admits each 64-character decimal they accept.
MAX_CATALOGUE_NUMBER_BITS = 512
#: Widest piece and longest end overhang, mm. A collision query scans the grid
#: cells its own and the widest stored piece's half widths can reach.
MAX_PIECE_WIDTH = 1_000.0
#: Narrowest piece, mm: sampled every 8 mm, two narrower tracks could cross unseen
#: between the samples.
MIN_PIECE_WIDTH = 8.0
#: Paths per piece and segments per path. Preprocessing grows with the square of
#: a piece's paths, sampling with its segments; real pieces use two and one.
MAX_PATHS = 16
MAX_SEGMENTS = 64
#: Connector kinds. Every end of ordinary track is a "track" connector, a jigsaw
#: tab and socket that mates any other. The bridge joins its ramp and its arch by
#: an overlap instead: a ramp's top carries only an arch's foot, and an arch's
#: foot rests only on a ramp's top.
PORT_KINDS = ("track", "ramp_top", "arch_foot")
_MATING = frozenset({("track", "track"), ("ramp_top", "arch_foot"), ("arch_foot", "ramp_top")})


def kinds_mate(a: str, b: str) -> bool:
    """Can a connector of kind *a* mate one of kind *b*?"""
    return (a, b) in _MATING


def _number(value: Any) -> Fraction:
    """An exact catalogue number, refusing text Fraction would take ages to build.

    ``"1e16000000"`` is short, but it is a sixteen-million-digit integer.
    """
    if isinstance(value, bool) or not isinstance(value, (int, float, str, Fraction)):
        raise ValueError(f"cannot read a number from {value!r}")
    if not isinstance(value, (int, Fraction)):
        text = str(value).strip()
        numerator, slash, denominator = text.partition("/")
        match = None if slash else _DECIMAL.fullmatch(text)
        if len(text) > 64 or not (
            (slash and _INTEGER.fullmatch(numerator) and _INTEGER.fullmatch(denominator))
            or (match and abs(int(match.group(1) or 0)) <= 64)
        ):
            raise ValueError(f"cannot read a catalogue number from {value!r}")
        if slash and int(denominator) == 0:
            raise ValueError(f"catalogue number {value!r} divides by zero")
        value = text
    number = Fraction(value)
    if (number.numerator.bit_length() > MAX_CATALOGUE_NUMBER_BITS
            or number.denominator.bit_length() > MAX_CATALOGUE_NUMBER_BITS):
        # Do not interpolate huge ints: formatting those can itself fail or be costly.
        raise ValueError("catalogue number numerator and denominator may use at most "
                         f"{MAX_CATALOGUE_NUMBER_BITS} bits")
    return number


def parse_length(value: Any) -> Alg:
    """Parse a catalogue length into an exact field element.

    Accepts:

    * a plain number -- ``152.5`` becomes ``305/2`` exactly (parsed via ``str``, so no
      binary-float noise creeps in);
    * ``{"alg": [a, b, c, d]}`` -- the value ``a + b*sqrt2 + c*sqrt3 + d*sqrt6``;
    * ``{"chord": {"radius": R, "degrees": D}}`` -- the straight-line distance between
      the ends of that arc, i.e. ``2 R sin(D/2)``.  Use this when a straight piece is
      built to match a curve's end-to-end span.
    """
    if isinstance(value, Alg):
        return value
    if isinstance(value, (int, float, str, Fraction)) and not isinstance(value, bool):
        return alg(_number(value))
    if isinstance(value, dict):
        if "alg" in value:
            if not isinstance(value["alg"], (list, tuple)) or len(value["alg"]) != 4:
                raise ValueError(f"an alg length takes a list of four numbers, not {value!r}")
            length = Alg(*(_number(x) for x in value["alg"]))
        elif "chord" in value:
            spec = value["chord"]
            if not isinstance(spec, dict):
                raise ValueError(f"a chord takes an object with a radius and degrees, not {spec!r}")
            radius = parse_length(spec.get("radius"))
            degrees = _number(spec.get("degrees"))
            if degrees % 30:  # the half angle must lie on the 15-degree lattice
                raise ValueError(f"a chord's angle of {degrees} deg is not a multiple of 30 deg")
            _, sin_half = cos_sin(degrees_to_steps(degrees / 2))
            length = radius * sin_half * 2
        else:
            raise ValueError(f"unrecognised length expression {value!r}")
        # Also after a chord's product: nested chords grow the coefficients.
        if any(abs(x) > MAX_ALG_COEFFICIENT for x in length.coeffs()):
            raise ValueError("a length's alg coefficients may be at most "
                             f"{MAX_ALG_COEFFICIENT:,} in size")
        return length
    raise ValueError(f"cannot read a length from {value!r}")


# --------------------------------------------------------------------------------------
# Primitive segments
# --------------------------------------------------------------------------------------


class Segment:
    """One primitive stretch of track, expressed in the frame where it starts."""

    #: Change in heading across the segment, in lattice steps.
    turn_steps: int = 0

    def delta(self) -> tuple[Alg, Alg, Alg]:
        """Displacement ``(dx, dy, dz)`` from segment start to segment end."""
        raise NotImplementedError

    def length(self) -> float:
        """Arc length along the centreline, in millimetres."""
        raise NotImplementedError

    def sample(self, spacing: float) -> list[tuple[float, float, float, float]]:
        """Points along the centreline as ``(x, y, z, heading_rad)``, in the segment's
        own start frame, at roughly *spacing* mm apart.

        The start point is excluded -- callers chain segments and already hold it.
        """
        raise NotImplementedError


@dataclass(frozen=True, slots=True)
class Straight(Segment):
    """A straight run of the given length."""

    run: Alg

    def delta(self) -> tuple[Alg, Alg, Alg]:
        return (self.run, alg(0), alg(0))

    def length(self) -> float:
        return abs(float(self.run))

    def sample(self, spacing: float) -> list[tuple[float, float, float, float]]:
        run = float(self.run)
        n = max(1, math.ceil(abs(run) / spacing))
        return [(run * i / n, 0.0, 0.0, 0.0) for i in range(1, n + 1)]


@dataclass(frozen=True, slots=True)
class Arc(Segment):
    """A circular arc of the given centreline radius.

    ``degrees`` is positive for a left turn and negative for a right turn.  Because a
    DUPLO connector is genderless, one physical curve serves as both -- the solver just
    enters it from the other end -- so a catalogue entry only needs one handedness.
    """

    radius: Alg
    degrees: int

    turn_steps: int = field(default=0, init=False)

    def __post_init__(self) -> None:
        # Validate before converting: int(30.9) would silently change the geometry
        # and turn an off-grid catalogue piece into a falsely exact 30-degree arc.
        try:
            degrees = Fraction(self.degrees)
        except (TypeError, ValueError, OverflowError) as exc:
            raise ValueError("arc degrees must be a whole multiple of 15") from exc
        if isinstance(self.degrees, bool) or degrees % DEGREES_PER_STEP:
            raise ValueError("arc degrees must be a whole multiple of 15")
        object.__setattr__(self, "degrees", int(degrees))
        object.__setattr__(
            self, "turn_steps", int(degrees) // DEGREES_PER_STEP % HEADING_STEPS
        )

    def delta(self) -> tuple[Alg, Alg, Alg]:
        # Entering at the origin heading +x, an arc turning left by theta ends at
        # (R sin theta, R (1 - cos theta)); a right turn mirrors the lateral term.
        # Note x uses |theta| -- an arc always advances forward, whichever way it bends.
        c, s = cos_sin(degrees_to_steps(abs(self.degrees)))
        forward = self.radius * s
        lateral = self.radius * (alg(1) - c)
        if self.degrees < 0:
            lateral = -lateral
        return (forward, lateral, alg(0))

    def length(self) -> float:
        return abs(float(self.radius) * math.radians(self.degrees))

    def sample(self, spacing: float) -> list[tuple[float, float, float, float]]:
        n = max(2, math.ceil(self.length() / spacing))
        r = float(self.radius)
        theta = math.radians(self.degrees)
        sign = 1.0 if theta >= 0 else -1.0
        out = []
        for i in range(1, n + 1):
            t = abs(theta) * i / n
            out.append((r * math.sin(t), sign * r * (1.0 - math.cos(t)), 0.0, sign * t))
        return out


@dataclass(frozen=True, slots=True)
class Ramp(Segment):
    """A straight run that also changes height.

    The plan-view footprint is the horizontal *run*; ``rise`` is the height gained.  Loop
    closure cares about the run, and about the rises summing to zero around the loop --
    which is exactly how this is modelled.
    """

    run: Alg
    rise: Alg

    def delta(self) -> tuple[Alg, Alg, Alg]:
        return (self.run, alg(0), self.rise)

    def length(self) -> float:
        return math.hypot(float(self.run), float(self.rise))

    def sample(self, spacing: float) -> list[tuple[float, float, float, float]]:
        run, rise = float(self.run), float(self.rise)
        n = max(1, math.ceil(max(abs(run), 1e-9) / spacing))
        return [(run * i / n, 0.0, rise * i / n, 0.0) for i in range(1, n + 1)]


# --------------------------------------------------------------------------------------
# Paths, ports and routes
# --------------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Path:
    """A route through a piece: a starting pose plus a chain of segments."""

    start: Pose
    segments: tuple[Segment, ...]

    def end(self) -> Pose:
        """Pose at the far end of the path, in the piece's local frame."""
        pose = self.start
        for seg in self.segments:
            dx, dy, dz = seg.delta()
            pose = pose.then(dx, dy, dz, seg.turn_steps)
        return pose

    def length(self) -> float:
        return sum(seg.length() for seg in self.segments)

    def sample(self, spacing: float = 8.0) -> list[tuple[float, float, float]]:
        """Centreline points ``(x, y, z)`` in the piece's local frame, both ends included.

        Runs in floating point: these points feed collision checks and drawing, where
        sub-micron exactness buys nothing and speed matters.
        """
        return [(x, y, z) for x, y, z, _heading in self.sample_headed(spacing)]

    def sample_headed(self, spacing: float = 8.0) -> list[tuple[float, float, float, float]]:
        """The points of :meth:`sample`, each with the direction of travel there, in radians."""
        x, y, z = self.start.xyz()
        theta = math.radians(self.start.degrees)
        pts: list[tuple[float, float, float, float]] = [(x, y, z, theta)]
        for seg in self.segments:
            cos_t, sin_t = math.cos(theta), math.sin(theta)
            for lx, ly, lz, turned in seg.sample(spacing):
                pts.append((x + cos_t * lx - sin_t * ly, y + sin_t * lx + cos_t * ly, z + lz,
                            theta + turned))
            dx, dy, dz = seg.delta()
            fdx, fdy, fdz = float(dx), float(dy), float(dz)
            x, y = x + cos_t * fdx - sin_t * fdy, y + sin_t * fdx + cos_t * fdy
            z += fdz
            theta += math.radians(seg.turn_steps * (360 / HEADING_STEPS))
        return pts


@dataclass(frozen=True, slots=True)
class Port:
    """A connector on the edge of a piece.

    ``pose`` sits at the connector face and its heading points *outward*, away from the
    piece.  Two pieces mate when one port's pose faces exactly opposite the other's
    and their kinds mate (see :data:`PORT_KINDS`).
    """

    name: str
    pose: Pose
    kind: str = "track"


@dataclass(frozen=True, slots=True)
class Route:
    """A pair of ports a train can travel between, and the path that joins them."""

    port_a: int
    port_b: int
    path_index: int


@dataclass(frozen=True, slots=True)
class PieceType:
    """A kind of track piece: its paths, derived ports and routes, and metadata."""

    id: str
    name: str
    category: str
    paths: tuple[Path, ...]
    ports: tuple[Port, ...]
    routes: tuple[Route, ...]
    width: float = 40.0
    #: Solid body extending past each connector plane, mm -- beyond the standard
    #: interlock tab.  Two overhanging ends cannot legally mate (their bodies would
    #: claim the same strip of floor), which is how the level crossing's road plate
    #: forbids a second level crossing directly in series.
    end_overhang: float = 0.0
    #: Port indices that are dead faces rather than connectors -- the far end of a
    #: buffer stop.  Nothing may ever mate with a sealed port, and the solver never
    #: routes through one, so a sealed piece can terminate track but not join it.
    sealed: frozenset[int] = frozenset()
    #: True where other track may run beneath this piece wherever its deck stands
    #: at least ``collision.UNDERPASS_MIN`` higher: the bridge span (a train passes
    #: under the 10872 mid-arch) and the high end of each ramp.
    underpass: bool = False
    part_numbers: tuple[str, ...] = ()
    notes: str = ""
    provisional: bool = False

    @property
    def is_junction(self) -> bool:
        """True when the piece offers a choice of route (a switch or a crossing)."""
        return len(self.ports) > 2

    def transit(self, entry_port: int) -> list[tuple[int, Route]]:
        """Ports reachable by entering at *entry_port*, with the route taken."""
        out = []
        for route in self.routes:
            if route.port_a == entry_port:
                out.append((route.port_b, route))
            elif route.port_b == entry_port:
                out.append((route.port_a, route))
        return out

    def frame_for(self, entry_port: int, at_end: Pose) -> Pose:
        """World pose of the piece's local origin when *entry_port* mates with *at_end*.

        *at_end* is an open track end whose heading is the direction the layout wants to
        continue in.  The entry port must land on that point facing back the other way,
        since a connector's heading points outward.
        """
        port = self.ports[entry_port].pose
        rotation = (at_end.heading + HEADING_STEPS // 2 - port.heading) % HEADING_STEPS
        c, s = cos_sin(rotation)
        return Pose(
            at_end.x - (c * port.x - s * port.y),
            at_end.y - (s * port.x + c * port.y),
            at_end.z - port.z,
            rotation,
        )

    def exit_delta(self, entry_port: int, exit_port: int) -> tuple[Alg, Alg, Alg, int]:
        """Displacement from the entry connection to the exit connection.

        Expressed in the frame of the open end being built onto, so the solver advances
        with a single :meth:`~duplotrain.geometry.Pose.then` call and never builds a
        transform.  The heading returned is the direction the layout carries on in.
        """
        entry = self.ports[entry_port].pose
        exit_ = self.ports[exit_port].pose
        # Rotate the piece so the entry port faces along -x, then read off the exit.
        rotation = (HEADING_STEPS // 2 - entry.heading) % HEADING_STEPS
        c, s = cos_sin(rotation)
        dx, dy = exit_.x - entry.x, exit_.y - entry.y
        return (
            c * dx - s * dy,
            s * dx + c * dy,
            exit_.z - entry.z,
            (exit_.heading + rotation) % HEADING_STEPS,
        )

    @property
    def minimum_z(self) -> Alg:
        """The lowest centreline height over every path, in the local frame.

        Straights, arcs and ramps are level or linear in height, so their segment
        ends hold every extremum, exactly -- a dip hidden between level connectors
        too. An unknown Segment subclass has no exact height profile: its own
        samples stand in, as they do for its collisions and drawing, where they dip
        more than float noise under its exact ends.
        The bounded cache is keyed by geometry, never by a catalogue identifier.
        """
        return _minimum_path_z(self.paths)

    def all_centrelines(self, spacing: float = 8.0) -> list[list[tuple[float, float, float]]]:
        # Cache immutable samples, never the caller's mutable outer/inner lists.
        # Geometry (not a catalogue id) is the key, so custom pieces cannot alias.
        return [list(line) for line in _sample_paths(self.paths, spacing)]

    @property
    def body_radius(self) -> float:
        """Radius of the discs the piece's body is sampled with in overlap checks.

        Track is its centreline swept by a disc of half its width, which reaches as
        far past each end as to each side. A body that overhangs its connectors by
        less than that, the level crossing's road plate, would so claim floor
        beyond its own ends: its discs have the overhang for their radius, unless
        that is under ``_MIN_BODY_RADIUS`` or the body more than ``_MAX_BODY_WIDTH``
        of them wide.
        """
        return _body_radius(self.width, self.end_overhang)

    def _free_ends(self, open_ports: frozenset[int]) -> tuple[tuple[bool, bool], ...]:
        """Per path, whether nothing is joined at its start and at its end: at the
        *open_ports*, and at a sealed face, which nothing ever joins."""
        free = self.sealed | open_ports
        if not free:
            return ()
        ends = [(False, False)] * len(self.paths)
        for route in self.routes:
            ends[route.path_index] = (route.port_a in free, route.port_b in free)
        return tuple(ends)

    def body_points(
        self, spacing: float = 8.0, open_ports: frozenset[int] = frozenset()
    ) -> tuple[tuple[float, float, float], ...]:
        """Centres of those discs, in the piece's own frame.

        The sampled centrelines; for a body sampled with its overhang, rows of them
        across its width, so that the discs end where the body does on every side.
        Past a joined end the half disc lies on the neighbour's floor. Past an end
        nothing is joined to, an open connector among *open_ports* or a sealed face,
        the body reaches as far as its connector's tab, ``TAB_REACH``, or its own
        overhang where that is longer: the centreline's samples whose discs would
        reach farther, those nearer along the track to that end than the two radii
        differ, are left out here, and :meth:`body_clouds` has smaller discs there.
        The sample nearest a path's middle always stays. With more of its ends
        joined a body holds all it held with fewer.
        """
        return _body_points(self.paths, self.width, self.end_overhang, spacing,
                            self._free_ends(open_ports))

    def body_clouds(
        self, spacing: float = 8.0, open_ports: frozenset[int] = frozenset()
    ) -> tuple[tuple[tuple[tuple[float, float, float], ...], float], ...]:
        """Every disc of the body, as clouds of ``(centres, radius)`` in the piece's
        own frame: :meth:`body_points`, and after them the discs at the ends nothing
        is joined to or, for a body sampled with its overhang, the fill of its corners.

        At each sample that :meth:`body_points` leaves out stands a row of discs
        across the track, their radius the reach the body has past that end, no
        farther apart than it and each inside the disc the sample had.

        Rows of discs leave each corner of a body sampled with its overhang round
        by 0.41 of their radius, which two such bodies could share. Three discs of
        a quarter of the radius fill it, inside the body: one in the corner and one
        along each edge from it.

        An overlap audit checks every cloud. A search prunes with the first, and
        of the track it starts from with the discs at open ends as well: what is
        left, it leaves to its final audit.
        """
        return _body_clouds(self.paths, self.width, self.end_overhang, spacing,
                            self._free_ends(open_ports))


def _lowest(values: Iterable[Alg]) -> Alg | None:
    """The least of exact *values*, compared exactly (None when there are none)."""
    low = None
    for value in values:
        if low is None or (value - low).sign() < 0:
            low = value
    return low


@lru_cache(maxsize=128)
def _minimum_path_z(paths: tuple[Path, ...]) -> Alg:
    heights = []
    for path in paths:
        z = path.start.z
        heights.append(z)
        for segment in path.segments:
            dz = segment.delta()[2]
            if type(segment) not in (Straight, Arc, Ramp):
                # Float samples carry rounding noise: one counts only where it lies
                # clearly under both exact ends, so track ending on the floor stays on it.
                ends = min(0.0, float(dz))
                dip = min((lz for _x, _y, lz, _h in segment.sample(1.0)), default=ends)
                if dip < ends - 1e-6:
                    heights.append(z + Fraction(dip))
            z = z + dz
            heights.append(z)
    return _lowest(heights)


@lru_cache(maxsize=128)
def _sample_paths(
    paths: tuple[Path, ...], spacing: float
) -> tuple[tuple[tuple[float, float, float], ...], ...]:
    """Bounded local geometry cache shared by rendering and collision checks."""
    return tuple(tuple(path.sample(spacing)) for path in paths)


#: An overhang smaller than this keeps the centreline's discs: rows sampled where
#: the centreline is, 8 mm apart, cover a body only with discs of that radius or more.
_MIN_BODY_RADIUS = 8.0
#: So does a body wider than this many of its overhangs: every row costs what the
#: centreline costs to sample, which a piece's path limits bound, and seventeen rows
#: are the most a body is given.
_MAX_BODY_WIDTH = 18.0


def _body_radius(width: float, end_overhang: float) -> float:
    rows = (_MIN_BODY_RADIUS <= end_overhang < width / 2
            and width <= _MAX_BODY_WIDTH * end_overhang)
    return end_overhang if rows else width / 2


#: How far a connector's jigsaw tab reaches past its plane, mm: one stud, as a straight's
#: ten studs of body over a pitch of eight leave at each end. Past an end nothing is
#: joined to, track claims this much of the floor and not the half of its width.
TAB_REACH = 16.0


@lru_cache(maxsize=256)
def _cut_samples(
    paths: tuple[Path, ...], width: float, end_overhang: float, spacing: float,
    free: tuple[tuple[bool, bool], ...],
) -> tuple[tuple[int, ...], ...]:
    """Per path, the samples whose discs reach too far past an end nothing is joined to.

    *free* says of each path whether its start and its end are such ends. A disc of
    the body's radius reaches the allowed ``max(TAB_REACH, end_overhang)`` past an
    end once its centre lies the difference of the two back along the track. The
    sample nearest a path's middle always stays, which only a path too short to keep
    another would lose: every path has a disc for a search to prune with, and a body
    with an end more joined contains the one with it free.
    """
    depth = _body_radius(width, end_overhang) - max(TAB_REACH, end_overhang)
    if depth <= 0 or not free:
        return ((),) * len(paths)
    cuts = []
    for line, (head, tail) in zip(_sample_paths(paths, spacing), free, strict=True):
        along = [0.0]
        for (x0, y0, _z0), (x1, y1, _z1) in zip(line, line[1:], strict=False):
            along.append(along[-1] + math.hypot(x1 - x0, y1 - y0))
        total = along[-1]
        middle = min(range(len(along)), key=lambda index: abs(along[index] - total / 2))
        cuts.append(tuple(index for index, run in enumerate(along) if index != middle and (
            head and run < depth or tail and total - run < depth)))
    return tuple(cuts)


@lru_cache(maxsize=256)
def _body_points(
    paths: tuple[Path, ...], width: float, end_overhang: float, spacing: float,
    free: tuple[tuple[bool, bool], ...] = (),
) -> tuple[tuple[float, float, float], ...]:
    """See :meth:`PieceType.body_points`; keyed by geometry, as the samples are."""
    radius = _body_radius(width, end_overhang)
    reach = width / 2 - radius  # how far to each side of the centreline the centres go
    if not reach:
        cuts = _cut_samples(paths, width, end_overhang, spacing, free)
        return tuple(point for line, cut in zip(_sample_paths(paths, spacing), cuts, strict=True)
                     for index, point in enumerate(line) if index not in cut)
    # Rows no farther apart than the radius, sampled where the centreline is (and
    # no farther apart than the radius either): neighbouring discs overlap well
    # inside the body, whose edges are scalloped by less than a seventh of the
    # radius, and each lies inside the disc the centreline had at its sample.
    rows = math.ceil(2 * reach / radius)
    offsets = [reach * (2 * row / rows - 1) for row in range(rows + 1)]
    points = []
    for path in paths:
        for x, y, z, heading in path.sample_headed(min(spacing, radius)):
            across_x, across_y = -math.sin(heading), math.cos(heading)
            points.extend((x + across_x * offset, y + across_y * offset, z)
                          for offset in offsets)
    return tuple(points)


@lru_cache(maxsize=256)
def _end_points(
    paths: tuple[Path, ...], width: float, end_overhang: float, spacing: float,
    free: tuple[tuple[bool, bool], ...] = (),
) -> tuple[tuple[float, float, float], ...]:
    """The centres of the discs at the ends nothing is joined to, their radius
    ``max(TAB_REACH, end_overhang)``: see :meth:`PieceType.body_clouds`."""
    cuts = _cut_samples(paths, width, end_overhang, spacing, free)
    if not any(cuts):
        return ()
    # As a road plate's rows: no farther apart than their radius, from one side of the
    # body to the other, each inside the disc its sample had.
    small = max(TAB_REACH, end_overhang)
    reach = _body_radius(width, end_overhang) - small
    rows = math.ceil(2 * reach / small)
    offsets = [reach * (2 * row / rows - 1) for row in range(rows + 1)]
    points = []
    for path, cut in zip(paths, cuts, strict=True):
        if not cut:
            continue
        headed = path.sample_headed(spacing)
        for index in cut:
            x, y, z, heading = headed[index]
            across_x, across_y = -math.sin(heading), math.cos(heading)
            points.extend((x + across_x * offset, y + across_y * offset, z)
                          for offset in offsets)
    return tuple(points)


@lru_cache(maxsize=256)
def _body_clouds(
    paths: tuple[Path, ...], width: float, end_overhang: float, spacing: float,
    free: tuple[tuple[bool, bool], ...] = (),
) -> tuple[tuple[tuple[tuple[float, float, float], ...], float], ...]:
    """See :meth:`PieceType.body_clouds`; keyed by geometry, as the samples are."""
    radius = _body_radius(width, end_overhang)
    rows = (_body_points(paths, width, end_overhang, spacing, free), radius)
    if radius == width / 2:
        ends = _end_points(paths, width, end_overhang, spacing, free)
        return (rows, (ends, max(TAB_REACH, end_overhang))) if ends else (rows,)
    fill = radius / 4
    points = []
    for path in paths:
        ends = path.sample_headed(MAX_PATH_LENGTH)  # the two ends are all it takes
        for (x, y, z, heading), outward in ((ends[0], -1.0), (ends[-1], 1.0)):
            along_x, along_y = outward * math.cos(heading), outward * math.sin(heading)
            across_x, across_y = -math.sin(heading), math.cos(heading)
            for side in (1.0, -1.0):
                # The corner, and from it back along the track and in towards it.
                corner_x = x + along_x * radius + side * across_x * width / 2
                corner_y = y + along_y * radius + side * across_y * width / 2
                points.extend(
                    (corner_x - along_x * back - side * across_x * inward,
                     corner_y - along_y * back - side * across_y * inward, z)
                    for back, inward in ((fill, fill), (2 * fill, fill), (fill, 2 * fill)))
    return (rows, (tuple(points), fill))


# --------------------------------------------------------------------------------------
# Parsing
# --------------------------------------------------------------------------------------


def _parse_segment(spec: dict[str, Any]) -> Segment:
    if not isinstance(spec, dict):
        raise ValueError("a segment must be an object")
    kind = spec.get("type")
    if kind == "straight":
        segment: Segment = Straight(run=parse_length(spec["run"]))
    elif kind == "arc":
        try:
            degrees = _number(spec["degrees"])
        except ValueError as exc:
            raise ValueError("arc degrees must be a whole multiple of 15") from exc
        segment = Arc(radius=parse_length(spec["radius"]), degrees=degrees)
    elif kind == "ramp":
        segment = Ramp(run=parse_length(spec["run"]), rise=parse_length(spec["rise"]))
    else:
        raise ValueError(f"unknown segment type {kind!r}")
    # Zero or negative lengths fold a piece onto itself, so it would pass as a
    # loop; signs are exact, since cancelling coefficients can fool a float.
    if isinstance(segment, Arc):
        if segment.radius.sign() <= 0 or not 0 < abs(segment.degrees) < 360:
            raise ValueError("an arc needs a positive radius and a nonzero angle below "
                             "a full turn")
    elif segment.run.sign() <= 0:
        raise ValueError(f"a {kind} segment needs a positive run")
    return segment


def _parse_path(spec: dict[str, Any]) -> Path:
    if not isinstance(spec, dict):
        raise ValueError("a path must be an object")
    start_spec = spec.get("start", {})
    if not isinstance(start_spec, dict) or not isinstance(spec.get("segments", []), list):
        raise ValueError("a path's start must be an object and its segments a list")
    start = Pose(
        parse_length(start_spec.get("x", 0)),
        parse_length(start_spec.get("y", 0)),
        parse_length(start_spec.get("z", 0)),
        degrees_to_steps(_number(start_spec.get("heading_deg", 0))),
    )
    # Far from the piece's origin, float samples of its track lose their precision.
    if not all(abs(float(v)) <= MAX_PATH_LENGTH for v in (start.x, start.y, start.z)):
        raise ValueError(f"a path may start at most {MAX_PATH_LENGTH:g} mm from the "
                         "piece's origin along each axis")
    if len(spec["segments"]) > MAX_SEGMENTS:
        raise ValueError(f"a path may have at most {MAX_SEGMENTS} segments")
    path = Path(start=start, segments=tuple(_parse_segment(s) for s in spec["segments"]))
    if not path.segments:
        raise ValueError("a path needs at least one segment")
    if not path.length() <= MAX_PATH_LENGTH:
        raise ValueError(f"a path may be at most {MAX_PATH_LENGTH:g} mm long")
    return path


def _derive_ports_and_routes(
    paths: Sequence[Path], names: Sequence[str] | None, kinds: Sequence[str] = ()
) -> tuple[tuple[Port, ...], tuple[Route, ...]]:
    """Collect path endpoints into a deduplicated port list plus the routes joining them.

    A path's *start* faces backwards out of the piece (a train arrives against it) while
    its *end* faces forwards, so the two are recorded with opposite headings.  Merging
    coincident endpoints is what makes two paths sharing a stem come out as a three-port
    switch rather than four separate connectors.
    """
    ports: list[Port] = []
    index: dict[tuple[Alg, Alg, Alg, int], int] = {}

    def port_for(pose: Pose) -> int:
        key = (pose.x, pose.y, pose.z, pose.heading)
        if key not in index:
            index[key] = len(ports)
            ports.append(Port(name=f"p{len(ports)}", pose=pose))
        return index[key]

    routes: list[Route] = []
    for i, path in enumerate(paths):
        a = port_for(path.start.reversed())
        b = port_for(path.end())
        if a == b:
            raise ValueError("a path must start and end at different ports")
        routes.append(
            Route(port_a=a, port_b=b, path_index=i)
        )

    if names:
        if len(names) != len(ports):
            raise ValueError(f"{len(names)} port names for {len(ports)} ports")
        ports = [Port(name=n, pose=p.pose) for n, p in zip(names, ports, strict=True)]
    if kinds:
        if len(kinds) != len(ports):
            raise ValueError(f"{len(kinds)} port kinds for {len(ports)} ports")
        ports = [Port(p.name, p.pose, kind) for p, kind in zip(ports, kinds, strict=True)]
    return tuple(ports), tuple(routes)


def parse_piece(spec: dict[str, Any]) -> PieceType:
    """Build a :class:`PieceType` from its JSON/dict description."""
    if not isinstance(spec, dict):
        raise ValueError("a piece must be an object")
    piece_id = spec.get("id")
    # An id names the piece on one line: a table row, an inventory key.
    if (not isinstance(piece_id, str) or not piece_id.strip() or len(piece_id) > MAX_ID_LENGTH
            or "\t" in piece_id or "\n" in piece_id):
        raise ValueError(f"a piece needs an id, one line of 1 to {MAX_ID_LENGTH} characters")
    if not isinstance(spec.get("paths", []), list):
        raise ValueError(f"piece {piece_id!r} paths must be a list")
    if len(spec.get("paths", [])) > MAX_PATHS:
        raise ValueError(f"piece {piece_id!r} may have at most {MAX_PATHS} paths")
    # Coercion would misread these: "false" is a true string, "10" two port numbers.
    texts = [piece_id]
    for key, default in {"name": piece_id, "category": "track", "notes": ""}.items():
        if not isinstance(spec.get(key, default), str):
            raise ValueError(f"piece {piece_id!r} {key} must be text")
        texts.append(spec.get(key, default))
    for key in ("part_numbers", "port_names"):
        value = spec.get(key, ())
        if not isinstance(value, (list, tuple)) or not all(isinstance(v, str) for v in value):
            raise ValueError(f"piece {piece_id!r} {key} must be a list of texts")
        texts.extend(value)
    # Catalogue text is printed: a control character would reach a terminal as a command.
    if any(_CONTROL.search(text) for text in texts):
        raise ValueError(f"piece {piece_id!r} text may hold no control characters but tabs "
                         "and newlines, and no unpaired surrogates")
    for key in ("underpass", "provisional"):
        if not isinstance(spec.get(key, False), bool):
            raise ValueError(f"piece {piece_id!r} {key} must be true or false")
    sealed = spec.get("sealed_ports", ())
    if not isinstance(sealed, (list, tuple)) or any(type(i) is not int for i in sealed):
        raise ValueError(f"piece {piece_id!r} sealed_ports must be a list of port numbers")
    kinds = spec.get("port_kinds", ())
    if not isinstance(kinds, (list, tuple)) or any(kind not in PORT_KINDS for kind in kinds):
        raise ValueError(f"piece {piece_id!r} port_kinds must be a list of "
                         f"{', '.join(PORT_KINDS)}")
    try:
        paths = tuple(_parse_path(p) for p in spec["paths"])
    except KeyError as exc:
        raise ValueError(f"piece {piece_id!r} is missing {exc}") from exc
    if not paths:
        raise ValueError(f"piece {piece_id!r} has no paths")

    try:
        ports, routes = _derive_ports_and_routes(paths, spec.get("port_names"), kinds)
    except ValueError as exc:
        raise ValueError(f"piece {piece_id!r}: {exc}") from exc
    # Two connectors at one point mate each other: a piece joined to itself (a
    # full-turn path, say) would pass as a loop of one.
    spots = {(port.pose.x, port.pose.y, port.pose.z) for port in ports}
    if len(spots) < len(ports):
        raise ValueError(f"piece {piece_id!r} has two connectors at one point")
    sealed = frozenset(sealed)
    bad_sealed = sorted(i for i in sealed if not 0 <= i < len(ports))
    if bad_sealed:
        raise ValueError(
            f"piece {piece_id!r} seals nonexistent port(s) {bad_sealed}; "
            f"it has ports 0..{len(ports) - 1}"
        )
    if len(sealed) >= len(ports):
        raise ValueError(f"piece {piece_id!r} seals every port; nothing could attach to it")
    unfit = (f"piece {piece_id!r} needs a finite width from {MIN_PIECE_WIDTH:g} to "
             f"{MAX_PIECE_WIDTH:g} mm and a finite, non-negative end overhang of at most "
             f"{MAX_PIECE_WIDTH:g} mm")
    try:  # the exact reader refuses booleans, text Fraction would crawl over, inf, nan
        width = float(_number(spec.get("width", 40.0)))
        overhang = float(_number(spec.get("end_overhang", 0.0)))
    except ValueError as exc:
        raise ValueError(unfit) from exc
    if not (MIN_PIECE_WIDTH <= width <= MAX_PIECE_WIDTH and 0 <= overhang <= MAX_PIECE_WIDTH):
        raise ValueError(unfit)

    return PieceType(
        id=piece_id,
        name=spec.get("name", piece_id),
        category=spec.get("category", "track"),
        paths=paths,
        ports=ports,
        routes=routes,
        width=width,
        end_overhang=overhang,
        sealed=sealed,
        underpass=spec.get("underpass", False),
        part_numbers=tuple(spec.get("part_numbers", ())),
        notes=spec.get("notes", ""),
        provisional=spec.get("provisional", False),
    )


def parse_pieces(specs: Iterable[dict[str, Any]]) -> dict[str, PieceType]:
    """Parse many piece specs into an id-keyed mapping."""
    pieces: dict[str, PieceType] = {}
    for spec in specs:
        piece = parse_piece(spec)
        if piece.id in pieces:
            raise ValueError(f"duplicate piece id {piece.id!r}")
        pieces[piece.id] = piece
    return pieces
