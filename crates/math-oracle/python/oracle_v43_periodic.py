"""Compare affine families by exact residues and integer turn coverage."""

from itertools import product
from math import gcd, prod

import sympy as s


class InvalidAnswer(Exception):
    """A malformed candidate is a disagreement, not a failed oracle run."""


def _principal_angle(angle):
    z, = angle.args
    other_sq = 1 - z**2
    if z.is_real is not True or not isinstance(other_sq, s.Rational) or other_sq <= 0:
        return angle
    if angle.func == s.asin:
        return s.atan(z / s.sqrt(other_sq))
    # acos takes values in [0, pi]; restore the quadrant lost by taking a tangent.
    if z.is_positive or z.is_negative:
        return s.atan(s.sqrt(other_sq) / z) + (s.pi if z.is_negative else 0)
    return angle


def _small_atan(angle):
    z, = angle.args
    if z.is_real and isinstance(z**2, s.Rational) and z**2 > 1:
        return s.sign(z) * s.pi / 2 - s.atan(1 / z)
    return angle


def canonical_angle(angle):
    angle = angle.replace(lambda t: t.func in (s.asin, s.acos), _principal_angle)
    angle = angle.replace(lambda t: t.func == s.atan, _small_atan)
    shift = angle.coeff(s.pi) * s.pi
    pair = angle - shift
    if pair.is_Add and len(pair.args) == 2:
        (a, u), (b, v) = (term.as_coeff_Mul() for term in pair.args)
        if abs(a) == abs(b) and u.func == v.func == s.atan:
            x, y = u.args[0], v.args[0] if a == b else -v.args[0]
            if isinstance(x, s.Rational) and isinstance(y, s.Rational):
                # The sum lies in (-π,π); atan2 keeps the quadrant when xy >= 1.
                angle = shift + a * s.atan2(x + y, 1 - x*y)
    return angle.replace(lambda t: t.func == s.atan, _small_atan)


def residues(points, periods):
    return {tuple(s.Mod(canonical_angle(a), p) for a, p in zip(point, periods)) for point in points}


def _axis_classes(base, step, period, count):
    """A p/q stride gives q residues; each occurs once per p reference turns."""
    step = canonical_angle(step)
    ratio = s.cancel(step / period)
    if not isinstance(ratio, s.Rational) or ratio <= 0:
        raise InvalidAnswer(f"unsupported period: {step}")
    if ratio.q > count:
        raise InvalidAnswer("more distinct residues than solutions")
    if base.free_symbols or base.is_real is not True:
        raise InvalidAnswer("expected a real constant offset")
    base = canonical_angle(base)
    for j in range(int(ratio.q)):
        angle = base + j * step
        residue = s.Mod(angle, period)
        stride = int(ratio.p)
        turns = s.cancel((angle - residue) / period) if stride != 1 else s.S.Zero
        if not isinstance(turns, s.Integer):
            raise InvalidAnswer("unresolved turn offset")
        yield residue, (int(turns) % stride, stride)


def _relative_grid(row, cell):
    """Strides inside a cell; two offsets intersect iff they agree modulo the gcd."""
    grid = []
    for (a, n), (b, width) in zip(row, cell):
        divisor = gcd(n, width)
        if (a - b) % divisor:
            return None
        grid.append(n // divisor)
    return tuple(grid)


def _covers_turns(classes):
    """Split only unresolved congruence classes, never the whole common period."""
    if not classes:
        return False
    pending = [((0, 1),) * len(next(iter(classes)))]
    for _ in range(2048):
        if not pending:
            return True
        cell = pending.pop()
        grids = [grid for row in classes if (grid := _relative_grid(row, cell))]
        if not grids:
            return False
        grid = min(grids, key=lambda g: (prod(g), g))
        # Even the densest family covers only 1/prod(grid) of this cell.
        if prod(grid) > len(grids):
            return False
        if prod(grid) == 1:
            continue
        n = max(grid)
        axis = grid.index(n)
        a, width = cell[axis]
        for i in range(n):
            child = (a + i * width, n * width)
            pending.append(cell[:axis] + (child,) + cell[axis + 1:])
    if pending:
        raise InvalidAnswer("turn coverage exceeds 2048 subdivisions for one residue")
    return True


def periodic(expected, periods, families):
    coverage = {point: set() for point in residues(expected, periods)}
    for base, strides in families:
        axes = [_axis_classes(a, d, p, len(coverage)) for a, d, p in zip(base, strides, periods)]
        for cell in product(*axes):
            point, offsets = zip(*cell)
            if point not in coverage:
                return f"unexpected residue {point}"
            coverage[point].add(offsets)
    for point, classes in coverage.items():
        if not _covers_turns(classes):
            return f"missing turns of {point}"
    return ""
