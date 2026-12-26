"""Compare affine families by exact residues and integer turn coverage."""

from itertools import product
from math import lcm, prod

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


def _canonical(angle):
    return angle.replace(lambda term: term.func in (s.asin, s.acos), _principal_angle)


def residues(points, periods):
    return {tuple(s.Mod(_canonical(a), p) for a, p in zip(point, periods)) for point in points}


def _axis_classes(base, step, period, count):
    """A p/q stride gives q residues; each occurs once per p reference turns."""
    ratio = s.cancel(step / period)
    if not isinstance(ratio, s.Rational) or ratio <= 0:
        raise InvalidAnswer(f"unsupported period: {step}")
    if ratio.q > count:
        raise InvalidAnswer("more distinct residues than solutions")
    if base.free_symbols or base.is_real is not True:
        raise InvalidAnswer("expected a real constant offset")
    base = _canonical(base)
    for j in range(int(ratio.q)):
        angle = base + j * step
        residue = s.Mod(angle, period)
        stride = int(ratio.p)
        turns = s.cancel((angle - residue) / period) if stride != 1 else s.S.Zero
        if not isinstance(turns, s.Integer):
            raise InvalidAnswer("unresolved turn offset")
        yield residue, (int(turns) % stride, stride)


def _covers_turns(classes):
    """Check all lifts of one residue without expanding unrelated solution families."""
    if not classes:
        return False
    if any(all(n == 1 for _, n in row) for row in classes):
        return True
    widths = [lcm(*(n for _, n in axis)) for axis in zip(*classes)]
    if prod(widths) > 1024:
        raise InvalidAnswer("turn coverage exceeds 1024 cells for one residue")
    seen = set()
    for row in classes:
        axes = [range(i, width, n) for (i, n), width in zip(row, widths)]
        seen.update(product(*axes))
    return len(seen) == prod(widths)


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
