"""Compare affine families by exact residues and integer turn coverage."""

from collections import Counter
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


def _small_atan(angle):
    z, = angle.args
    if z.is_real and isinstance(z**2, s.Rational) and z**2 > 1:
        return s.sign(z) * s.pi / 2 - s.atan(1 / z)
    return angle


def canonical_angle(angle):
    angle = angle.replace(lambda t: t.func in (s.asin, s.acos), _principal_angle)
    if angle.is_Add and len(angle.args) == 2:
        (a, u), (b, v) = (term.as_coeff_Mul() for term in angle.args)
        if a == b and u.func == v.func == s.atan:
            x, y = u.args[0], v.args[0]
            if isinstance(x, s.Rational) and isinstance(y, s.Rational):
                # The sum lies in (-π,π); atan2 keeps the quadrant when xy >= 1.
                angle = a * s.atan2(x + y, 1 - x*y)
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


def _covers_turns(classes):
    """Check all lifts of one residue without expanding unrelated solution families."""
    if not classes:
        return False
    # Distinct offsets on a fixed grid partition all turns once the grid is full.
    grids = Counter(tuple(n for _, n in row) for row in classes)
    if any(count == prod(grid) for grid, count in grids.items()):
        return True
    # A subset can prove full coverage even when redundant strides exceed the budget.
    widths = (1,) * len(next(iter(grids)))
    for grid in sorted(grids, key=lambda g: (prod(g), g)):
        expanded = tuple(lcm(w, n) for w, n in zip(widths, grid))
        if prod(expanded) <= 1024:
            widths = expanded
    seen = set()
    skipped = False
    for row in classes:
        if any(width % n for (_, n), width in zip(row, widths)):
            skipped = True
            continue
        axes = [range(i, width, n) for (i, n), width in zip(row, widths)]
        seen.update(product(*axes))
    if len(seen) == prod(widths):
        return True
    if skipped:
        raise InvalidAnswer("turn coverage exceeds 1024 cells for one residue")
    return False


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
