//! Sign-chart cell and interval-structure helpers for symbolic inequalities.

use std::collections::BTreeMap;

use crate::ast::{Bound, Domain, Endpoint, Interval, RelOp};
use crate::poly::multivar::MultiPoly;

use super::sym_surd::{
    self, Sign, SymQuadSurd, coeff, discriminant, holds, negate, residual_at, sign_of,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Side {
    Below,
    Above,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Expected {
    Empty,
    All,
    Point,
    Ray { side: Side, inclusive: bool },
    TwoRays { inclusive: bool },
    ThreeOpen,
    Segment { inclusive: bool },
}

pub(super) fn expected_cells(
    op: RelOp,
    coeffs: &BTreeMap<u32, MultiPoly>,
    domain: &Domain,
) -> Option<Expected> {
    if op == RelOp::Eq {
        return None;
    }
    match *coeffs.keys().next_back().unwrap_or(&0) {
        0 => Some(if holds(op, sign_of(domain, &coeff(coeffs, 0))?) {
            Expected::All
        } else {
            Expected::Empty
        }),
        1 => linear_expected(op, sign_of(domain, &coeff(coeffs, 1))?),
        2 => quadratic_expected(op, coeffs, domain),
        _ => None,
    }
}

fn linear_expected(op: RelOp, sign: Sign) -> Option<Expected> {
    if !matches!(sign, Sign::Positive | Sign::Negative) {
        return None;
    }
    let below = holds(op, negate(sign));
    let above = holds(op, sign);
    let root = holds(op, Sign::Zero);
    Some(match (below, above, root) {
        (true, true, true) => Expected::All,
        (true, true, false) => two_rays(false),
        (true, false, true) => ray(Side::Below, true),
        (true, false, false) => ray(Side::Below, false),
        (false, true, true) => ray(Side::Above, true),
        (false, true, false) => ray(Side::Above, false),
        _ => Expected::Empty,
    })
}

fn ray(side: Side, inclusive: bool) -> Expected {
    Expected::Ray { side, inclusive }
}

fn two_rays(inclusive: bool) -> Expected {
    Expected::TwoRays { inclusive }
}

fn segment(inclusive: bool) -> Expected {
    Expected::Segment { inclusive }
}

pub(super) fn quadratic_expected(
    op: RelOp,
    coeffs: &BTreeMap<u32, MultiPoly>,
    domain: &Domain,
) -> Option<Expected> {
    let a = coeff(coeffs, 2);
    let sign = sign_of(domain, &a)?;
    if !matches!(sign, Sign::Positive | Sign::Negative) {
        return None;
    }
    let disc = discriminant(&a, &coeff(coeffs, 1), &coeff(coeffs, 0)).ok()?;
    Some(match sign_of(domain, &disc)? {
        Sign::Negative => {
            if holds(op, sign) {
                Expected::All
            } else {
                Expected::Empty
            }
        }
        Sign::Zero => match (holds(op, sign), holds(op, Sign::Zero)) {
            (true, true) => Expected::All,
            (true, false) => two_rays(false),
            (false, true) => Expected::Point,
            (false, false) => Expected::Empty,
        },
        Sign::Positive => {
            let outer = holds(op, sign);
            let inner = holds(op, negate(sign));
            let at_root = holds(op, Sign::Zero);
            match (outer, inner, at_root) {
                (true, true, true) => Expected::All,
                (true, true, false) => Expected::ThreeOpen,
                (true, false, true) => two_rays(true),
                (true, false, false) => two_rays(false),
                (false, true, true) => segment(true),
                (false, true, false) => segment(false),
                (false, false, _) => Expected::Empty,
            }
        }
        _ => return None,
    })
}

pub(super) fn real_roots(coeffs: &BTreeMap<u32, MultiPoly>, domain: &Domain) -> Option<usize> {
    match *coeffs.keys().next_back().unwrap_or(&0) {
        0 => Some(0),
        1 => Some(1),
        2 => match sign_of(
            domain,
            &discriminant(&coeff(coeffs, 2), &coeff(coeffs, 1), &coeff(coeffs, 0)).ok()?,
        )? {
            Sign::Negative => Some(0),
            Sign::Zero => Some(1),
            Sign::Positive => Some(2),
            _ => None,
        },
        _ => None,
    }
}

#[derive(Clone, Debug)]
pub(super) struct ParsedInterval {
    pub(super) lower: Option<SymQuadSurd>,
    pub(super) upper: Option<SymQuadSurd>,
    pub(super) lower_incl: bool,
    pub(super) upper_incl: bool,
}

pub(super) fn parse_intervals(intervals: &[Interval]) -> Option<Vec<ParsedInterval>> {
    intervals
        .iter()
        .map(|interval| {
            Some(ParsedInterval {
                lower: parse_bound(interval.lower())?,
                upper: parse_bound(interval.upper())?,
                lower_incl: interval.lower().is_inclusive(),
                upper_incl: interval.upper().is_inclusive(),
            })
        })
        .collect()
}

fn parse_bound(bound: &Bound) -> Option<Option<SymQuadSurd>> {
    match bound.endpoint() {
        Endpoint::NegInf | Endpoint::PosInf => Some(None),
        Endpoint::Finite(expr) => Some(Some(sym_surd::sym_expr(expr)?)),
    }
}

pub(super) fn check_endpoints(
    parsed: &[ParsedInterval],
    coeffs: &BTreeMap<u32, MultiPoly>,
    zeros: &[MultiPoly],
    roots: usize,
) -> Option<()> {
    let mut finite = Vec::new();
    for interval in parsed {
        for value in [&interval.lower, &interval.upper].into_iter().flatten() {
            let residual = residual_at(coeffs, value).ok()?;
            if !residual.is_zero_mod(zeros).unwrap_or(false) {
                return None;
            }
            finite.push(value.clone());
        }
    }
    if roots > 0 && distinct(&finite) != roots {
        return None;
    }
    Some(())
}

fn distinct(values: &[SymQuadSurd]) -> usize {
    let mut unique: Vec<&SymQuadSurd> = Vec::new();
    for value in values {
        if !unique.contains(&value) {
            unique.push(value);
        }
    }
    unique.len()
}

pub(super) fn structure_ok(parsed: &[ParsedInterval], expected: &Expected) -> bool {
    match expected {
        Expected::All => {
            parsed.len() == 1 && parsed[0].lower.is_none() && parsed[0].upper.is_none()
        }
        Expected::Point => parsed.len() == 1 && point_ok(&parsed[0]),
        Expected::Ray { side, inclusive } => {
            parsed.len() == 1 && ray_ok(&parsed[0], *side, *inclusive)
        }
        Expected::TwoRays { inclusive } => parsed.len() == 2 && two_rays_ok(parsed, *inclusive),
        Expected::ThreeOpen => parsed.len() == 3 && three_open_ok(parsed),
        Expected::Segment { inclusive } => parsed.len() == 1 && segment_ok(&parsed[0], *inclusive),
        Expected::Empty => false,
    }
}

fn point_ok(interval: &ParsedInterval) -> bool {
    interval.lower.is_some()
        && interval.upper.is_some()
        && interval.lower_incl
        && interval.upper_incl
        && interval.lower == interval.upper
}

fn segment_ok(interval: &ParsedInterval, inclusive: bool) -> bool {
    interval.lower.is_some()
        && interval.upper.is_some()
        && interval.lower_incl == inclusive
        && interval.upper_incl == inclusive
        && (inclusive || interval.lower != interval.upper)
}

fn two_rays_ok(parsed: &[ParsedInterval], inclusive: bool) -> bool {
    let (first, second) = (&parsed[0], &parsed[1]);
    (ray_ok(first, Side::Below, inclusive) && ray_ok(second, Side::Above, inclusive))
        || (ray_ok(first, Side::Above, inclusive) && ray_ok(second, Side::Below, inclusive))
}

fn three_open_ok(parsed: &[ParsedInterval]) -> bool {
    let (first, middle, last) = (&parsed[0], &parsed[1], &parsed[2]);
    first.lower.is_none()
        && first.upper.is_some()
        && !first.upper_incl
        && middle.lower.is_some()
        && middle.upper.is_some()
        && !middle.lower_incl
        && !middle.upper_incl
        && last.lower.is_some()
        && last.upper.is_none()
        && !last.lower_incl
        && first.upper == middle.lower
        && middle.lower != middle.upper
        && middle.upper == last.lower
}

fn ray_ok(interval: &ParsedInterval, side: Side, inclusive: bool) -> bool {
    match side {
        Side::Below => {
            interval.lower.is_none() && interval.upper.is_some() && interval.upper_incl == inclusive
        }
        Side::Above => {
            interval.lower.is_some() && interval.upper.is_none() && interval.lower_incl == inclusive
        }
    }
}
