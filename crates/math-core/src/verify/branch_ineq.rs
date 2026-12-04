//! Symbolic inequality cell checks shared with `param_verify`.
use std::collections::BTreeMap;

use crate::ast::{Bound, Domain, Endpoint, Expr, Interval, RelOp, SymbolId, VerifyFailure};
use crate::poly::multivar::MultiPoly;

use super::sym_surd::{
    self, Sign, SymQuadSurd, coeff, discriminant, holds, negate, residual_at, sign_of,
    zero_constraints,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    Below,
    Above,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Expected {
    Empty,
    All,
    Point,
    Ray { side: Side, inclusive: bool },
    TwoRays { inclusive: bool },
    ThreeOpen,
    Segment { inclusive: bool },
}

/// Checks an interval-set answer against the sign chart of `problem`.
pub(crate) fn check(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    intervals: &[Interval],
) -> Option<VerifyFailure> {
    let Some((op, coeffs)) = sym_surd::inequality_coeffs(problem, var) else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    let Some(expected) = expected_cells(op, &coeffs, domain) else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    if expected == Expected::Empty {
        return Some(VerifyFailure::IntervalSignMismatch);
    }
    let Some(parsed) = parse_intervals(intervals) else {
        return Some(VerifyFailure::IntervalSignMismatch);
    };
    // An `All` answer has no finite bound to anchor the root set.
    if expected != Expected::All {
        let Some(roots) = real_roots(&coeffs, domain) else {
            return Some(VerifyFailure::IntervalSignMismatch);
        };
        if check_endpoints(&parsed, &coeffs, &zero_constraints(domain), roots).is_none() {
            return Some(VerifyFailure::IntervalSignMismatch);
        }
    }
    structure_ok(&parsed, &expected)
        .then_some(())
        .map_or(Some(VerifyFailure::IntervalSignMismatch), |()| None)
}

/// Returns whether `problem` is unsatisfiable on `domain`.
pub(crate) fn proves_empty(problem: &Expr, domain: &Domain, var: &SymbolId) -> Option<bool> {
    let (op, coeffs) = sym_surd::inequality_coeffs(problem, var)?;
    Some(expected_cells(op, &coeffs, domain)? == Expected::Empty)
}

fn expected_cells(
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

fn quadratic_expected(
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

fn real_roots(coeffs: &BTreeMap<u32, MultiPoly>, domain: &Domain) -> Option<usize> {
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
struct ParsedInterval {
    lower: Option<SymQuadSurd>,
    upper: Option<SymQuadSurd>,
    lower_incl: bool,
    upper_incl: bool,
}

fn parse_intervals(intervals: &[Interval]) -> Option<Vec<ParsedInterval>> {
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

fn check_endpoints(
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

fn structure_ok(parsed: &[ParsedInterval], expected: &Expected) -> bool {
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

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::num::Rat;

    fn coeffs(a: i64, c: i64) -> BTreeMap<u32, MultiPoly> {
        BTreeMap::from([
            (2, MultiPoly::constant(Rat::from_i64(a))),
            (1, MultiPoly::zero()),
            (0, MultiPoly::constant(Rat::from_i64(c))),
        ])
    }

    fn problem(op: RelOp, a: i64, c: i64) -> (Expr, SymbolId) {
        let x = Expr::sym("x");
        let poly = Expr::add(vec![
            Expr::mul(vec![Expr::int(a), Expr::pow(x, Expr::int(2))]),
            Expr::int(c),
        ]);
        (Expr::rel(op, poly, Expr::int(0)), SymbolId::new("x"))
    }

    fn interval(lower: Bound, upper: Bound) -> Interval {
        Interval::new(lower, upper).expect("valid interval")
    }

    #[allow(clippy::too_many_lines)]
    fn table(lead: i64, disc: i8, op: RelOp) -> Expected {
        let positive = lead > 0;
        match (positive, disc, op) {
            (true, -1, RelOp::Neq | RelOp::Gt | RelOp::Ge) => Expected::All,
            (true, -1, RelOp::Lt | RelOp::Le) => Expected::Empty,
            (true, 0, RelOp::Neq | RelOp::Gt) => Expected::TwoRays { inclusive: false },
            (true, 0, RelOp::Lt) => Expected::Empty,
            (true, 0, RelOp::Le) => Expected::Point,
            (true, 0, RelOp::Ge) => Expected::All,
            (true, 1, RelOp::Neq) => Expected::ThreeOpen,
            (true, 1, RelOp::Lt) => Expected::Segment { inclusive: false },
            (true, 1, RelOp::Le) => Expected::Segment { inclusive: true },
            (true, 1, RelOp::Gt) => Expected::TwoRays { inclusive: false },
            (true, 1, RelOp::Ge) => Expected::TwoRays { inclusive: true },
            (false, -1, RelOp::Neq | RelOp::Lt | RelOp::Le) => Expected::All,
            (false, -1, RelOp::Gt | RelOp::Ge) => Expected::Empty,
            (false, 0, RelOp::Neq | RelOp::Lt) => Expected::TwoRays { inclusive: false },
            (false, 0, RelOp::Le) => Expected::All,
            (false, 0, RelOp::Gt) => Expected::Empty,
            (false, 0, RelOp::Ge) => Expected::Point,
            (false, 1, RelOp::Neq) => Expected::ThreeOpen,
            (false, 1, RelOp::Lt) => Expected::TwoRays { inclusive: false },
            (false, 1, RelOp::Le) => Expected::TwoRays { inclusive: true },
            (false, 1, RelOp::Gt) => Expected::Segment { inclusive: false },
            (false, 1, RelOp::Ge) => Expected::Segment { inclusive: true },
            _ => panic!("unhandled table row"),
        }
    }

    #[test]
    fn quadratic_expected_matches_full_table() {
        let ops = [RelOp::Neq, RelOp::Lt, RelOp::Le, RelOp::Gt, RelOp::Ge];
        for lead in [1_i64, -1] {
            for disc in [-1_i8, 0, 1] {
                let c = match disc {
                    -1 => lead,
                    0 => 0,
                    _ => -lead,
                };
                let domain = Domain::real();
                let coefficients = coeffs(lead, c);
                for op in ops {
                    let expected =
                        quadratic_expected(op, &coefficients, &domain).expect("known coefficients");
                    assert_eq!(
                        expected,
                        table(lead, disc, op),
                        "lead={lead} disc={disc} op={op:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn point_accepts_degenerate_interval_and_rejects_no_solution() {
        let (problem, var) = problem(RelOp::Le, 1, 0);
        let domain = Domain::real();
        let point = interval(Bound::closed(Expr::int(0)), Bound::closed(Expr::int(0)));
        assert!(check(&problem, &domain, &var, &[point]).is_none());
        assert_eq!(proves_empty(&problem, &domain, &var), Some(false));
        assert!(check(&problem, &domain, &var, &[]).is_some());
    }

    #[test]
    fn all_reals_accepts_zero_discriminant_ge() {
        let (problem, var) = problem(RelOp::Ge, 1, 0);
        let domain = Domain::real();
        assert!(check(&problem, &domain, &var, &[Interval::all_reals()]).is_none());
        assert_eq!(proves_empty(&problem, &domain, &var), Some(false));
    }

    #[test]
    fn three_open_accepts_neq_positive_discriminant() {
        let (problem, var) = problem(RelOp::Neq, 1, -1);
        let domain = Domain::real();
        let intervals = [
            interval(Bound::neg_inf(), Bound::open(Expr::int(-1))),
            interval(Bound::open(Expr::int(-1)), Bound::open(Expr::int(1))),
            interval(Bound::open(Expr::int(1)), Bound::pos_inf()),
        ];
        assert!(check(&problem, &domain, &var, &intervals).is_none());
        assert_eq!(proves_empty(&problem, &domain, &var), Some(false));
        assert!(check(&problem, &domain, &var, &[]).is_some());
    }

    #[test]
    fn segment_requires_finite_upper_bound() {
        let parsed = [ParsedInterval {
            lower: Some(SymQuadSurd::zero()),
            upper: None,
            lower_incl: false,
            upper_incl: false,
        }];
        assert!(!structure_ok(
            &parsed,
            &Expected::Segment { inclusive: false }
        ));
    }
}
