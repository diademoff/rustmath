//! Symbolic inequality cell checks shared with `param_verify`.
use crate::ast::{Domain, Expr, Interval, SymbolId, VerifyFailure};

use super::branch_ineq_helpers::{
    Expected, check_endpoints, expected_cells, parse_intervals, real_roots, structure_ok,
};
use super::sym_surd::{self, zero_constraints};

/// Checks an interval-set answer against the sign chart of `problem`.
pub(crate) fn check(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    intervals: &[Interval],
) -> Option<VerifyFailure> {
    let base = check_base(problem, domain, var, intervals);
    base.as_ref()?;
    super::param_v43_quad_verify::check_branch_interval(problem, domain, var, intervals)?;
    base
}

fn check_base(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    intervals: &[Interval],
) -> Option<VerifyFailure> {
    let Some((op, coeffs)) = sym_surd::inequality_coeffs(problem, var) else {
        return super::branch_ineq_abs::check(problem, domain, var, intervals);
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
    let base = match sym_surd::inequality_coeffs(problem, var) {
        Some((op, coeffs)) => expected_cells(op, &coeffs, domain).map(|e| e == Expected::Empty),
        None => super::branch_ineq_abs::proves_empty(problem, domain, var),
    };
    base.or_else(|| super::param_v43_quad_verify::proves_branch_empty(problem, domain, var))
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::ast::{Bound, RelOp};
    use crate::num::Rat;
    use crate::poly::multivar::MultiPoly;
    use std::collections::BTreeMap;

    use super::super::branch_ineq_helpers::{ParsedInterval, quadratic_expected};
    use super::sym_surd::SymQuadSurd;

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
