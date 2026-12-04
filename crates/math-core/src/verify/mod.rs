//! Independent verification engine using only exact arithmetic.
mod diagnostics;
mod domain_check;
mod domain_filter;
mod eval;
mod exact_eval;
mod filter_cert;
mod ineq_shapes;
mod ineq_verify;
mod interval_scan;
mod obligations;
mod param_verify;
mod rational_eval;
mod solution;
mod sturm;
mod sym_surd;
mod system_verify;
/// Symbolic cell checks shared with `param_verify`.
#[rustfmt::skip]
pub(crate) mod branch_ineq {
    use std::collections::BTreeMap;
    use crate::ast::{Domain, Endpoint, Expr, Interval, RelOp, SymbolId, VerifyFailure};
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
        Ray { side: Side, inclusive: bool },
        TwoRays { inclusive: bool },
        Segment { inclusive: bool },
    }
    #[rustfmt::skip]
    pub(crate) fn check(problem: &Expr, domain: &Domain, var: &SymbolId, intervals: &[Interval]) -> Option<VerifyFailure> {
        let fail = || Some(VerifyFailure::IntervalSignMismatch);
        let Some((op, coeffs)) = sym_surd::inequality_coeffs(problem, var) else { return fail() };
        let Some(expected) = expected_cells(op, &coeffs, domain) else { return fail() };
        if expected == Expected::Empty { return fail() }
        let Some(parsed) = parse_intervals(intervals) else { return fail() };
        let Some(roots) = real_roots(&coeffs, domain) else { return fail() };
        if check_endpoints(&parsed, &coeffs, &zero_constraints(domain), roots).is_none() { return fail() }
        structure_ok(&parsed, &expected).then_some(()).map_or(fail(), |()| None)
    }
    pub(crate) fn proves_empty(problem: &Expr, domain: &Domain, var: &SymbolId) -> Option<bool> {
        let (op, coeffs) = sym_surd::inequality_coeffs(problem, var)?;
        Some(expected_cells(op, &coeffs, domain)? == Expected::Empty)
    }
    fn expected_cells(op: RelOp, coeffs: &BTreeMap<u32, MultiPoly>, domain: &Domain) -> Option<Expected> {
        if op == RelOp::Eq { return None }
        match *coeffs.keys().next_back().unwrap_or(&0) {
            0 => Some(if holds(op, sign_of(domain, &coeff(coeffs, 0))?) { Expected::All } else { Expected::Empty }),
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
            (true, true, false) => Expected::TwoRays { inclusive: false },
            (true, false, true) => Expected::Ray { side: Side::Below, inclusive: true },
            (true, false, false) => Expected::Ray { side: Side::Below, inclusive: false },
            (false, true, true) => Expected::Ray { side: Side::Above, inclusive: true },
            (false, true, false) => Expected::Ray { side: Side::Above, inclusive: false },
            _ => Expected::Empty,
        })
    }
    fn quadratic_expected(op: RelOp, coeffs: &BTreeMap<u32, MultiPoly>, domain: &Domain) -> Option<Expected> {
        let a = coeff(coeffs, 2);
        let sign = sign_of(domain, &a)?;
        if !matches!(sign, Sign::Positive | Sign::Negative) {
            return None;
        }
        let disc = discriminant(&a, &coeff(coeffs, 1), &coeff(coeffs, 0));
        Some(match sign_of(domain, &disc)? {
            Sign::Negative => if holds(op, sign) { Expected::All } else { Expected::Empty },
            Sign::Zero => match (holds(op, sign), holds(op, Sign::Zero)) {
                (true, true) => Expected::All,
                (true, false) => Expected::TwoRays { inclusive: false },
                _ => Expected::Empty,
            },
            Sign::Positive => {
                let outer = holds(op, sign);
                let inner = holds(op, negate(sign));
                let inclusive = matches!(op, RelOp::Ge | RelOp::Le);
                match (outer, inner) {
                    (true, false) => Expected::TwoRays { inclusive },
                    (false, true) => Expected::Segment { inclusive },
                    _ => Expected::Empty,
                }
            }
            _ => return None,
        })
    }
    fn real_roots(coeffs: &BTreeMap<u32, MultiPoly>, domain: &Domain) -> Option<usize> {
        match *coeffs.keys().next_back().unwrap_or(&0) {
            0 => Some(0),
            1 => Some(1),
            2 => match sign_of(domain, &discriminant(&coeff(coeffs, 2), &coeff(coeffs, 1), &coeff(coeffs, 0)))? {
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
    fn parse_bound(bound: &crate::ast::Bound) -> Option<Option<SymQuadSurd>> {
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
            Expected::All => parsed.len() == 1 && parsed[0].lower.is_none() && parsed[0].upper.is_none(),
            Expected::Ray { side, inclusive } => parsed.len() == 1 && ray_ok(&parsed[0], *side, *inclusive),
            Expected::TwoRays { inclusive } => {
                parsed.len() == 2
                    && ((ray_ok(&parsed[0], Side::Below, *inclusive)
                        && ray_ok(&parsed[1], Side::Above, *inclusive))
                        || (ray_ok(&parsed[0], Side::Above, *inclusive)
                            && ray_ok(&parsed[1], Side::Below, *inclusive)))
            }
            Expected::Segment { inclusive } => {
                parsed.len() == 1
                    && parsed[0].lower.is_some()
                    && parsed[0].lower_incl == *inclusive
                    && parsed[0].upper_incl == *inclusive
            }
            Expected::Empty => false,
        }
    }
    fn ray_ok(interval: &ParsedInterval, side: Side, inclusive: bool) -> bool {
        match side {
            Side::Below => interval.lower.is_none() && interval.upper.is_some() && interval.upper_incl == inclusive,
            Side::Above => interval.lower.is_some() && interval.upper.is_none() && interval.lower_incl == inclusive,
        }
    }
}
pub use diagnostics::dump_failure;
pub use obligations::{VerificationContext, verify_step};
pub use solution::verify;
/// Construction helpers for external test crates.
///
/// The normative output structs are `#[non_exhaustive]`, so integration tests
/// cannot build them with struct literals. These helpers keep that glue inside
/// the defining crate without exposing solving or rewriting logic.
#[doc(hidden)]
pub mod fixtures {
    use crate::ast::{
        AlternativeSolution, Answer, BaseSet, Completeness, Confidence, Domain, Expr, Interval,
        MethodId, Obligation, Root, RuleId, Solution, Step, SymbolId, Unsupported,
    };
    use crate::num::Rat;
    use crate::poly::unipoly::UniPoly;
    use std::collections::BTreeMap;
    /// Builds a flat conditional answer.
    #[must_use]
    pub fn conditional(branches: Vec<crate::ast::ConditionalBranch>) -> Answer {
        Answer::Conditional { branches }
    }
    /// Builds a complete linear-system answer.
    #[must_use]
    pub fn system_solution(
        assignments: BTreeMap<SymbolId, Expr>,
        free_vars: Vec<SymbolId>,
    ) -> Answer {
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness: Completeness::Complete,
        }
    }
    /// Builds a proved step.
    #[must_use]
    pub fn step(rule: &str, before: Expr, after: Expr, obligation: Obligation) -> Step {
        Step {
            rule: RuleId::new(rule),
            before,
            after,
            obligation,
            confidence: Confidence::Proved,
            args: Vec::new(),
        }
    }
    /// Builds one root.
    #[must_use]
    pub fn root(expr: Expr, multiplicity: u8) -> Root {
        Root { expr, multiplicity }
    }
    /// Builds a complete root-set answer.
    #[must_use]
    pub fn root_set(roots: Vec<Root>) -> Answer {
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }
    }
    /// Builds a sound-only root-set answer.
    #[must_use]
    pub fn root_set_sound(roots: Vec<Root>) -> Answer {
        Answer::RootSet {
            roots,
            completeness: Completeness::SoundOnly,
        }
    }
    /// Builds an expression answer.
    #[must_use]
    pub fn expression_answer(expr: Expr) -> Answer {
        Answer::Expr(expr)
    }
    /// Builds a no-solution answer.
    #[must_use]
    pub fn no_solution(base_set: BaseSet) -> Answer {
        Answer::NoSolution { base_set }
    }
    /// Builds an interval-set answer.
    #[must_use]
    pub fn interval_set(var: &str, intervals: Vec<Interval>) -> Answer {
        Answer::IntervalSet {
            var: SymbolId::new(var),
            intervals,
        }
    }
    /// Counts distinct real roots with the independent Sturm counter.
    pub fn sturm_real_root_count(poly: &UniPoly) -> Result<usize, Unsupported> {
        super::sturm::real_root_count(poly)
    }
    /// Counts distinct real roots in `(low, high)` with the Sturm counter.
    pub fn sturm_real_root_count_in(
        poly: &UniPoly,
        low: &Rat,
        high: &Rat,
    ) -> Result<usize, Unsupported> {
        super::sturm::real_root_count_in(poly, low, high)
    }
    /// Builds an identity answer.
    #[must_use]
    pub fn identity(domain: Domain) -> Answer {
        Answer::Identity(domain)
    }
    /// Builds a proved solution.
    #[must_use]
    pub fn solution(
        problem: Expr,
        method: MethodId,
        steps: Vec<Step>,
        answer: Answer,
        alternatives: Vec<AlternativeSolution>,
        domain: Domain,
    ) -> Solution {
        Solution {
            problem,
            method,
            target_vars: Vec::new(),
            steps,
            answer,
            alternatives,
            domain,
            confidence: Confidence::Proved,
        }
    }
    /// Builds a proved alternative solution.
    #[must_use]
    pub fn alternative(
        method: MethodId,
        steps: Vec<Step>,
        answer: Answer,
        domain: Domain,
    ) -> AlternativeSolution {
        AlternativeSolution {
            method,
            target_vars: Vec::new(),
            steps,
            answer,
            domain,
            confidence: Confidence::Proved,
        }
    }
}
