//! Independent verification engine using only exact arithmetic.
mod branch_ineq;
mod branch_ineq_helpers;
mod calc_verify;
mod comb_verify;
mod complex_verify;
mod complex_verify_core;
mod complex_verify_polar;
mod diagnostics;
mod diff;
mod diff_outer;
mod domain_check;
mod domain_check_m3;
mod domain_filter;
mod domain_filter_sym;
mod eval;
mod exact_eval;
mod exact_eval_reduce;
mod filter_cert;
mod ineq_shapes;
mod ineq_verify;
mod interval_roots;
mod interval_scan;
mod limit_infinity;
mod matrix_verify;
mod matrix_verify_core;
mod matrix_verify_eigen;
mod matrix_verify_vector;
mod numeric_eval;
mod numeric_interval;
mod numeric_scan;
mod obligations;
mod param_partition;
mod param_verify;
mod rational_eval;
mod root_check;
mod solution;
mod solution_sym;
mod sturm;
mod sym_surd;
mod sym_surd_check;
mod system_verify;
mod trig_equiv;
mod trig_equiv_angles;
pub use diagnostics::dump_failure;
pub use obligations::{VerificationContext, verify_step};
pub use solution::verify;
pub(crate) use sturm::real_root_count as sturm_real_root_count;
/// Shared context extraction for the M3 calculus obligation checkers.
pub(crate) mod calc_support {
    use super::obligations::VerificationContext;
    use crate::ast::{Answer, DivergenceKind, Expr, LimitDir, Step, SymbolId};
    pub(crate) type Ctx<'a> = VerificationContext<'a>;
    pub(crate) fn derivative_parts(ctx: &Ctx<'_>, step: &Step) -> Option<(Expr, SymbolId, u8)> {
        let node = if matches!(step.before, Expr::Deriv { .. })
            || !matches!(ctx.original_problem, Expr::Deriv { .. })
        {
            &step.before
        } else {
            ctx.original_problem
        };
        match node {
            Expr::Deriv { body, var, order } => Some((
                body.as_ref().clone(),
                resolve_var(var.as_ref(), body, ctx)?,
                *order,
            )),
            other => Some((other.clone(), resolve_var(None, other, ctx)?, 1)),
        }
    }
    pub(crate) fn resolve_var(
        explicit: Option<&SymbolId>,
        body: &Expr,
        ctx: &Ctx<'_>,
    ) -> Option<SymbolId> {
        explicit
            .cloned()
            .or_else(|| ctx.target_var.cloned())
            .or_else(|| {
                let mut symbols = body.free_symbols();
                (symbols.len() == 1).then(|| symbols.pop_first()).flatten()
            })
    }
    pub(crate) fn integrand_parts(ctx: &Ctx<'_>, step: &Step) -> Option<(Expr, SymbolId)> {
        let expr = match ctx.original_problem {
            Expr::Integral { bounds: None, .. } => ctx.original_problem,
            _ => match &step.before {
                Expr::Integral { bounds: None, .. } => &step.before,
                other => other,
            },
        };
        match expr {
            Expr::Integral { body, var, .. } => {
                Some((body.as_ref().clone(), resolve_var(var.as_ref(), body, ctx)?))
            }
            other => Some((other.clone(), resolve_var(None, other, ctx)?)),
        }
    }
    pub(crate) fn witness_antiderivative(step: &Step) -> Option<Expr> {
        step.args.first().cloned()
    }
    pub(crate) struct LimitParts {
        pub(crate) body: Expr,
        pub(crate) var: SymbolId,
        pub(crate) point: Expr,
        pub(crate) dir: LimitDir,
    }
    pub(crate) fn limit_parts(ctx: &Ctx<'_>, step: &Step) -> Option<LimitParts> {
        let expr = if matches!(ctx.original_problem, Expr::Limit { .. }) {
            ctx.original_problem
        } else if matches!(step.before, Expr::Limit { .. }) {
            &step.before
        } else {
            return None;
        };
        let Expr::Limit {
            body,
            var,
            point,
            dir,
        } = expr
        else {
            return None;
        };
        Some(LimitParts {
            body: body.as_ref().clone(),
            var: resolve_var(var.as_ref(), body, ctx)?,
            point: point.as_ref().clone(),
            dir: *dir,
        })
    }
    pub(crate) struct IntegralParts {
        pub(crate) body: Expr,
        pub(crate) var: SymbolId,
        pub(crate) lower: Expr,
        pub(crate) upper: Expr,
    }
    pub(crate) fn integral_parts(ctx: &Ctx<'_>, step: &Step) -> Option<IntegralParts> {
        let expr = match ctx.original_problem {
            Expr::Integral {
                bounds: Some(_), ..
            } => ctx.original_problem,
            _ => match &step.before {
                Expr::Integral {
                    bounds: Some(_), ..
                } => &step.before,
                _ => return None,
            },
        };
        let Expr::Integral {
            body,
            var,
            bounds: Some((lower, upper)),
        } = expr
        else {
            return None;
        };
        Some(IntegralParts {
            body: body.as_ref().clone(),
            var: resolve_var(var.as_ref(), body, ctx)?,
            lower: lower.as_ref().clone(),
            upper: upper.as_ref().clone(),
        })
    }
    pub(crate) enum IntegralClaim {
        Value(Expr),
        Diverges(DivergenceKind),
    }
    pub(crate) fn integral_claim(ctx: &Ctx<'_>, step: &Step) -> Option<IntegralClaim> {
        match ctx.answer {
            Some(Answer::Diverges { kind }) => Some(IntegralClaim::Diverges(*kind)),
            _ => Some(IntegralClaim::Value(step.after.clone())),
        }
    }
}
/// Construction helpers for external test crates.
///
/// The normative output structs are `#[non_exhaustive]`, so integration tests
/// cannot build them with struct literals. These helpers keep that glue inside
/// the defining crate without exposing solving or rewriting logic.
#[doc(hidden)]
pub mod fixtures {
    use crate::ast::{
        AlternativeSolution, Answer, BaseSet, Completeness, Confidence, DivergenceKind, Domain,
        Expr, Interval, MethodId, Obligation, Root, RuleId, Solution, Step, SymbolId, Unsupported,
    };
    use crate::num::Rat;
    use crate::poly::unipoly::UniPoly;
    use std::collections::BTreeMap;

    pub use super::complex_verify::fixtures::complex_form;
    pub use super::matrix_verify_eigen::fixtures::{eigen_pair, eigen_result};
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
    /// Builds an antiderivative answer.
    #[must_use]
    pub fn antiderivative(expr: Expr, var: &str, constant: &str) -> Answer {
        Answer::Antiderivative {
            expr,
            var: SymbolId::new(var),
            constant: SymbolId::new(constant),
        }
    }
    /// Builds a divergence answer.
    #[must_use]
    pub fn diverges(kind: DivergenceKind) -> Answer {
        Answer::Diverges { kind }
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
    /// Differentiates once with the independent differencer.
    pub fn verify_diff(expr: &Expr, var: &str) -> Result<Expr, Unsupported> {
        super::diff::differentiate(expr, &SymbolId::new(var))
    }
    /// Differentiates `order` times with the independent differencer.
    pub fn verify_diff_n(expr: &Expr, var: &str, order: u8) -> Result<Expr, Unsupported> {
        super::diff::differentiate_n(expr, &SymbolId::new(var), order)
    }
    /// Checks a trig/hyperbolic identity with the independent checker.
    pub fn verify_trig_equiv(left: &Expr, right: &Expr) -> bool {
        super::trig_equiv::equivalent(left, right)
    }
    /// Evaluates an expression over the reals with the deterministic evaluator.
    pub fn verify_eval_real(expr: &Expr, env: &BTreeMap<SymbolId, f64>) -> Option<f64> {
        super::numeric_eval::eval_real(expr, env)
    }
    /// Checks the deterministic interior-discontinuity scanner.
    pub fn verify_interior_discontinuity(integrand: &Expr, var: &str, a: f64, b: f64) -> bool {
        super::numeric_interval::has_interior_discontinuity(integrand, &SymbolId::new(var), a, b)
    }
}
