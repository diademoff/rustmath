//! Independent verification engine using only exact arithmetic.
mod branch_ineq;
mod branch_ineq_helpers;
mod diagnostics;
mod diff;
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
mod obligations;
mod param_partition;
mod param_verify;
mod rational_eval;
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
}
