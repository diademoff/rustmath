//! Independent verification engine.
//!
//! `verify` derives its own domain guards and proves every M1 obligation with
//! exact arithmetic. It never imports `rules` or `engine`.

mod diagnostics;
mod domain_check;
mod eval;
mod obligations;
mod solution;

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
        AlternativeSolution, Answer, BaseSet, Completeness, Confidence, Domain, Expr, MethodId,
        Obligation, Root, RuleId, Solution, Step,
    };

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
