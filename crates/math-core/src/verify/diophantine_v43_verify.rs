//! Independent TCB verifier for Diophantine equations/systems, finite conditional
//! sums (`sum_cond`), and extended exact real comparisons (`compare_real`).
//!
//! Zero engine, canonicalizer, or polynomial-factorization imports.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, Completeness, Confidence, Expr, Obligation, Step, SymbolId, VerifyFailure,
};
use crate::num::Rat;

use super::obligations::VerificationContext;

#[path = "diophantine_v43_verify_alg.rs"]
mod alg;
#[path = "diophantine_v43_verify_box.rs"]
mod box_v;
#[path = "diophantine_v43_verify_compare.rs"]
mod compare;
#[path = "diophantine_v43_verify_cubic.rs"]
mod cubic;
#[path = "diophantine_v43_verify_elim.rs"]
mod elim;
#[path = "diophantine_v43_verify_ellipsoid.rs"]
mod ellipsoid;
#[path = "diophantine_v43_verify_parse.rs"]
mod parse;
#[path = "diophantine_v43_verify_polytope.rs"]
mod polytope;
#[path = "diophantine_v43_verify_sum.rs"]
mod sum;
#[path = "diophantine_v43_verify_sum_range.rs"]
mod sum_range;

/// Verifies extended `compare_real`, `sum_cond`, or Diophantine system conclusions.
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    match &step.obligation {
        Obligation::NumberTheoryCheck => {
            if let Some(res) = compare::check_compare_ext(ctx, step) {
                return Some(res);
            }
            if let Some(res) = sum::check_sum_cond(ctx, step) {
                return Some(res);
            }
            None
        }
        Obligation::NonlinearSystemProof => check_dioph_system(ctx),
        _ => None,
    }
}

fn check_dioph_system(ctx: &VerificationContext<'_>) -> Option<Result<Confidence, VerifyFailure>> {
    let prob = parse::parse_dioph_problem(ctx.original_problem)?;
    let Some(expected) = recompute_dioph_solutions(&prob) else {
        return Some(Err(VerifyFailure::NonlinearTupleMismatch));
    };
    Some(verify_claimed_tuples(&prob, ctx.answer, expected))
}

fn recompute_dioph_solutions(prob: &parse::DiophProblem) -> Option<Vec<BTreeMap<SymbolId, Rat>>> {
    if let Some(res) = cubic::verify_cubic_squeeze(prob) {
        return Some(res);
    }
    if let Some(res) = alg::verify_bilinear_or_factor(prob) {
        return Some(res);
    }
    if let Some(res) = box_v::verify_explicit_box_with_derived(prob) {
        return Some(res);
    }
    if let Some(res) = box_v::verify_1d_radical_box(prob) {
        return Some(res);
    }
    if let Some(res) = ellipsoid::verify_ellipsoid_box(prob) {
        return Some(res);
    }
    if let Some(res) = ellipsoid::verify_1int_1real_ellipse(prob) {
        return Some(res);
    }
    if let Some(res) = elim::verify_2d_elimination_box(prob) {
        return Some(res);
    }
    polytope::verify_2d_radical_polytope(prob)
}

fn verify_claimed_tuples(
    prob: &parse::DiophProblem,
    answer: Option<&Answer>,
    mut expected: Vec<BTreeMap<SymbolId, Rat>>,
) -> Result<Confidence, VerifyFailure> {
    sort_dedup_rat_tuples(&prob.vars, &mut expected);
    match answer {
        Some(Answer::NoSolution { .. }) => {
            if expected.is_empty() {
                Ok(Confidence::Proved)
            } else {
                Err(VerifyFailure::NoSolutionUnproved)
            }
        }
        Some(Answer::SolutionTuples {
            vars,
            tuples,
            completeness: Completeness::Complete,
        }) => {
            if vars != &prob.vars || tuples.is_empty() {
                return Err(VerifyFailure::NonlinearTupleMismatch);
            }
            let mut claimed = Vec::with_capacity(tuples.len());
            for tuple in tuples {
                let Some(rm) = parse_claimed_tuple(&prob.vars, tuple) else {
                    return Err(VerifyFailure::NonlinearTupleMismatch);
                };
                if !parse::assignment_satisfies(prob, &rm) {
                    return Err(VerifyFailure::NonlinearTupleMismatch);
                }
                claimed.push(rm);
            }
            let raw_len = claimed.len();
            sort_dedup_rat_tuples(&prob.vars, &mut claimed);
            if claimed.len() != raw_len || claimed != expected {
                return Err(VerifyFailure::NonlinearTupleMismatch);
            }
            Ok(Confidence::Proved)
        }
        _ => Err(VerifyFailure::NonlinearTupleMismatch),
    }
}

fn parse_claimed_tuple(
    vars: &[SymbolId],
    tuple: &BTreeMap<SymbolId, Expr>,
) -> Option<BTreeMap<SymbolId, Rat>> {
    if tuple.len() != vars.len() {
        return None;
    }
    let mut out = BTreeMap::new();
    for v in vars {
        let e = tuple.get(v)?;
        let r = parse::const_rat(e)?;
        out.insert(v.clone(), r);
    }
    Some(out)
}

fn sort_dedup_rat_tuples(vars: &[SymbolId], tuples: &mut Vec<BTreeMap<SymbolId, Rat>>) {
    tuples.sort_by(|a, b| {
        for v in vars {
            let ord = a.get(v).cmp(&b.get(v));
            if ord != core::cmp::Ordering::Equal {
                return ord;
            }
        }
        core::cmp::Ordering::Equal
    });
    tuples.dedup();
}
