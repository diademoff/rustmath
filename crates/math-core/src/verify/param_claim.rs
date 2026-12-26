//! Bind a parameter query to its input, target and complete exact answer.
//! Each verifier supplies its own projection and evaluator. No claim contributes
//! roots or samples to the computation of the expected set.

use super::obligations::VerificationContext;
use super::{exact_eval::constant_expr_value, interval_roots::sorted_critical};
use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Confidence, Domain, Endpoint, Obligation, Root, Step,
    StepKind, SymbolId, VerifyFailure,
};
use crate::canon::interval::real_set::{Bound as Edge, RealSet};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use core::cmp::Ordering;

pub(super) fn query_frame(
    ctx: &VerificationContext<'_>,
    step: &Step,
    param: &SymbolId,
    rule: &str,
) -> bool {
    let visible = ctx.original_problem.free_symbols().contains(param);
    let targets = if visible {
        core::slice::from_ref(param)
    } else {
        &[]
    };
    ctx.target_vars == targets
        && *ctx.active_domain == Domain::real()
        && step.rule.as_str() == rule
        && step.kind == StepKind::Conclusion
        && step.confidence == Confidence::Proved
        && step.before == *ctx.original_problem
        && step.after == step.before
        && step.detail.is_none()
        && step.args.is_empty()
        && step.substeps.is_empty()
}

pub(super) struct Grid<'a> {
    pub(super) cuts: &'a [QuadSurd],
    pub(super) samples: &'a [QuadSurd],
    pub(super) integer: bool,
}

impl Grid<'_> {
    fn expected(
        &self,
        mut holds: impl FnMut(&QuadSurd) -> Option<bool>,
    ) -> Option<RealSet<QuadSurd>> {
        let open = self
            .samples
            .iter()
            .map(&mut holds)
            .collect::<Option<Vec<_>>>()?;
        let points = self.cuts.iter().map(holds).collect::<Option<Vec<_>>>()?;
        let set = RealSet::from_cells(self.cuts, &points, &open)?;
        if !self.integer {
            return Some(set);
        }
        let ivs = set
            .int_members(64)?
            .into_iter()
            .flat_map(|k| RealSet::point(QuadSurd::from_rat(&Rat::from_i64(k))).ivs)
            .collect();
        Some(RealSet { ivs })
    }

    pub(super) fn verify(
        &self,
        ctx: &VerificationContext<'_>,
        step: &Step,
        param: &SymbolId,
        rule: &str,
        holds: impl FnMut(&QuadSurd) -> Option<bool>,
    ) -> Result<Confidence, VerifyFailure> {
        if !query_frame(ctx, step, param, rule) {
            return Err(VerifyFailure::InvalidConclusion);
        }
        let set = self
            .expected(holds)
            .ok_or(VerifyFailure::IntervalSignMismatch)?;
        if ctx
            .answer
            .is_some_and(|a| agrees(a, &step.obligation, param, &set))
        {
            return Ok(Confidence::Proved);
        }
        Err(match step.obligation {
            Obligation::NoSolutionProof => VerifyFailure::NoSolutionUnproved,
            Obligation::DomainFilter { .. } => VerifyFailure::InvalidConclusion,
            _ => VerifyFailure::IntervalSignMismatch,
        })
    }
}

fn agrees(answer: &Answer, ob: &Obligation, param: &SymbolId, set: &RealSet<QuadSurd>) -> bool {
    match (answer, ob) {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        ) => set.is_empty(),
        (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::DomainFilter { discarded },
        ) => discarded.is_empty() && roots_match(roots, set) == Some(true),
        (Answer::IntervalSet { var, intervals }, Obligation::IntervalSignProof) => {
            var == param
                && !set.is_empty()
                && intervals.len() == set.ivs.len()
                && intervals.iter().zip(&set.ivs).all(|(claim, exact)| {
                    bound_matches(claim.lower(), &exact.lo)
                        && bound_matches(claim.upper(), &exact.hi)
                })
        }
        _ => false,
    }
}

fn roots_match(roots: &[Root], set: &RealSet<QuadSurd>) -> Option<bool> {
    if roots.is_empty() || roots.len() != set.ivs.len() {
        return Some(false);
    }
    let mut values = Vec::new();
    for root in roots {
        if root.multiplicity != 1 || !root.expr.free_symbols().is_empty() {
            return Some(false);
        }
        values.push(constant_expr_value(&root.expr)?);
    }
    let sorted = sorted_critical(values)?;
    Some(sorted.len() == set.ivs.len() && sorted.iter().zip(&set.ivs).all(|(p, iv)| {
        [&iv.lo, &iv.hi].into_iter().all(|edge| {
            matches!(edge, Edge::Finite { val, incl: true } if val.cmp_real(p) == Ok(Ordering::Equal))
        })
    }))
}

fn bound_matches(bound: &Bound, exact: &Edge<QuadSurd>) -> bool {
    match (bound.endpoint(), exact) {
        (Endpoint::NegInf, Edge::NegInf) | (Endpoint::PosInf, Edge::PosInf) => {
            !bound.is_inclusive()
        }
        (Endpoint::Finite(expr), Edge::Finite { val, incl }) => {
            bound.is_inclusive() == *incl
                && expr.free_symbols().is_empty()
                && constant_expr_value(expr).is_some_and(|p| p.cmp_real(val) == Ok(Ordering::Equal))
        }
        _ => false,
    }
}
