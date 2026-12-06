//! Independent verification of structured step detail and recursive sub-steps.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Confidence, Expr, RelOp, Step, StepDetail, StepReport, SymbolId, VerifyFailure};

use super::chain_equiv::chain_equiv;
use super::eval;
use super::obligations::{self, VerificationContext};
use super::tcb_gates;

mod calc;
mod cases;
mod domain;
mod roots;
mod sign_chart;
mod subproof;

pub(super) type DetailOutcome = (
    Option<Confidence>,
    Vec<VerifyFailure>,
    BTreeMap<SymbolId, Expr>,
);

pub(crate) fn verify_detail(
    ctx: &VerificationContext<'_>,
    step: &Step,
    depth: usize,
) -> DetailOutcome {
    let Some(detail) = step.detail.as_ref() else {
        return (None, Vec::new(), BTreeMap::new());
    };
    match detail {
        StepDetail::Calculations(lines) => calc::verify(ctx, step, lines),
        StepDetail::DomainGuards(items) => domain::verify(ctx, step, items),
        StepDetail::SubProof(proof) => subproof::verify(ctx, proof, depth),
        StepDetail::CaseSplit {
            kind,
            connector,
            items,
        } => cases::verify(ctx, step, kind, *connector, items, depth),
        StepDetail::RootChecks(checks) => roots::verify(ctx, step, checks),
        StepDetail::SignChart {
            var,
            points,
            intervals,
        } => sign_chart::verify(ctx, step, var, points, intervals),
    }
}

pub(crate) fn verify_substeps(
    ctx: &VerificationContext<'_>,
    step: &Step,
    depth: usize,
    extra_bindings: &BTreeMap<SymbolId, Expr>,
) -> (Option<Confidence>, Vec<StepReport>, Vec<VerifyFailure>) {
    if !tcb_gates::substep_depth_allowed(depth + 1) {
        return (
            None,
            Vec::new(),
            vec![VerifyFailure::BudgetExceeded("substep_depth")],
        );
    }
    let mut failures = chain_failures(step);
    let mut inherited = ctx.prior_bindings.clone();
    let reserved = reserved_symbols(ctx, step);
    for (sym, value) in extra_bindings {
        merge_binding(
            &reserved,
            &mut inherited,
            sym.clone(),
            value.clone(),
            &mut failures,
        );
    }
    let (reports, confidence) =
        verify_substep_list(ctx, step, depth, inherited, &reserved, &mut failures);
    (confidence, reports, failures)
}

fn chain_failures(step: &Step) -> Vec<VerifyFailure> {
    let subs = &step.substeps;
    if subs.is_empty() {
        return Vec::new();
    }
    let mut failures = Vec::new();
    if !chain_equiv(&subs[0].before, &step.before) {
        failures.push(VerifyFailure::StepChainBroken { index: 0 });
    }
    let last = subs.len() - 1;
    if !chain_equiv(&subs[last].after, &step.after) {
        failures.push(VerifyFailure::StepChainBroken { index: last });
    }
    for (index, pair) in subs.windows(2).enumerate() {
        if !chain_equiv(&pair[0].after, &pair[1].before) {
            failures.push(VerifyFailure::StepChainBroken { index: index + 1 });
        }
    }
    failures
}

fn merge_binding(
    reserved: &BTreeSet<SymbolId>,
    inherited: &mut BTreeMap<SymbolId, Expr>,
    sym: SymbolId,
    value: Expr,
    failures: &mut Vec<VerifyFailure>,
) {
    if reserved.contains(&sym) {
        failures.push(VerifyFailure::InvalidStepDetail(
            "substep_binding_collision",
        ));
    } else if let Some(old) = inherited.get(&sym) {
        if !eval::equivalent(old, &value) {
            failures.push(VerifyFailure::InvalidStepDetail("conflicting_rebinding"));
        }
    } else {
        inherited.insert(sym, value);
    }
}

fn verify_substep_list(
    ctx: &VerificationContext<'_>,
    step: &Step,
    depth: usize,
    mut inherited: BTreeMap<SymbolId, Expr>,
    reserved: &BTreeSet<SymbolId>,
    failures: &mut Vec<VerifyFailure>,
) -> (Vec<StepReport>, Option<Confidence>) {
    let mut reports = Vec::with_capacity(step.substeps.len());
    let mut confidence = Some(Confidence::Proved);
    for (index, sub) in step.substeps.iter().enumerate() {
        let child = child_context(ctx, inherited.clone());
        let (report, produced) = obligations::verify_step_full(&child, sub, index, depth + 1);
        confidence = match (confidence, report.effective_confidence()) {
            (Some(first), Some(second)) => Some(first.combine(second)),
            _ => None,
        };
        for (sym, value) in produced {
            merge_binding(reserved, &mut inherited, sym, value, failures);
        }
        reports.push(report);
    }
    (reports, confidence)
}

fn child_context<'a>(
    ctx: &VerificationContext<'a>,
    bindings: BTreeMap<SymbolId, Expr>,
) -> VerificationContext<'a> {
    VerificationContext {
        original_problem: ctx.original_problem,
        target_var: ctx.target_var,
        target_vars: ctx.target_vars,
        active_domain: ctx.active_domain,
        answer: ctx.answer,
        anchor_first_step: false,
        prior_bindings: bindings,
    }
}

pub(super) fn reserved_symbols(ctx: &VerificationContext<'_>, step: &Step) -> BTreeSet<SymbolId> {
    let mut reserved = ctx.original_problem.free_symbols();
    reserved.extend(step.before.free_symbols());
    reserved
}

pub(super) fn validate_binding(
    ctx: &VerificationContext<'_>,
    step: &Step,
    known: &BTreeMap<SymbolId, Expr>,
    sym: &SymbolId,
    value: &Expr,
) -> Result<(), VerifyFailure> {
    if reserved_symbols(ctx, step).contains(sym) {
        return Err(VerifyFailure::InvalidStepDetail(
            "binding_collides_with_step",
        ));
    }
    if let Some(existing) = known.get(sym)
        && !eval::equivalent(existing, value)
    {
        return Err(VerifyFailure::InvalidStepDetail("conflicting_rebinding"));
    }
    Ok(())
}

/// Structural equation residual `left - right`, or the expression itself.
pub(super) fn residual_expr(expr: &Expr) -> Expr {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]),
        _ => expr.clone(),
    }
}

/// Independent polynomial view of an equation or expression residual.
pub(super) fn residual_polynomial(expr: &Expr) -> Option<eval::Polynomial> {
    eval::polynomial(&residual_expr(expr)).ok().flatten()
}

pub(super) fn nonzero_scalar_multiple(left: &eval::Polynomial, right: &eval::Polynomial) -> bool {
    scalar_ratio(left, right).is_some_and(|ratio| !ratio.is_zero())
}

pub(super) fn scalar_ratio(
    left: &eval::Polynomial,
    right: &eval::Polynomial,
) -> Option<crate::canon::surd::QuadSurd> {
    if left.is_empty() || right.is_empty() || left.len() != right.len() {
        return None;
    }
    let (monomial, first) = left.iter().next()?;
    let second = right.get(monomial)?;
    let ratio = first.checked_div(second).ok()?;
    let matches = left
        .iter()
        .zip(right.iter())
        .all(|((lm, lc), (rm, rc))| lm == rm && rc.checked_mul(&ratio).ok().as_ref() == Some(lc));
    matches.then_some(ratio)
}
