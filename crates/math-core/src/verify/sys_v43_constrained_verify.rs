//! Independent TCB verifiers for side-inequality filtered systems and
//! 1-variable integer-domain systems (`sys_v43_side_ineq`, `sys_v43_int_interval`,
//! `sys_v43_int_box`).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Endpoint, Expr, Interval, RelOp, Step, StepDetail,
    SubProofRole,
};

use super::super::eval;
use super::super::obligations::VerificationContext;
use super::eval_v::{Tuple, diff_expr, real_vars_tcb, tuple_valid};
use super::int_spec_v::{
    IntSetKindTcb, IntSpecTcb, affine_fwd_tcb, affine_inv_tcb, ceil_expr_tcb, floor_expr_tcb,
    intrinsic_1var_int_box_tcb, satisfies_int_spec_tcb, split_rels_and_specs,
};
use super::match_v::{
    eq_rows_equiv, extract_answer_tuples, verify_expected_roots, verify_expected_tuples,
};

const MAX_INT_ENUM_TCB: i64 = 512;

/// Verifies `sys_v43_side_ineq`: equations `SubProof` + exact side-inequality filtering.
pub(super) fn verify_side_ineq(ctx: &VerificationContext<'_>, step: &Step, items: &[Expr]) -> bool {
    if !items.iter().all(|e| matches!(e, Expr::Rel(_, _, _))) {
        return false;
    }
    let eqs: Vec<Expr> = items
        .iter()
        .filter(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
        .cloned()
        .collect();
    if eqs.is_empty() || eqs.len() == items.len() {
        return false;
    }
    let vars = real_vars_tcb(items);
    if vars.is_empty() || real_vars_tcb(&eqs) != vars || ctx.target_vars != vars.as_slice() {
        return false;
    }
    let Some(StepDetail::SubProof(proof)) = &step.detail else {
        return false;
    };
    if proof.role != SubProofRole::SystemEliminated
        || proof.confidence != Confidence::Proved
        || !eq_problem_matches(&proof.problem, &eqs)
    {
        return false;
    }
    let Some(raw) = extract_answer_tuples(&proof.answer, &vars) else {
        return false;
    };
    let kept: Vec<Tuple> = raw
        .into_iter()
        .filter(|t| tuple_valid(ctx.original_problem, items, t))
        .collect();
    if vars.len() == 1 {
        let roots = kept
            .into_iter()
            .filter_map(|t| t.get(&vars[0]).cloned())
            .collect();
        return verify_expected_roots(ctx, roots);
    }
    verify_expected_tuples(ctx, &vars, kept)
}

fn eq_problem_matches(problem: &Expr, eqs: &[Expr]) -> bool {
    if eqs.len() == 1 {
        return eq_rows_equiv(&eqs[0], problem);
    }
    let Expr::System(rows) = problem else {
        return false;
    };
    rows.len() == eqs.len()
        && rows
            .iter()
            .zip(eqs.iter())
            .all(|(a, b)| eq_rows_equiv(a, b))
}

/// Verifies `sys_v43_int_interval`: real-domain `SubProof` + exact bounded integer enumeration.
pub(super) fn verify_int_interval(
    ctx: &VerificationContext<'_>,
    step: &Step,
    items: &[Expr],
) -> bool {
    let Some((rels, specs)) = split_rels_and_specs(items) else {
        return false;
    };
    if specs.len() != 1 || rels.is_empty() || matches!(specs[0].kind, IntSetKindTcb::List(_)) {
        return false;
    }
    let spec = &specs[0];
    let vars = real_vars_tcb(&rels);
    if vars != [spec.var.clone()] || ctx.target_vars != vars.as_slice() {
        return false;
    }
    let Some(StepDetail::SubProof(proof)) = &step.detail else {
        return false;
    };
    if proof.role != SubProofRole::SystemEliminated
        || proof.confidence != Confidence::Proved
        || !rel_problem_matches(&proof.problem, &rels)
    {
        return false;
    }
    let Some(expected) =
        enumerate_from_answer_tcb(ctx.original_problem, &proof.answer, spec, &rels)
    else {
        return false;
    };
    verify_expected_roots(ctx, expected)
}

/// Verifies `sys_v43_int_box`: 1-var `set_list`, 1-var linear domain box, or 2-var bounded box.
pub(super) fn verify_int_box(ctx: &VerificationContext<'_>, _step: &Step, items: &[Expr]) -> bool {
    let Some((rels, specs)) = split_rels_and_specs(items) else {
        return false;
    };
    if rels.is_empty() || specs.is_empty() {
        return false;
    }
    if specs.len() == 2 {
        return super::int_box_v::verify_2d_int_box(ctx, &rels, &specs);
    }
    if specs.len() != 1 {
        return false;
    }
    verify_1var_int_box(ctx, &rels, &specs[0])
}

fn verify_1var_int_box(ctx: &VerificationContext<'_>, rels: &[Expr], spec: &IntSpecTcb) -> bool {
    let vars = real_vars_tcb(rels);
    if vars != [spec.var.clone()] || ctx.target_vars != vars.as_slice() {
        return false;
    }
    if let IntSetKindTcb::List(vals) = &spec.kind {
        if !spec.scale.is_one() || !spec.shift.is_zero() {
            return false;
        }
        let kept: Vec<Expr> = vals
            .iter()
            .filter(|v| {
                let t = BTreeMap::from([(spec.var.clone(), (*v).clone())]);
                tuple_valid(ctx.original_problem, rels, &t)
            })
            .cloned()
            .collect();
        return verify_expected_roots(ctx, kept);
    }
    let Some((lo, hi)) = intrinsic_1var_int_box_tcb(ctx.original_problem, rels, spec) else {
        return false;
    };
    if hi < lo || hi - lo > MAX_INT_ENUM_TCB {
        return false;
    }
    let mut kept = Vec::new();
    for k in lo..=hi {
        let Some(xv) = affine_inv_tcb(spec, k) else {
            continue;
        };
        let t = BTreeMap::from([(spec.var.clone(), xv.clone())]);
        if tuple_valid(ctx.original_problem, rels, &t) {
            kept.push(xv);
        }
    }
    verify_expected_roots(ctx, kept)
}

fn rel_problem_matches(problem: &Expr, rels: &[Expr]) -> bool {
    if rels.len() == 1 {
        return rel_row_equiv(&rels[0], problem);
    }
    let Expr::System(rows) = problem else {
        return false;
    };
    rows.len() == rels.len()
        && rows
            .iter()
            .zip(rels.iter())
            .all(|(a, b)| rel_row_equiv(a, b))
}

fn rel_row_equiv(a: &Expr, b: &Expr) -> bool {
    if a == b {
        return true;
    }
    let (Expr::Rel(oa, al, ar), Expr::Rel(ob, bl, br)) = (a, b) else {
        return false;
    };
    oa == ob && eval::eval_diff_is_zero(&diff_expr(al, ar), &diff_expr(bl, br))
}

fn enumerate_from_answer_tcb(
    problem: &Expr,
    ans: &Answer,
    spec: &IntSpecTcb,
    rels: &[Expr],
) -> Option<Vec<Expr>> {
    match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => Some(
            roots
                .iter()
                .filter(|r| {
                    satisfies_int_spec_tcb(&r.expr, spec)
                        && tuple_valid(
                            problem,
                            rels,
                            &BTreeMap::from([(spec.var.clone(), r.expr.clone())]),
                        )
                })
                .map(|r| r.expr.clone())
                .collect(),
        ),
        Answer::IntervalSet { intervals, .. } => {
            let (mut out, mut total) = (Vec::new(), 0i64);
            for iv in intervals {
                let (lo, hi) = interval_int_bounds_tcb(iv, spec)?;
                if hi < lo {
                    continue;
                }
                total = total.checked_add(hi - lo + 1)?;
                if total > MAX_INT_ENUM_TCB {
                    return None;
                }
                for k in lo..=hi {
                    let xv = affine_inv_tcb(spec, k)?;
                    let t = BTreeMap::from([(spec.var.clone(), xv.clone())]);
                    if tuple_valid(problem, rels, &t) {
                        out.push(xv);
                    }
                }
            }
            Some(out)
        }
        _ => None,
    }
}

fn interval_int_bounds_tcb(iv: &Interval, spec: &IntSpecTcb) -> Option<(i64, i64)> {
    let min_allowed = match spec.kind {
        IntSetKindTcb::NatN => Some(1i64),
        IntSetKindTcb::NonNegZ0 => Some(0i64),
        IntSetKindTcb::IntZ => None,
        IntSetKindTcb::List(_) => return None,
    };
    let (e_lo, inc_lo, e_hi, inc_hi) = if spec.scale.is_positive() {
        (
            iv.lower().endpoint(),
            iv.lower().is_inclusive(),
            iv.upper().endpoint(),
            iv.upper().is_inclusive(),
        )
    } else {
        (
            iv.upper().endpoint(),
            iv.upper().is_inclusive(),
            iv.lower().endpoint(),
            iv.lower().is_inclusive(),
        )
    };
    let lo = match e_lo {
        Endpoint::Finite(expr) => {
            let k = ceil_expr_tcb(&affine_fwd_tcb(expr, spec), inc_lo)?;
            min_allowed.map_or(k, |m| k.max(m))
        }
        Endpoint::NegInf | Endpoint::PosInf => min_allowed?,
    };
    let Endpoint::Finite(hi_expr) = e_hi else {
        return None;
    };
    Some((lo, floor_expr_tcb(&affine_fwd_tcb(hi_expr, spec), inc_hi)?))
}
