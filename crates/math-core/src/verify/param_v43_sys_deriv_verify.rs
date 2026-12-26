//! Independent TCB verifier for Wave T5-A4: parametric derivatives, set-logic,
//! `iff_rel`, 2D/3D parametric systems, and parametric optimization (`v4.3.0`).
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

#[path = "param_v43_sys_deriv_verify_cad.rs"]
mod cad;
#[path = "param_v43_sys_deriv_verify_claim.rs"]
mod claim;
#[path = "param_v43_sys_deriv_verify_deriv.rs"]
mod deriv;
#[path = "param_v43_sys_deriv_verify_deriv_ext.rs"]
mod deriv_ext;
#[path = "param_v43_sys_deriv_verify_deriv_tan.rs"]
mod deriv_tan;
#[path = "param_v43_sys_deriv_verify_expr.rs"]
mod expr;
#[path = "param_v43_sys_deriv_verify_expr_ext.rs"]
mod expr_ext;
#[path = "param_v43_sys_deriv_verify_iff.rs"]
mod iff;
#[path = "param_v43_sys_deriv_verify_iff2d.rs"]
mod iff2d;
#[path = "param_v43_sys_deriv_verify_lattice.rs"]
mod lattice;
#[path = "param_v43_sys_deriv_verify_num.rs"]
mod num;
#[path = "param_v43_sys_deriv_verify_opt.rs"]
mod opt;
#[path = "param_v43_sys_deriv_verify_opt_ext.rs"]
mod opt_ext;
#[path = "param_v43_sys_deriv_verify_parse.rs"]
mod parse;
#[path = "param_v43_sys_deriv_verify_pred.rs"]
mod pred;
#[path = "param_v43_sys_deriv_verify_roots.rs"]
mod roots;
#[path = "param_v43_sys_deriv_verify_set.rs"]
mod set;
#[path = "param_v43_sys_deriv_verify_set_range.rs"]
mod set_range;
#[path = "param_v43_sys_deriv_verify_setop.rs"]
mod setop;
#[path = "param_v43_sys_deriv_verify_subst.rs"]
mod subst;
#[path = "param_v43_sys_deriv_verify_sys2d.rs"]
mod sys2d;
#[path = "param_v43_sys_deriv_verify_sys2d_elim.rs"]
mod sys2d_elim;
#[path = "param_v43_sys_deriv_verify_sys2d_ext.rs"]
mod sys2d_ext;
#[path = "param_v43_sys_deriv_verify_sys2d_lp.rs"]
mod sys2d_lp;
#[path = "param_v43_sys_deriv_verify_sys2d_sym.rs"]
mod sys2d_sym;
#[path = "param_v43_sys_deriv_verify_trans.rs"]
mod trans;

use std::collections::BTreeSet;

use crate::ast::{Answer, Confidence, Expr, Obligation, Step, VerifyFailure};

use super::obligations::VerificationContext;
use parse::{v_collect_syms, v_func_args, v_has_deriv};

/// Independently verifies a Wave T5-A4 parametric derivative, set-logic,
/// `iff_rel`, 2D/3D system, or parametric optimization step.
///
/// Returns `None` for ordinary symbolic differentiation, non-parametric
/// optimization, or unrelated problems so dedicated verifiers handle them.
pub(crate) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let is_our_rule = matches!(
        step.rule.as_str(),
        "param_v43_sys_deriv_solve" | "param_v43_sys_deriv_expr"
    );
    let is_allowed_obl = matches!(
        step.obligation,
        Obligation::IntervalSignProof
            | Obligation::NoSolutionProof
            | Obligation::DomainFilter { .. }
            | Obligation::ExprIdentity
    );
    if !is_our_rule && (!is_allowed_obl || !is_disjoint_sys_deriv_problem(ctx.original_problem)) {
        return None;
    }
    if step.rule.as_str() == "param_v43_sys_deriv_expr"
        || (matches!(step.obligation, Obligation::ExprIdentity)
            && matches!(ctx.answer, Some(Answer::Expr(_)))
            && is_disjoint_expr_opt(ctx.original_problem))
    {
        return match ctx.answer {
            Some(Answer::Expr(val)) => Some(expr::verify_expr_step(ctx, step, val)),
            _ => Some(Err(VerifyFailure::NonZeroResidual)),
        };
    }
    if let Some(res) = deriv::try_verify(ctx, step)
        .or_else(|| iff::try_verify(ctx, step))
        .or_else(|| opt::try_verify(ctx, step))
        .or_else(|| sys2d::try_verify(ctx, step))
        .or_else(|| set::try_verify(ctx, step))
    {
        return Some(res);
    }
    is_our_rule.then(|| Err(claim::mismatch_failure(&step.obligation)))
}

/// Identifies `Answer::Expr` optimization problems uniquely owned by Wave T5-A4.
fn is_disjoint_expr_opt(expr: &Expr) -> bool {
    for tag in ["opt_min", "opt_max"] {
        if let Some([sb]) = v_func_args(expr, tag, 1)
            && let Some([_, body]) = v_func_args(sb, "set_builder", 2)
        {
            if v_func_args(body, "exists_rel", 2).is_some() {
                return true;
            }
            let mut syms = BTreeSet::new();
            v_collect_syms(body, &mut syms);
            if syms.len() >= 2 {
                return true;
            }
        }
    }
    if let Some([_, inner]) = v_func_args(expr, "opt_argmin", 2)
        && v_func_args(inner, "opt_max", 2).is_some()
    {
        return true;
    }
    if let Some([oe, _]) = v_func_args(expr, "eval_where", 2) {
        return ["opt_min", "opt_max", "opt_argmin", "opt_argmax"]
            .iter()
            .any(|t| v_func_args(oe, t, 2).is_some());
    }
    false
}

/// Identifies problems uniquely belonging to Wave T5-A4 so forged steps with
/// arbitrary rule names cannot bypass independent TCB verification, while
/// leaving ordinary symbolic derivatives, non-parametric `opt_*`, and sibling
/// parametric verifiers untouched.
fn is_disjoint_sys_deriv_problem(expr: &Expr) -> bool {
    if !matches!(expr, Expr::Deriv { .. }) && v_has_deriv(expr) {
        let mut syms = BTreeSet::new();
        v_collect_syms(expr, &mut syms);
        return syms.len() >= 2;
    }
    if has_tag(expr, "iff_rel") || opt_ext::v_has_minmax2(expr) {
        return true;
    }
    if is_parametric_or_ellipsoid_opt(expr) {
        return true;
    }
    has_parametric_tuple_quantifier(expr)
}

fn is_parametric_or_ellipsoid_opt(expr: &Expr) -> bool {
    if let Expr::Rel(_, l, r) = expr {
        let has_opt = v_func_args(l, "opt_min", 2).is_some()
            || v_func_args(l, "opt_max", 2).is_some()
            || v_func_args(r, "opt_min", 2).is_some()
            || v_func_args(r, "opt_max", 2).is_some();
        if has_opt {
            let mut syms = BTreeSet::new();
            v_collect_syms(expr, &mut syms);
            return syms.len() >= 2;
        }
    }
    is_disjoint_expr_opt(expr)
}

fn has_parametric_tuple_quantifier(expr: &Expr) -> bool {
    if let Some([binder, body]) = v_func_args(expr, "exists_uniq_rel", 2)
        .or_else(|| v_func_args(expr, "exists_rel", 2))
        .or_else(|| v_func_args(expr, "set_builder", 2))
        && let Some(vars) = sys2d::v_extract_tuple(binder)
        && vars.len() >= 2
    {
        let mut syms = BTreeSet::new();
        v_collect_syms(body, &mut syms);
        return syms.iter().any(|s| !vars.contains(s));
    }
    expr.any_child(has_parametric_tuple_quantifier)
}

fn has_tag(expr: &Expr, tag: &str) -> bool {
    matches!(expr, Expr::FuncCall { name, order: 0, .. } if name.as_str() == tag)
        || expr.any_child(|c| has_tag(c, tag))
}
