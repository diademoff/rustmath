//! Independent TCB verifier for non-parametric 1-variable logarithmic,
//! exponential, radical, and absolute-value equations and inequalities.
//!
//! Strictly self-contained inside the verification layer using only AST, exact
//! rational/surd/polynomial algebra, Sturm root counting, and independent 1D
//! domain-strict numeric/bisection verification.
#![forbid(unsafe_code)]

#[path = "v43_lograd_verify_eval.rs"]
mod eval_num;
#[path = "v43_lograd_verify_exact.rs"]
mod exact;
#[path = "v43_lograd_verify_exact_mono.rs"]
mod exact_mono;
#[path = "v43_lograd_verify_exact_trans.rs"]
mod exact_trans;
#[path = "v43_lograd_verify_num.rs"]
mod num;
#[path = "v43_lograd_verify_scan.rs"]
mod scan;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, MathConst, Obligation, RelOp, Step,
    StepKind, SymbolId, VerifyFailure,
};

use super::domain_check;
use super::obligations::VerificationContext;

use num::NumVerdict;

/// Independently verifies a 1-variable log/exp/rad/abs conclusion step.
/// Returns `None` for any step outside this verifier's scope.
pub(crate) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (op, left, right, var) = match_step_scope(ctx, step)?;
    let fail = match check_obligation_shape(&step.obligation, ctx.answer?, op, &var) {
        ShapeCheck::NotOurs => return None,
        ShapeCheck::Invalid(err) => return Some(Err(err)),
        ShapeCheck::Ok(err) => err,
    };
    if !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem) {
        return Some(Err(fail));
    }
    if let Some(exact_ok) = exact::try_verify_exact(ctx, op, left, right, &var) {
        return Some(if exact_ok {
            Ok(Confidence::Proved)
        } else {
            Err(fail)
        });
    }
    match num::verify_numeric(ctx, op, left, right, &var) {
        NumVerdict::Pass => {
            (step.confidence == Confidence::Numeric).then_some(Ok(Confidence::Numeric))
        }
        NumVerdict::Reject(err) => Some(Err(err)),
        NumVerdict::Indeterminate => (step.confidence == Confidence::Numeric).then_some(Err(fail)),
    }
}

fn match_step_scope<'a>(
    ctx: &'a VerificationContext<'_>,
    step: &Step,
) -> Option<(RelOp, &'a Expr, &'a Expr, SymbolId)> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || step.before != step.after
        || step.detail.is_some()
        || !step.substeps.is_empty()
        || !step.args.is_empty()
        || !is_allowed_rule(step.rule.as_str())
    {
        return None;
    }
    let Expr::Rel(op, left, right) = ctx.original_problem else {
        return None;
    };
    if *op == RelOp::Neq {
        return None;
    }
    let syms = ctx.original_problem.free_symbols();
    let var = (syms.len() == 1)
        .then(|| syms.into_iter().next())
        .flatten()?;
    if ctx.target_var.is_some_and(|t| t != &var)
        || has_unsupported_node(ctx.original_problem)
        || !has_lograd_feature(ctx.original_problem, &var)
    {
        return None;
    }
    Some((*op, left, right, var))
}

enum ShapeCheck {
    NotOurs,
    Invalid(VerifyFailure),
    Ok(VerifyFailure),
}

fn check_obligation_shape(ob: &Obligation, ans: &Answer, op: RelOp, var: &SymbolId) -> ShapeCheck {
    match (ob, ans) {
        (Obligation::IntervalSignProof, Answer::IntervalSet { var: v, intervals }) => {
            if v != var || intervals.is_empty() || intervals.len() > 64 {
                ShapeCheck::Invalid(VerifyFailure::IntervalSignMismatch)
            } else {
                ShapeCheck::Ok(VerifyFailure::IntervalSignMismatch)
            }
        }
        (
            Obligation::RootIsolation { .. },
            Answer::RootSet {
                roots,
                completeness,
            },
        ) => check_rootset_shape(op, roots, *completeness),
        (
            Obligation::DomainFilter { discarded },
            Answer::RootSet {
                roots,
                completeness,
            },
        ) if discarded.is_empty() => check_rootset_shape(op, roots, *completeness),
        (
            Obligation::NoSolutionProof,
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        ) => ShapeCheck::Ok(VerifyFailure::NoSolutionUnproved),
        _ => ShapeCheck::NotOurs,
    }
}

fn check_rootset_shape(
    op: RelOp,
    roots: &[crate::ast::Root],
    completeness: Completeness,
) -> ShapeCheck {
    if op != RelOp::Eq
        || completeness != Completeness::Complete
        || roots.is_empty()
        || roots.len() > 64
        || roots.iter().any(|r| r.multiplicity == 0)
    {
        ShapeCheck::Invalid(VerifyFailure::VietaMismatch)
    } else {
        ShapeCheck::Ok(VerifyFailure::VietaMismatch)
    }
}

fn is_allowed_rule(rule: &str) -> bool {
    matches!(
        rule,
        "ineq_log_domain"
            | "log_eq_exponentiate"
            | "ineq_exp_same_base"
            | "ineq_exp_compare_exponents"
            | "exp_eq_same_base"
            | "exp_quad_roots"
            | "ineq_abs_split"
            | "abs_eq_split_cases"
            | "ineq_radical_domain"
            | "ineq_rational_sign_chart"
            | "ineq_poly_sign_chart"
            | "ineq_find_critical_points"
    )
}

fn has_lograd_feature(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(
            FuncKind::Log
            | FuncKind::Log10
            | FuncKind::Ln
            | FuncKind::Sqrt
            | FuncKind::Root
            | FuncKind::Abs,
            args,
        ) => args.iter().any(|a| a.free_symbols().contains(var)),
        Expr::Pow(_, exp) if exp.free_symbols().contains(var) => true,
        _ => expr.any_child(|c| has_lograd_feature(c, var)),
    }
}

fn has_unsupported_node(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => false,
        Expr::Const(MathConst::Pi | MathConst::E) => false,
        Expr::Const(MathConst::I | MathConst::Infinity) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().any(has_unsupported_node),
        Expr::Pow(b, e) | Expr::Rel(_, b, e) => has_unsupported_node(b) || has_unsupported_node(e),
        Expr::Func(
            FuncKind::Sqrt
            | FuncKind::Root
            | FuncKind::Abs
            | FuncKind::Ln
            | FuncKind::Log10
            | FuncKind::Log
            | FuncKind::Factorial
            | FuncKind::Mixed
            | FuncKind::Percent,
            args,
        ) => args.iter().any(has_unsupported_node),
        _ => true,
    }
}

pub(super) fn rel_holds_ord(op: RelOp, ord: core::cmp::Ordering) -> bool {
    use core::cmp::Ordering;
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}
