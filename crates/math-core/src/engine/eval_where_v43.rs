//! General `eval_where(target, cond)` solver entrypoint and shared helpers.
//!
//! Delegates to specialized routes:
//! - Embedded derivatives (`deriv_eval_v43`).
//! - Case A: Function definitions, direct assignments, and solved systems (`case_a`).
//! - Case B: Homogeneous & parametric ratio systems (`alg`).
//! - Case C: Underdetermined linear ratio combination (`alg::ratio`).
//! - Case D: Vieta symmetric polynomials (`alg::vieta`).
//! - Case E: Log change-of-base (`trans`).
//! - Case F: Trig quadrant & identity evaluation (`trans::trig`).

#![forbid(unsafe_code)]

#[path = "eval_where_v43_alg.rs"]
mod alg;
#[path = "eval_where_v43_case_a.rs"]
mod case_a;
#[path = "eval_where_v43_dom.rs"]
mod dom;
#[path = "eval_where_v43_trans.rs"]
mod trans;

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, MethodId, Obligation, Opts, RelOp,
    Report, Root, RuleId, Solution, Step, StepDetail, SubProof, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::verify::{compare_verify, domain_check_const, verify};

pub(crate) use dom::collect_intrinsic_domain;
pub(super) use dom::push_unique_val;

use super::deriv_eval_v43::{eval_closed_with_abs, has_any_deriv};
use super::eval_point::substitute_many;
use dom::has_unsupported_inner;

/// Attempts to solve an `eval_where` or embedded-derivative problem.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
        || opts.allow_complex()
    {
        return Ok(None);
    }
    if has_any_deriv(input)
        && let Some(res) = super::deriv_eval_v43::try_solve(input, opts)?
    {
        return Ok(Some(res));
    }
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    else {
        return Ok(None);
    };
    if name.as_str() != "eval_where" || args.len() != 2 {
        return Ok(None);
    }
    let (target, cond) = (&args[0], &args[1]);
    if has_unsupported_inner(target) || has_unsupported_inner(cond) {
        return Ok(None);
    }
    dispatch_routes(input, target, cond, opts)
}

fn dispatch_routes(
    input: &Expr,
    target: &Expr,
    cond: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(res) = trans::try_solve_log(input, target, cond)? {
        return Ok(Some(res));
    }
    if let Some(res) = trans::try_solve_trig(input, target, cond)? {
        return Ok(Some(res));
    }
    if let Some(res) = alg::try_solve_vieta(input, target, cond)? {
        return Ok(Some(res));
    }
    if let Some(res) = alg::try_solve_linear_ratio(input, target, cond)? {
        return Ok(Some(res));
    }
    if let Some(res) = alg::try_solve_homogeneous(input, target, cond)? {
        return Ok(Some(res));
    }
    case_a::try_solve_case_a(input, target, cond, opts)
}

/// Flattens `System` and chained `Rel` nodes into `(equations, non_eq_guards)`.
pub(super) fn flatten_cond(cond: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    let mut raw = Vec::new();
    collect_cond_items(cond, &mut raw);
    let mut eqs = Vec::new();
    let mut guards = Vec::new();
    for item in raw {
        if matches!(item, Expr::Rel(RelOp::Eq, _, _)) {
            eqs.push(item);
        } else if matches!(item, Expr::Rel(..)) {
            guards.push(item);
        }
    }
    (eqs, guards)
}

fn collect_cond_items(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::System(items) => {
            for it in items {
                collect_cond_items(it, out);
            }
        }
        Expr::Rel(op, l, r) => match (l.as_ref(), r.as_ref()) {
            (_, Expr::Rel(op2, mid, hi)) => {
                out.push(Expr::rel(*op, l.as_ref().clone(), mid.as_ref().clone()));
                collect_cond_items(
                    &Expr::rel(*op2, mid.as_ref().clone(), hi.as_ref().clone()),
                    out,
                );
            }
            (Expr::Rel(op1, lo, mid), _) => {
                collect_cond_items(
                    &Expr::rel(*op1, lo.as_ref().clone(), mid.as_ref().clone()),
                    out,
                );
                out.push(Expr::rel(*op, mid.as_ref().clone(), r.as_ref().clone()));
            }
            _ => out.push(expr.clone()),
        },
        _ => {}
    }
}

/// Evaluates `target` (or `tuple_expr` of targets) under `env`.
pub(super) fn eval_target_at(
    target: &Expr,
    env: &BTreeMap<SymbolId, Expr>,
) -> Result<Option<Expr>, Unsupported> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = target
        && name.as_str() == "tuple_expr"
    {
        let mut out = Vec::with_capacity(args.len());
        for arg in args {
            let Some(v) = eval_target_at(arg, env)? else {
                return Ok(None);
            };
            out.push(v);
        }
        return Ok(Some(Expr::func_call(name.clone(), 0, out)));
    }
    let subbed = substitute_many(target, env);
    eval_target_expr(&subbed)
}

pub(super) fn eval_target_expr(expr: &Expr) -> Result<Option<Expr>, Unsupported> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && matches!(name.as_str(), "compare" | "compare_real")
        && args.len() == 2
    {
        let (Some(a), Some(b)) = (eval_target_expr(&args[0])?, eval_target_expr(&args[1])?) else {
            return Ok(None);
        };
        let Some(ord) = compare_verify::prove_real_ordering(&a, &b, 0) else {
            return Ok(None);
        };
        let op = match ord {
            Ordering::Less => RelOp::Lt,
            Ordering::Equal => RelOp::Eq,
            Ordering::Greater => RelOp::Gt,
        };
        return Ok(Some(Expr::rel(op, a, b)));
    }
    if domain_check_const::reject_unsatisfiable_const(expr, BaseSet::Real).is_err() {
        return Ok(None);
    }
    let val = eval_closed_with_abs(expr)?;
    if domain_check_const::reject_unsatisfiable_const(&val, BaseSet::Real).is_err() {
        return Ok(None);
    }
    Ok(Some(val))
}

/// Evaluates an exact real guard (`<`, `<=`, `>`, `>=`, `!=`) under `env`.
pub(super) fn guard_holds(guard: &Expr, env: &BTreeMap<SymbolId, Expr>) -> Option<bool> {
    let Expr::Rel(op, l, r) = guard else {
        return None;
    };
    let sl = eval_closed_with_abs(&substitute_many(l, env)).ok()?;
    let sr = eval_closed_with_abs(&substitute_many(r, env)).ok()?;
    if !sl.free_symbols().is_empty() || !sr.free_symbols().is_empty() {
        return None;
    }
    let ord = match (
        QuadSurd::try_from_expr(&sl).ok()?,
        QuadSurd::try_from_expr(&sr).ok()?,
    ) {
        (Some(a), Some(b)) => a.cmp_real(&b).ok()?,
        _ => compare_verify::prove_real_ordering(&sl, &sr, 0)?,
    };
    Some(match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    })
}

pub(super) fn finalize_values(
    input: &Expr,
    method: MethodId,
    mut vals: Vec<Expr>,
    sub: Option<SubProof>,
) -> Option<(Solution, Report)> {
    if vals.is_empty() {
        return None;
    }
    if vals.len() == 1 {
        let val = vals.remove(0);
        return finalize_expr_solution(input, method, val, sub);
    }
    vals.sort();
    finalize_roots_solution(input, method, vals, sub)
}

pub(super) fn finalize_expr_solution(
    input: &Expr,
    method: MethodId,
    val: Expr,
    sub: Option<SubProof>,
) -> Option<(Solution, Report)> {
    let mut domain = Domain::real();
    collect_intrinsic_domain(input, &mut domain);
    collect_intrinsic_domain(&val, &mut domain);
    let mut step = Step::transform(
        RuleId::new("kernel_eval_exact_arith"),
        input.clone(),
        val.clone(),
        Obligation::ExprIdentity,
        Confidence::Proved,
        Vec::new(),
    );
    if let Some(proof) = sub {
        step = step.with_detail(StepDetail::SubProof(Box::new(proof)));
    }
    let solution = Solution {
        problem: input.clone(),
        method,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(val),
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

pub(super) fn finalize_roots_solution(
    input: &Expr,
    method: MethodId,
    vals: Vec<Expr>,
    sub: Option<SubProof>,
) -> Option<(Solution, Report)> {
    let mut domain = Domain::real();
    collect_intrinsic_domain(input, &mut domain);
    let mut step = Step::conclusion(
        RuleId::new("kernel_eval_exact_arith"),
        input.clone(),
        input.clone(),
        Obligation::DomainFilter {
            discarded: Vec::new(),
        },
        Confidence::Proved,
        Vec::new(),
    );
    if let Some(proof) = sub {
        step = step.with_detail(StepDetail::SubProof(Box::new(proof)));
    }
    let roots = vals
        .into_iter()
        .map(|expr| Root {
            expr,
            multiplicity: 1,
        })
        .collect();
    let solution = Solution {
        problem: input.clone(),
        method,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        },
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

pub(super) fn as_exact_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(i) => Some(Rat::from_int(i.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Add(xs) => {
            let mut acc = Rat::zero();
            for x in xs {
                acc = acc.checked_add(&as_exact_rat(x)?).ok()?;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut acc = Rat::one();
            for x in xs {
                acc = acc.checked_mul(&as_exact_rat(x)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(b, e) => {
            let br = as_exact_rat(b)?;
            let er = as_exact_rat(e)?;
            let k = er.is_integer().then(|| er.numer().to_i64())??;
            let k32 = i32::try_from(k).ok()?;
            (k32.unsigned_abs() <= 64).then(|| br.checked_pow(k32).ok())?
        }
        _ => None,
    }
}
