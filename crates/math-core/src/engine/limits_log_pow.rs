//! Extended limit solver for:
//! - Exponential-log lifting `f(x)^g(x) = exp(g(x) * ln(f(x)))` for `0^0`, `inf^0`, `1^inf`
//! - Reciprocal `t = 1/x -> 0^+` substitution at `+inf`
//! - `0 * inf` and one-sided / infinite `inf / inf` or `0 / 0` L'Hopital limits.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Expr, FuncKind, LimitDir, LimitStepKind, MathConst, Obligation, StepKind, SymbolId,
    Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::deriv_rules;
use super::kernels::{KernelOutcome, KernelStep};
use super::limits_helpers::{self, LimitData, LimitValue};
use super::limits_log_pow_pred::{
    base_positive_near, direct_finite_eval, diverges_log_like, eval_compositional_inf,
    is_indeterminate_general, tends_to_zero,
};

fn limit_expr(body: Expr, var: &SymbolId, point: &Expr, dir: LimitDir) -> Expr {
    Expr::limit(body, Some(var.clone()), point.clone(), dir)
}

fn step_transform(after: Expr, kind: LimitStepKind, rule: &'static str) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::LimitStep { kind },
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some(rule),
        detail: None,
        substeps: Vec::new(),
    }
}

fn outcome_from_steps(mut steps: Vec<KernelStep>, value: Expr) -> KernelOutcome {
    let final_step = KernelStep {
        after: value.clone(),
        obligation: Obligation::LimitCheck,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some("limit_lhopital"),
        detail: None,
        substeps: Vec::new(),
    };
    let first = if steps.is_empty() {
        final_step
    } else {
        let first = steps.remove(0);
        steps.push(final_step);
        first
    };
    KernelOutcome {
        step: first,
        answer: Some(Answer::Expr(value)),
        guards: Vec::new(),
        extra_steps: steps.into_iter().map(|s| (None, s)).collect(),
    }
}

/// Entry point for extended L'Hopital, `0*inf`, `f^g` ExpLog, and `1/x` limits.
pub(super) fn solve(data: &LimitData) -> Result<Option<KernelOutcome>, Unsupported> {
    if data.body.node_count() > 120
        || data.body.depth() > 16
        || data.body.free_symbols().iter().any(|s| s != &data.var)
        || !data.point.free_symbols().is_empty()
    {
        return Ok(None);
    }
    if let Some(out) = solve_exp_log(data)? {
        return Ok(Some(out));
    }
    if let Some(out) = solve_general_lhopital(data)? {
        return Ok(Some(out));
    }
    if let Some(out) = solve_reciprocal_inf(data)? {
        return Ok(Some(out));
    }
    Ok(None)
}

fn solve_exp_log(data: &LimitData) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Pow(base, exp) = &data.body else {
        return Ok(None);
    };
    if !exp.free_symbols().contains(&data.var)
        || !base.free_symbols().contains(&data.var)
        || !base_positive_near(base, &data.var, &data.point, data.dir)
    {
        return Ok(None);
    }
    let inner_body = canon(&Expr::mul(vec![
        exp.as_ref().clone(),
        Expr::ln(base.as_ref().clone()),
    ]))?;
    let inner_data = LimitData {
        body: inner_body.clone(),
        var: data.var.clone(),
        point: data.point.clone(),
        dir: data.dir,
    };
    let Some(exponent_val) = eval_inner_finite(&inner_data, 0)? else {
        return Ok(None);
    };
    let final_val = simplify_exp_value(&exponent_val)?;
    let lifted = Expr::pow(
        Expr::Const(MathConst::E),
        limit_expr(inner_body, &data.var, &data.point, data.dir),
    );
    let step1 = step_transform(lifted, LimitStepKind::ExpLogLift, "limit_exp_log_lift");
    Ok(Some(outcome_from_steps(vec![step1], final_val)))
}

fn simplify_exp_value(v: &Expr) -> Result<Expr, Unsupported> {
    let c = canon(v)?;
    if matches!(&c, Expr::Int(n) if n.is_zero()) {
        return Ok(Expr::int(1));
    }
    if let Expr::Func(FuncKind::Ln, args) = &c
        && let [arg] = args.as_slice()
    {
        return canon(arg);
    }
    if let Expr::Mul(items) = &c
        && items.len() == 2
        && as_rat(&items[0]) == Some(Rat::from_i64(-1))
        && let Expr::Func(FuncKind::Ln, args) = &items[1]
        && let [arg] = args.as_slice()
    {
        return canon(&Expr::pow(arg.clone(), Expr::int(-1)));
    }
    canon(&Expr::pow(Expr::Const(MathConst::E), c))
}

fn solve_reciprocal_inf(data: &LimitData) -> Result<Option<KernelOutcome>, Unsupported> {
    if !data.point.is_pos_infinity() || !has_reciprocal_var(&data.body, &data.var) {
        return Ok(None);
    }
    let t_var = if data.var.as_str() == "t" {
        SymbolId::new("u")
    } else {
        SymbolId::new("t")
    };
    if data.body.free_symbols().contains(&t_var) {
        return Ok(None);
    }
    let sub_body = canon(&subst_inv_clean(
        &data.body,
        &data.var,
        &Expr::Symbol(t_var.clone()),
    ))?;
    if sub_body.node_count() > 160 {
        return Ok(None);
    }
    let sub_data = LimitData {
        body: sub_body.clone(),
        var: t_var.clone(),
        point: Expr::int(0),
        dir: LimitDir::Right,
    };
    let Some(val) = eval_inner_finite(&sub_data, 0)? else {
        return Ok(None);
    };
    let step1 = step_transform(
        limit_expr(sub_body, &t_var, &Expr::int(0), LimitDir::Right),
        LimitStepKind::Subst {
            var: t_var,
            expr: Expr::pow(Expr::Symbol(data.var.clone()), Expr::int(-1)),
        },
        "limit_algebraic",
    );
    Ok(Some(outcome_from_steps(vec![step1], val)))
}

fn has_reciprocal_var(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(b, e) if as_rat(e).is_some_and(|r| r.is_negative()) => {
            b.free_symbols().contains(var)
        }
        Expr::Pow(_, e) => has_reciprocal_var(e, var),
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().any(|x| has_reciprocal_var(x, var))
        }
        _ => false,
    }
}

fn subst_inv_clean(expr: &Expr, var: &SymbolId, t: &Expr) -> Expr {
    match expr {
        Expr::Symbol(s) if s == var => Expr::pow(t.clone(), Expr::int(-1)),
        Expr::Pow(b, e) if matches!(b.as_ref(), Expr::Symbol(s) if s == var) => {
            if let Some(r) = as_rat(e) {
                let neg = r.neg_val();
                if neg.is_one() {
                    return t.clone();
                }
                return Expr::pow(t.clone(), Expr::Rat(neg));
            }
            Expr::pow(
                Expr::pow(t.clone(), Expr::int(-1)),
                subst_inv_clean(e, var, t),
            )
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| subst_inv_clean(x, var, t)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| subst_inv_clean(x, var, t)).collect()),
        Expr::Pow(b, e) => Expr::pow(subst_inv_clean(b, var, t), subst_inv_clean(e, var, t)),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter().map(|x| subst_inv_clean(x, var, t)).collect(),
        ),
        other => other.clone(),
    }
}

fn solve_general_lhopital(data: &LimitData) -> Result<Option<KernelOutcome>, Unsupported> {
    let (rewritten, pre_step) = match rewrite_zero_times_inf(data)? {
        Some(next) => {
            let s = step_transform(
                limit_expr(next.clone(), &data.var, &data.point, data.dir),
                LimitStepKind::Algebraic,
                "limit_algebraic",
            );
            (next, Some(s))
        }
        None => (data.body.clone(), None),
    };
    let (num, den) = super::taylor_series::fraction(&rewritten);
    let mut pre_steps = Vec::new();
    if let Some(s) = pre_step {
        pre_steps.push(s);
    }
    if matches!(rewritten, Expr::Add(_)) {
        if matches!(&den, Expr::Int(v) if v.is_one()) {
            return Ok(None);
        }
        let combined = canon(&Expr::mul(vec![
            num.clone(),
            Expr::pow(den.clone(), Expr::int(-1)),
        ]))?;
        if matches!(combined, Expr::Add(_)) {
            return Ok(None);
        }
        pre_steps.push(step_transform(
            limit_expr(combined, &data.var, &data.point, data.dir),
            LimitStepKind::Algebraic,
            "limit_algebraic",
        ));
    }
    if !is_indeterminate_general(&num, &den, &data.var, &data.point, data.dir) {
        return Ok(None);
    }
    let Some(next_body) = diff_quotient(&num, &den, &data.var)? else {
        return Ok(None);
    };
    let next_data = LimitData {
        body: next_body.clone(),
        var: data.var.clone(),
        point: data.point.clone(),
        dir: data.dir,
    };
    let Some(val) = eval_inner_finite(&next_data, 1)? else {
        return Ok(None);
    };
    pre_steps.push(step_transform(
        limit_expr(next_body, &data.var, &data.point, data.dir),
        LimitStepKind::LHopital,
        "limit_lhopital",
    ));
    Ok(Some(outcome_from_steps(pre_steps, val)))
}

fn collapse_nested_int_powers(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(base, exp) => {
            let b = collapse_nested_int_powers(base);
            let e = collapse_nested_int_powers(exp);
            if let Expr::Pow(ib, ie) = &b
                && let (Some(ir), Some(or)) = (as_rat(ie), as_rat(&e))
                && ir.is_integer()
                && or.is_integer()
                && let Ok(prod) = ir.checked_mul(&or)
            {
                return if prod.is_one() {
                    ib.as_ref().clone()
                } else {
                    Expr::pow(ib.as_ref().clone(), Expr::Int(prod.numer()))
                };
            }
            Expr::pow(b, e)
        }
        Expr::Mul(xs) => Expr::mul(xs.iter().map(collapse_nested_int_powers).collect()),
        Expr::Add(xs) => Expr::add(xs.iter().map(collapse_nested_int_powers).collect()),
        Expr::Func(k, args) => {
            Expr::func(*k, args.iter().map(collapse_nested_int_powers).collect())
        }
        other => other.clone(),
    }
}

fn diff_quotient(num: &Expr, den: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let (dn, _) = deriv_rules::differentiate(num, var)?;
    let (dd, _) = deriv_rules::differentiate(den, var)?;
    let dn = canon(&dn)?;
    let dd = canon(&dd)?;
    if matches!(&dd, Expr::Int(v) if v.is_zero()) {
        return Ok(None);
    }
    let raw = super::integrate_usub::flatten_negative_powers(&Expr::mul(vec![
        dn,
        Expr::pow(dd, Expr::int(-1)),
    ]));
    canon(&collapse_nested_int_powers(&raw)).map(Some)
}

fn rewrite_zero_times_inf(data: &LimitData) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(factors) = &data.body else {
        return Ok(None);
    };
    let (mut log_part, mut zero_part, mut other_part) = (Vec::new(), Vec::new(), Vec::new());
    for f in factors {
        if diverges_log_like(f, &data.var, &data.point, data.dir) {
            log_part.push(f.clone());
        } else if tends_to_zero(f, &data.var, &data.point, data.dir) {
            zero_part.push(f.clone());
        } else {
            other_part.push(f.clone());
        }
    }
    if log_part.is_empty() || zero_part.is_empty() {
        return Ok(None);
    }
    other_part.extend(log_part);
    let num = if other_part.len() == 1 {
        other_part.remove(0)
    } else {
        Expr::mul(other_part)
    };
    let z = if zero_part.len() == 1 {
        zero_part.remove(0)
    } else {
        Expr::mul(zero_part)
    };
    let den = Expr::pow(z, Expr::int(-1));
    Ok(Some(Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))])))
}

fn eval_inner_finite(data: &LimitData, depth: usize) -> Result<Option<Expr>, Unsupported> {
    if depth > 2 || data.body.node_count() > 160 {
        return Ok(None);
    }
    if !data.body.free_symbols().contains(&data.var) {
        return canon(&data.body).map(Some);
    }
    if data.point.is_pos_infinity() || data.point.is_neg_infinity() {
        return eval_inner_inf(data, depth);
    }
    eval_inner_point(data, depth)
}

fn eval_inner_inf(data: &LimitData, depth: usize) -> Result<Option<Expr>, Unsupported> {
    let pos_inf = data.point.is_pos_infinity();
    if let Some(v) = eval_compositional_inf(&data.body, &data.var, pos_inf, 0) {
        return Ok(Some(v));
    }
    let (num, den) = super::taylor_series::fraction(&data.body);
    if is_indeterminate_general(&num, &den, &data.var, &data.point, data.dir)
        && let Some(next_body) = diff_quotient(&num, &den, &data.var)?
    {
        return eval_inner_finite(
            &LimitData {
                body: next_body,
                var: data.var.clone(),
                point: data.point.clone(),
                dir: data.dir,
            },
            depth + 1,
        );
    }
    Ok(None)
}

fn eval_inner_point(data: &LimitData, depth: usize) -> Result<Option<Expr>, Unsupported> {
    if let Some(v) = direct_finite_eval(&data.body, &data.var, &data.point) {
        return Ok(Some(v));
    }
    if let Some(x0) = super::limits::point_rat(&data.point)
        && let Some(super::taylor_series::SeriesLimit::Finite(r)) =
            super::taylor_series::limit_at_finite(&data.body, &data.var, &x0, data.dir)
    {
        return Ok(Some(limits_helpers::rat_expr(&r)));
    }
    if let Some(LimitValue::Finite(v)) =
        super::m3_limit_laurent::laurent_limit(&data.body, &data.var, &data.point, data.dir)
    {
        return Ok(Some(v));
    }
    if let Some(rewritten) = rewrite_zero_times_inf(data)? {
        return eval_inner_finite(
            &LimitData {
                body: rewritten,
                var: data.var.clone(),
                point: data.point.clone(),
                dir: data.dir,
            },
            depth + 1,
        );
    }
    let (num, den) = super::taylor_series::fraction(&data.body);
    if is_indeterminate_general(&num, &den, &data.var, &data.point, data.dir)
        && let Some(next_body) = diff_quotient(&num, &den, &data.var)?
    {
        return eval_inner_finite(
            &LimitData {
                body: next_body,
                var: data.var.clone(),
                point: data.point.clone(),
                dir: data.dir,
            },
            depth + 1,
        );
    }
    Ok(None)
}
