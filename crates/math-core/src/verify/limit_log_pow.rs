//! Independent TCB verification for reciprocal `1/x` substitutions, one-sided
//! `ExpLogLift` limits (`0^0`, `inf^0`), and `0*inf` / `inf/inf` L'Hopital limits.
#![forbid(unsafe_code)]

use crate::ast::{Domain, Expr, FuncKind, LimitDir, MathConst, SymbolId};
use crate::num::Rat;

use super::calc_step_support::is_zero;
use super::calc_support::{Ctx, LimitParts};
use super::limit_log_pow_inf::eval_compositional_inf_tcb;
use super::{
    calc_deriv_equiv, diff, eval, exact_eval, limit_asym_dom, limit_infinity, limit_param,
    limit_param_dom, limit_taylor, trig_equiv,
};

fn equiv(a: &Expr, b: &Expr, dom: &Domain) -> bool {
    eval::eval_diff_is_zero(a, b)
        || trig_equiv::equivalent(a, b)
        || calc_deriv_equiv::equivalent_in_domain(a, b, dom)
}

fn is_zero_at(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    if point.is_pos_infinity() || point.is_neg_infinity() {
        if let Some(val) = eval_compositional_inf_tcb(expr, var, point.is_pos_infinity(), 0)
            && equiv(&val, &Expr::int(0), &Domain::real())
        {
            return true;
        }
        return limit_asym_dom::dominant_radical_or_exp_limit(
            expr,
            var,
            point,
            &Expr::int(0),
            &Domain::real(),
        ) || limit_infinity::value_matches(expr, var, point, &Expr::int(0));
    }
    let Some(sub) = limit_param_dom::eval_defined_at_point(expr, var, point, &Domain::real())
    else {
        return false;
    };
    is_zero(&sub) || trig_equiv::equivalent(&sub, &Expr::int(0))
}

pub(super) fn diverges_pos_inf_tcb(expr: &Expr, var: &SymbolId) -> bool {
    if !expr.free_symbols().contains(var) {
        return false;
    }
    let inf = Expr::infinity();
    let parts = LimitParts {
        body: expr.clone(),
        var: var.clone(),
        point: inf.clone(),
        dir: LimitDir::Both,
    };
    if limit_infinity::grows_at_infinity(expr, var, &inf)
        || limit_asym_dom::dominant_diverges(
            &parts,
            crate::ast::DivergenceKind::PosInfinity,
            &Domain::real(),
        )
    {
        return true;
    }
    matches!(expr, Expr::Add(xs) if xs.iter().any(|x| diverges_pos_inf_tcb(x, var)))
}

fn diverges_pole_tcb(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    match expr {
        Expr::Pow(b, e) if exact_eval::constant_rational(e).is_some_and(|r| r.is_negative()) => {
            is_zero_at(b, var, point)
        }
        Expr::Pow(b, e) if exact_eval::constant_rational(e).is_some_and(|r| r.is_positive()) => {
            diverges_pole_tcb(b, var, point)
        }
        Expr::Func(FuncKind::Cot, args) if args.len() == 1 => {
            is_zero_at(&Expr::func(FuncKind::Sin, args.clone()), var, point)
        }
        Expr::Func(FuncKind::Tan, args) if args.len() == 1 => {
            is_zero_at(&Expr::func(FuncKind::Cos, args.clone()), var, point)
        }
        Expr::Mul(xs) => {
            xs.iter().any(|x| diverges_pole_tcb(x, var, point))
                && !xs.iter().any(|x| is_zero_at(x, var, point))
        }
        _ => false,
    }
}

fn diverges_log_tcb(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            if point.is_pos_infinity() {
                return diverges_pos_inf_tcb(&args[0], var);
            }
            is_zero_at(&args[0], var, point) || diverges_pole_tcb(&args[0], var, point)
        }
        Expr::Pow(b, e) if exact_eval::constant_rational(e).is_some_and(|r| r.is_positive()) => {
            diverges_log_tcb(b, var, point)
        }
        Expr::Add(xs) => xs.iter().any(|x| diverges_log_tcb(x, var, point)),
        Expr::Mul(xs) => {
            xs.iter().any(|x| diverges_log_tcb(x, var, point))
                && !xs.iter().any(|x| is_zero_at(x, var, point))
        }
        _ => false,
    }
}

/// Checks whether `base` is strictly positive on side `dir` approaching `point`.
pub(super) fn base_positive_one_sided(
    base: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> bool {
    if point.is_pos_infinity() {
        return diverges_pos_inf_tcb(base, var);
    }
    let pi_half = Expr::mul(vec![Expr::rat(1, 2), Expr::Const(MathConst::Pi)]);
    match (dir, base) {
        (LimitDir::Right, Expr::Symbol(s)) if s == var && is_zero(point) => true,
        (LimitDir::Right, Expr::Func(FuncKind::Sin | FuncKind::Asin | FuncKind::Cot, args))
            if args == &[Expr::Symbol(var.clone())] && is_zero(point) =>
        {
            true
        }
        (LimitDir::Left, Expr::Func(FuncKind::Tan, args))
            if args == &[Expr::Symbol(var.clone())] && trig_equiv::equivalent(point, &pi_half) =>
        {
            true
        }
        (LimitDir::Left | LimitDir::Right, _) if is_zero_at(base, var, point) => {
            let Ok(d) = diff::differentiate(base, var) else {
                return false;
            };
            let Some(sub) = limit_param_dom::eval_defined_at_point(&d, var, point, &Domain::real())
            else {
                return false;
            };
            let Some(val) = exact_eval::constant_expr_value(&sub) else {
                return false;
            };
            match dir {
                LimitDir::Right => val.sign_real().ok() == Some(core::cmp::Ordering::Greater),
                LimitDir::Left => val.sign_real().ok() == Some(core::cmp::Ordering::Less),
                LimitDir::Both => false,
            }
        }
        _ => false,
    }
}

/// Checks whether `num / den` is `0/0` or `inf/inf` at `point` (including one-sided).
pub(super) fn one_sided_indeterminate(
    num: &Expr,
    den: &Expr,
    var: &SymbolId,
    point: &Expr,
) -> bool {
    if is_zero_at(num, var, point) && is_zero_at(den, var, point) {
        return true;
    }
    let num_inf = if point.is_pos_infinity() {
        diverges_pos_inf_tcb(num, var) || diverges_log_tcb(num, var, point)
    } else {
        diverges_log_tcb(num, var, point) || diverges_pole_tcb(num, var, point)
    };
    let den_inf = if point.is_pos_infinity() {
        diverges_pos_inf_tcb(den, var) || diverges_log_tcb(den, var, point)
    } else {
        diverges_log_tcb(den, var, point) || diverges_pole_tcb(den, var, point)
    };
    num_inf && den_inf
}

/// True when `g` maps `+inf` to `0^+` via `c / x` (`c > 0`).
pub(super) fn is_pos_inf_reciprocal_subst(
    before_point: &Expr,
    before_dir: LimitDir,
    after_point: &Expr,
    after_dir: LimitDir,
    g: &Expr,
    before_var: &SymbolId,
) -> bool {
    before_point.is_pos_infinity()
        && before_dir == LimitDir::Both
        && is_zero(after_point)
        && after_dir == LimitDir::Right
        && matches!(
            g,
            Expr::Pow(b, e)
                if matches!(b.as_ref(), Expr::Symbol(s) if s == before_var)
                    && exact_eval::constant_rational(e) == Some(Rat::from_i64(-1))
        )
}

fn subst_inv_clean_tcb(expr: &Expr, var: &SymbolId, t: &Expr) -> Expr {
    match expr {
        Expr::Symbol(s) if s == var => Expr::pow(t.clone(), Expr::int(-1)),
        Expr::Pow(b, e) if matches!(b.as_ref(), Expr::Symbol(s) if s == var) => {
            if let Some(r) = exact_eval::constant_rational(e) {
                let neg = r.neg_val();
                if neg.is_one() {
                    return t.clone();
                }
                return Expr::pow(t.clone(), Expr::Rat(neg));
            }
            Expr::pow(
                Expr::pow(t.clone(), Expr::int(-1)),
                subst_inv_clean_tcb(e, var, t),
            )
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| subst_inv_clean_tcb(x, var, t)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| subst_inv_clean_tcb(x, var, t)).collect()),
        Expr::Pow(b, e) => Expr::pow(
            subst_inv_clean_tcb(b, var, t),
            subst_inv_clean_tcb(e, var, t),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter()
                .map(|x| subst_inv_clean_tcb(x, var, t))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn verify_pos_inf_direct(
    ctx: &Ctx<'_>,
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    claimed: &Expr,
    depth: usize,
) -> bool {
    let dom = ctx.active_domain;
    if limit_infinity::value_matches(body, var, point, claimed)
        || limit_asym_dom::dominant_radical_or_exp_limit(body, var, point, claimed, dom)
        || eval_compositional_inf_tcb(body, var, true, 0).is_some_and(|v| equiv(&v, claimed, dom))
    {
        return true;
    }
    let t_var = SymbolId::new(if var.as_str() == "t" { "u" } else { "t" });
    if !body.free_symbols().contains(&t_var) {
        let sub = subst_inv_clean_tcb(body, var, &Expr::Symbol(t_var.clone()));
        return verify_body_limit(
            ctx,
            &sub,
            &t_var,
            &Expr::int(0),
            LimitDir::Right,
            claimed,
            depth + 1,
        );
    }
    false
}

fn verify_body_limit(
    ctx: &Ctx<'_>,
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    claimed: &Expr,
    depth: usize,
) -> bool {
    if depth > 2 {
        return false;
    }
    let dom = ctx.active_domain;
    if !body.free_symbols().contains(var) {
        return limit_param_dom::is_defined_at_point(body, dom, 0) && equiv(body, claimed, dom);
    }
    if point.is_pos_infinity() {
        if verify_pos_inf_direct(ctx, body, var, point, claimed, depth) {
            return true;
        }
    } else if limit_param_dom::eval_defined_at_point(body, var, point, dom)
        .is_some_and(|sub| equiv(&sub, claimed, dom))
        || limit_taylor::laurent_limit_matches(body, var, point, claimed)
        || limit_param::symbolic_lhopital(ctx, body, var, point, dir, claimed)
    {
        return true;
    }
    let Some((num, den)) = split_for_lhopital(body, var, point) else {
        return false;
    };
    if !one_sided_indeterminate(&num, &den, var, point) {
        return false;
    }
    let (Ok(dn), Ok(dd)) = (
        diff::differentiate(&num, var),
        diff::differentiate(&den, var),
    ) else {
        return false;
    };
    !is_zero(&dd)
        && verify_body_limit(
            ctx,
            &Expr::mul(vec![dn, Expr::pow(dd, Expr::int(-1))]),
            var,
            point,
            dir,
            claimed,
            depth + 1,
        )
}

fn unwrap_trivial_pow1(expr: Expr) -> Expr {
    match expr {
        Expr::Mul(mut xs) if xs.len() == 1 => unwrap_trivial_pow1(xs.remove(0)),
        Expr::Pow(b, e) if exact_eval::constant_rational(&e) == Some(Rat::one()) => {
            unwrap_trivial_pow1(*b)
        }
        other => other,
    }
}

fn split_for_lhopital(body: &Expr, var: &SymbolId, point: &Expr) -> Option<(Expr, Expr)> {
    if let Some((n, d)) = limit_infinity::split_quotient(body) {
        let (n, d) = (unwrap_trivial_pow1(n), unwrap_trivial_pow1(d));
        if one_sided_indeterminate(&n, &d, var, point) {
            return Some((n, d));
        }
    }
    let Expr::Mul(factors) = body else {
        return None;
    };
    let (mut logs, mut zeros, mut rest) = (Vec::new(), Vec::new(), Vec::new());
    for f in factors {
        if diverges_log_tcb(f, var, point) {
            logs.push(f.clone());
        } else if is_zero_at(f, var, point) {
            zeros.push(f.clone());
        } else {
            rest.push(f.clone());
        }
    }
    if logs.is_empty() || zeros.is_empty() {
        return None;
    }
    rest.extend(logs);
    let num = if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::mul(rest)
    };
    let z = if zeros.len() == 1 {
        zeros.remove(0)
    } else {
        Expr::mul(zeros)
    };
    Some((num, Expr::pow(z, Expr::int(-1))))
}

/// Independently verifies finite limits produced by `limits_log_pow`.
pub(super) fn matches(ctx: &Ctx<'_>, parts: &LimitParts, claimed: &Expr) -> bool {
    let dom = ctx.active_domain;
    if !limit_param_dom::is_real_domain(dom)
        || !limit_param_dom::is_defined_at_point(claimed, dom, 0)
    {
        return false;
    }
    if let Expr::Pow(base, exp) = &parts.body
        && base.free_symbols().contains(&parts.var)
        && exp.free_symbols().contains(&parts.var)
        && base_positive_one_sided(base, &parts.var, &parts.point, parts.dir)
    {
        let inner = Expr::mul(vec![exp.as_ref().clone(), Expr::ln(base.as_ref().clone())]);
        let log_claimed = Expr::ln(claimed.clone());
        let expected_exp = if equiv(claimed, &Expr::int(1), dom) {
            Expr::int(0)
        } else if equiv(claimed, &Expr::Const(MathConst::E), dom) {
            Expr::int(1)
        } else if equiv(
            claimed,
            &Expr::pow(Expr::Const(MathConst::E), Expr::int(-1)),
            dom,
        ) {
            Expr::int(-1)
        } else if let Expr::Pow(b, e) = claimed
            && matches!(b.as_ref(), Expr::Const(MathConst::E))
        {
            e.as_ref().clone()
        } else {
            log_claimed
        };
        if verify_body_limit(
            ctx,
            &inner,
            &parts.var,
            &parts.point,
            parts.dir,
            &expected_exp,
            0,
        ) {
            return true;
        }
    }
    verify_body_limit(
        ctx,
        &parts.body,
        &parts.var,
        &parts.point,
        parts.dir,
        claimed,
        0,
    )
}
