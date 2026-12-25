//! Verify differentiability and point evaluation before substitution, including original denominators.
use super::super::{
    calc_deriv_equiv, diff,
    domain_check::substitute_expr,
    exact_eval::{constant_expr_value as value, eval_at_point},
    trig_equiv, trig_equiv_angles,
};
use super::{Ctx, Expr, Step};
use crate::ast::{BaseSet, Domain, FuncKind, MAX_DERIV_ORDER, MathConst};

fn reduce_pi_angle(e: &Expr) -> Expr {
    if let Some(r) = pi_coeff(e) {
        let num = r.numer();
        let den = r.denom();
        if num.is_zero() {
            return Expr::int(0);
        }
        let pi = Expr::constant(MathConst::Pi);
        if den.is_one() {
            return if num.is_one() {
                pi
            } else {
                Expr::mul(vec![Expr::Int(num), pi])
            };
        }
        return Expr::mul(vec![Expr::Rat(r), pi]);
    }
    e.clone()
}

fn pi_coeff(e: &Expr) -> Option<crate::num::Rat> {
    use crate::num::Rat;
    match e {
        Expr::Const(MathConst::Pi) => Some(Rat::one()),
        Expr::Mul(items) => {
            let mut pi_seen = false;
            let mut coeff = Rat::one();
            for item in items {
                if matches!(item, Expr::Const(MathConst::Pi)) {
                    if pi_seen {
                        return None;
                    }
                    pi_seen = true;
                } else if let Some(sub) = pi_coeff(item) {
                    if pi_seen {
                        return None;
                    }
                    pi_seen = true;
                    coeff = coeff.checked_mul(&sub).ok()?;
                } else {
                    let v = value(item)?;
                    if !v.b().is_zero() {
                        return None;
                    }
                    coeff = coeff.checked_mul(v.a()).ok()?;
                }
            }
            pi_seen.then_some(coeff)
        }
        Expr::Add(items) => {
            let mut acc = Rat::zero();
            for item in items {
                acc = acc.checked_add(&pi_coeff(item)?).ok()?;
            }
            Some(acc)
        }
        _ => None,
    }
}

fn eval_trig_reduced(e: &Expr) -> Expr {
    match e {
        Expr::Add(v) => Expr::add(v.iter().map(eval_trig_reduced).collect()),
        Expr::Mul(v) => Expr::mul(v.iter().map(eval_trig_reduced).collect()),
        Expr::Pow(b, k) => Expr::pow(eval_trig_reduced(b), eval_trig_reduced(k)),
        Expr::Func(kind, args) => {
            let reduced: Vec<Expr> = args.iter().map(eval_trig_reduced).collect();
            if let [arg] = reduced.as_slice() {
                let norm_arg = reduce_pi_angle(arg);
                if let Some(val) = trig_equiv_angles::special_value(*kind, &norm_arg) {
                    return val;
                }
                return Expr::func(*kind, vec![norm_arg]);
            }
            Expr::func(*kind, reduced)
        }
        other => other.clone(),
    }
}

fn exact_pos(e: &Expr) -> bool {
    let reduced = eval_trig_reduced(e);
    if value(&reduced)
        .and_then(|v| v.sign_real().ok())
        .is_some_and(|s| s.is_gt())
    {
        return true;
    }
    match &reduced {
        Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Add(v) => !v.is_empty() && v.iter().all(exact_pos),
        Expr::Mul(v) => !v.is_empty() && v.iter().all(exact_pos),
        Expr::Pow(b, k) => {
            exact_pos(b)
                || (exact_nonzero(b)
                    && matches!(k.as_ref(), Expr::Int(i) if i.to_i64().is_some_and(|n| n != 0 && n % 2 == 0)))
        }
        Expr::Func(FuncKind::Sqrt, v) => matches!(v.as_slice(), [a] if exact_pos(a)),
        Expr::Func(FuncKind::Cosh, v) => matches!(v.as_slice(), [a] if smooth(a) == Some(true)),
        _ => false,
    }
}

fn exact_nonzero(e: &Expr) -> bool {
    let reduced = eval_trig_reduced(e);
    if value(&reduced).is_some_and(|v| !v.is_zero()) {
        return true;
    }
    match &reduced {
        Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Mul(v) => !v.is_empty() && v.iter().all(exact_nonzero),
        Expr::Pow(b, _) => exact_nonzero(b),
        _ => exact_pos(&reduced),
    }
}

fn smooth(e: &Expr) -> Option<bool> {
    Some(match e {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Add(v) | Expr::Mul(v) => v.iter().all(|a| smooth(a) == Some(true)),
        Expr::Pow(b, k) => {
            if matches!(b.as_ref(), Expr::Const(MathConst::E | MathConst::Pi)) || exact_pos(b) {
                return Some(smooth(b)? && smooth(k)?);
            }
            matches!(k.as_ref(), Expr::Int(i) if i.is_positive() || exact_nonzero(b)) && smooth(b)?
        }
        Expr::Func(FuncKind::Sqrt, v) => matches!(v.as_slice(), [a] if smooth(a)? && exact_pos(a)),
        Expr::Func(FuncKind::Root, v) => {
            matches!(v.as_slice(), [deg, a]
                if matches!(deg, Expr::Int(d) if d.to_i64().is_some_and(|n| n >= 2))
                    && smooth(a)?
                    && exact_pos(a))
        }
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Atan
            | FuncKind::Asinh,
            v,
        ) => matches!(v.as_slice(), [a] if smooth(a)?),
        Expr::Func(FuncKind::Tan | FuncKind::Sec, v) => {
            matches!(v.as_slice(), [a] if smooth(a)? && {
                let na = reduce_pi_angle(a);
                !trig_equiv_angles::is_closed_pole(FuncKind::Tan, &na)
                    && trig_equiv_angles::special_value(FuncKind::Cos, &na)
                        .is_some_and(|c| exact_nonzero(&c))
            })
        }
        Expr::Func(FuncKind::Cot | FuncKind::Csc, v) => {
            matches!(v.as_slice(), [a] if smooth(a)? && {
                let na = reduce_pi_angle(a);
                !trig_equiv_angles::is_closed_pole(FuncKind::Cot, &na)
                    && trig_equiv_angles::special_value(FuncKind::Sin, &na)
                        .is_some_and(|s| exact_nonzero(&s))
            })
        }
        Expr::Func(FuncKind::Ln, v) => matches!(v.as_slice(), [a] if smooth(a)? && exact_pos(a)),
        _ => false,
    })
}

fn values_match(expected_expr: &Expr, claimed: &Expr) -> bool {
    let exp_red = eval_trig_reduced(expected_expr);
    let clm_red = eval_trig_reduced(claimed);
    if let (Some(e), Some(c)) = (value(&exp_red), value(&clm_red)) {
        return e == c;
    }
    trig_equiv::equivalent(expected_expr, claimed)
        || trig_equiv::equivalent(&exp_red, &clm_red)
        || calc_deriv_equiv::equivalent_in_domain(expected_expr, claimed, &Domain::real())
}

fn check_bare_eval(ctx: &Ctx<'_>, step: &Step, body: &Expr, v: &Expr, a: &Expr) -> Option<bool> {
    let Expr::Symbol(x) = v else {
        return None;
    };
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    let expected = substitute_expr(body, x, a);
    if !a.free_symbols().is_empty() {
        // Allow symbolic substitution (e.g. a = b + 1) when polynomial/rational domain holds.
        let ok = super::super::eval::eval_diff_is_zero(&expected, &step.after)
            || trig_equiv::equivalent(&expected, &step.after)
            || calc_deriv_equiv::equivalent_in_domain(&expected, &step.after, ctx.active_domain);
        return Some(ok);
    }
    if smooth(&expected) != Some(true) && value(&expected).is_none() {
        return None;
    }
    Some(values_match(&expected, &step.after))
}

pub(super) fn check(ctx: &Ctx<'_>, step: &Step) -> Option<bool> {
    let Expr::FuncCall { args, order: 0, .. } = ctx.original_problem else {
        return None;
    };
    let [first, v, a] = args.as_slice() else {
        return None;
    };
    let Expr::Deriv {
        body,
        var: Some(x),
        order,
    } = first
    else {
        return check_bare_eval(ctx, step, first, v, a);
    };
    if *order == 0
        || *order > MAX_DERIV_ORDER
        || ctx.active_domain.base_set != BaseSet::Real
        || *v != Expr::Symbol(x.clone())
        || !smooth(&substitute_expr(body, x, a))?
    {
        return None;
    }
    let d = diff::differentiate_n(body, x, *order).ok()?;
    let expected_expr = substitute_expr(&d, x, a);
    let expected_val = value(a).and_then(|pt| eval_at_point(&d, x, &pt));
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = &step.after
    {
        let [f, z, b] = args.as_slice() else {
            return None;
        };
        let deriv_eq = trig_equiv::equivalent(&d, f)
            || super::super::eval::eval_diff_is_zero(&d, f)
            || calc_deriv_equiv::equivalent_in_domain(&d, f, &Domain::real());
        let at_eq = match (
            &expected_val,
            value(a).and_then(|pt| eval_at_point(f, x, &pt)),
        ) {
            (Some(ev), Some(fv)) => ev == &fv,
            _ => values_match(&expected_expr, &substitute_expr(f, x, a)),
        };
        return Some(name.as_str() == "eval_at" && z == v && b == a && deriv_eq && at_eq);
    }
    Some(match (&expected_val, value(&step.after)) {
        (Some(ev), Some(av)) => ev == &av,
        _ => values_match(&expected_expr, &step.after),
    })
}
