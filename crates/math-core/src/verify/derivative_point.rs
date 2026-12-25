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
        Expr::Func(FuncKind::Asin | FuncKind::Acos | FuncKind::Atanh, v) => {
            matches!(v.as_slice(), [a] if smooth(a)? && exact_pos(&Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), Expr::pow(a.clone(), Expr::int(2))]),
            ])))
        }
        Expr::Func(FuncKind::Acosh, v) => {
            matches!(v.as_slice(), [a] if smooth(a)? && exact_pos(&Expr::add(vec![
                a.clone(),
                Expr::int(-1),
            ])))
        }
        Expr::Func(FuncKind::Abs, v) => {
            matches!(v.as_slice(), [a] if smooth(a)? && exact_nonzero(a))
        }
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

fn check_deriv_reduction(
    body: &Expr,
    x: &crate::ast::SymbolId,
    order: u8,
    afirst: &Expr,
) -> Option<bool> {
    let (target_body, expected_order) = match afirst {
        Expr::Deriv {
            body: ab,
            var: Some(ax),
            order: ao,
        } if ax == x && *ao + 1 == order => (ab.as_ref(), 1u8),
        other if order == 1 => (other, 1u8),
        other => (other, order),
    };
    let d = if expected_order == 1 {
        diff::differentiate(body, x).ok()?
    } else {
        diff::differentiate_n(body, x, expected_order).ok()?
    };
    Some(
        trig_equiv::equivalent(&d, target_body)
            || super::super::eval::eval_diff_is_zero(&d, target_body)
            || calc_deriv_equiv::equivalent_in_domain(&d, target_body, &Domain::real()),
    )
}

fn check_eval_step(before: &Expr, after: &Expr) -> Option<bool> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = before
    else {
        return None;
    };
    if name.as_str() != "eval_at" {
        return None;
    }
    let [first, v, a] = args.as_slice() else {
        return None;
    };
    let Expr::Deriv {
        body,
        var: Some(x),
        order,
    } = first
    else {
        let Expr::Symbol(sym_x) = v else {
            return None;
        };
        return Some(values_match(&substitute_expr(first, sym_x, a), after));
    };
    if *order == 0 || *order > MAX_DERIV_ORDER || *v != Expr::Symbol(x.clone()) {
        return None;
    }
    if !smooth(&substitute_expr(body, x, a))? {
        return None;
    }
    if let Expr::FuncCall {
        name: aname,
        order: 0,
        args: aargs,
    } = after
        && aname.as_str() == "eval_at"
        && let [afirst, av, aa] = aargs.as_slice()
        && av == v
        && aa == a
    {
        return check_deriv_reduction(body, x, *order, afirst);
    }
    let d = diff::differentiate_n(body, x, *order).ok()?;
    let expected_expr = substitute_expr(&d, x, a);
    let expected_val = value(a).and_then(|pt| eval_at_point(&d, x, &pt));
    Some(match (&expected_val, value(after)) {
        (Some(ev), Some(av)) => ev == &av,
        _ => values_match(&expected_expr, after),
    })
}

pub(super) fn check(ctx: &Ctx<'_>, step: &Step) -> Option<bool> {
    let Expr::FuncCall { args, order: 0, .. } = ctx.original_problem else {
        return None;
    };
    let [first, v, a] = args.as_slice() else {
        return None;
    };
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    if !matches!(first, Expr::Deriv { .. }) {
        return check_bare_eval(ctx, step, first, v, a);
    }
    if let Some(res) = check_eval_step(&step.before, &step.after) {
        return Some(res);
    }
    // Final simplification step after substitution: step.before == step.after value.
    Some(values_match(&step.before, &step.after))
}
