//! Trigonometric `set_builder` projection solvers (S4):
//! double-angle `cos` squeeze (`[115]`), `sin(2α)/tan(α)` squeeze (`[116]`),
//! triple-angle `log|sin(pi/4-α)| + log|cos(3α-pi/4)|` (`[140]`),
//! and angle-sum/diff product (`[207]`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Bound, Endpoint, Expr, FuncKind, Interval, MathConst, RelOp, RuleId, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::common::{
    clean, const_rat, dedup_exprs, diff_expr, exact_eq, flatten_items, flip_rel, func_args,
    intersect_intervals, neg_expr, rat_expr, solve_poly_ineq, sqrt_expr,
};
use super::radabs_abs::const_log_base;
use super::setops::SetOpAns;

pub(super) fn try_solve_setops_trig(input: &Expr) -> Option<SetOpAns> {
    let [target, cond] = func_args(input, "set_builder", 2)? else {
        return None;
    };
    try_cos_half_squeeze(target, cond)
        .or_else(|| try_sin2_tan_squeeze(target, cond))
        .or_else(|| try_log_triple_angle(target, cond))
        .or_else(|| try_trig_sum_diff_prod(target, cond))
}

/// S4a: `set_builder(sin(α/2), {cos(2α) op1 c1, cos(α) op2 c2})`.
fn try_cos_half_squeeze(target: &Expr, cond: &Expr) -> Option<SetOpAns> {
    let alpha = match_sin_half_var(target)?;
    let Expr::System(raw) = cond else { return None };
    let items = flatten_items(raw);
    if items.len() != 2 {
        return None;
    }
    let (mut c1, mut c2) = (None, None);
    for it in &items {
        let (k, op, val) = match_trig_k_rel(it, &alpha, FuncKind::Cos)?;
        if k == Rat::one() {
            c1 = Some((op, val));
        } else if k == Rat::from_i64(2) {
            c2 = Some((op, val));
        } else {
            return None;
        }
    }
    let ((op1, v1), (op2, v2)) = (c1?, c2?);
    let unit = vec![Interval::new(Bound::closed(Expr::int(-1)), Bound::closed(Expr::int(1))).ok()?];
    let p1 = UniPoly::from_coeffs(vec![v1.neg_val(), Rat::one()]).ok()?;
    let p2 = UniPoly::from_coeffs(vec![
        Rat::from_i64(-1).checked_sub(&v2).ok()?,
        Rat::zero(),
        Rat::from_i64(2),
    ])
    .ok()?;
    let iv = intersect_intervals(
        &intersect_intervals(&unit, &solve_poly_ineq(&p1, op1)?)?,
        &solve_poly_ineq(&p2, op2)?,
    )?;
    let sin2 = Rat::one()
        .checked_sub(&single_point_rat(&iv)?)
        .ok()?
        .checked_div(&Rat::from_i64(2))
        .ok()?;
    if sin2.is_negative() {
        return None;
    }
    Some(SetOpAns::Roots {
        roots: pm_sqrt_rat(&sin2),
        degree: 2,
        rule: RuleId::new("sys_v43_side_ineq"),
    })
}

fn match_sin_half_var(target: &Expr) -> Option<SymbolId> {
    let Expr::Func(FuncKind::Sin, a) = target else {
        return None;
    };
    if a.len() != 1 {
        return None;
    }
    let syms: Vec<SymbolId> = a[0].free_symbols().into_iter().collect();
    if syms.len() != 1 {
        return None;
    }
    let hp = UniPoly::from_expr(&a[0], &syms[0]).ok()??;
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    (hp.degree() == Some(1) && hp.coeff(0).is_zero() && hp.coeff(1) == half)
        .then(|| syms[0].clone())
}

/// S4b: `set_builder(sin(α), {sin(2α) op1 c1, tan(α) op2 c2})`.
fn try_sin2_tan_squeeze(target: &Expr, cond: &Expr) -> Option<SetOpAns> {
    let Expr::Func(FuncKind::Sin, a) = target else {
        return None;
    };
    if a.len() != 1 {
        return None;
    }
    let Expr::Symbol(alpha) = &a[0] else {
        return None;
    };
    let Expr::System(raw) = cond else { return None };
    let items = flatten_items(raw);
    if items.len() != 2 {
        return None;
    }
    let (mut s2, mut tn) = (None, None);
    for it in &items {
        if let Some((k, op, val)) = match_trig_k_rel(it, alpha, FuncKind::Sin)
            && k == Rat::from_i64(2)
        {
            s2 = Some((op, val));
        } else if let Some((k, op, val)) = match_trig_k_rel(it, alpha, FuncKind::Tan)
            && k == Rat::one()
        {
            tn = Some((op, val));
        } else {
            return None;
        }
    }
    let ((op_s, v_s), (op_t, v_t)) = (s2?, tn?);
    let ps = UniPoly::from_coeffs(vec![v_s.neg_val(), Rat::from_i64(2), v_s.neg_val()]).ok()?;
    let pt = UniPoly::from_coeffs(vec![v_t.neg_val(), Rat::one()]).ok()?;
    let iv = intersect_intervals(&solve_poly_ineq(&ps, op_s)?, &solve_poly_ineq(&pt, op_t)?)?;
    let m0 = single_point_rat(&iv)?;
    let m2 = m0.checked_mul(&m0).ok()?;
    let sin2 = m2.checked_div(&Rat::one().checked_add(&m2).ok()?).ok()?;
    Some(SetOpAns::Roots {
        roots: pm_sqrt_rat(&sin2),
        degree: 2,
        rule: RuleId::new("sys_v43_side_ineq"),
    })
}

fn match_trig_k_rel(rel: &Expr, var: &SymbolId, kind: FuncKind) -> Option<(Rat, RelOp, Rat)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    for (fe, ce, uo) in [
        (l.as_ref(), r.as_ref(), *op),
        (r.as_ref(), l.as_ref(), flip_rel(*op)),
    ] {
        let Some(cv) = const_rat(ce) else { continue };
        let Expr::Func(k, a) = fe else { continue };
        if *k != kind || a.len() != 1 {
            continue;
        }
        let p = UniPoly::from_expr(&a[0], var).ok()??;
        if p.degree() == Some(1) && p.coeff(0).is_zero() {
            return Some((p.coeff(1), uo, cv));
        }
    }
    None
}

fn single_point_rat(ivs: &[Interval]) -> Option<Rat> {
    if ivs.len() != 1 {
        return None;
    }
    let (Endpoint::Finite(lo), Endpoint::Finite(hi)) =
        (ivs[0].lower().endpoint(), ivs[0].upper().endpoint())
    else {
        return None;
    };
    if ivs[0].lower().is_inclusive() && ivs[0].upper().is_inclusive() && exact_eq(lo, hi) {
        const_rat(lo)
    } else {
        None
    }
}

fn pm_sqrt_rat(r: &Rat) -> Vec<Expr> {
    if r.is_zero() {
        return vec![Expr::int(0)];
    }
    let pos = clean(&sqrt_expr(rat_expr(r)));
    dedup_exprs(vec![clean(&neg_expr(pos.clone())), pos])
}

/// S4c: `set_builder(log(|sin(pi/4-α)|, B) + log(|cos(3α-pi/4)|, B), sin(α)-cos(α) = K)`.
fn try_log_triple_angle(target: &Expr, cond: &Expr) -> Option<SetOpAns> {
    let Expr::Rel(RelOp::Eq, cl, cr) = cond else {
        return None;
    };
    let syms: Vec<SymbolId> = cond.free_symbols().into_iter().collect();
    if syms.len() != 1 {
        return None;
    }
    let a = &syms[0];
    let k_sq = const_rat(&clean(&Expr::pow(
        match_sin_minus_cos_eq(cl, cr, a)?,
        Expr::int(2),
    )))?;
    if k_sq.is_negative() || k_sq > Rat::from_i64(2) {
        return None;
    }
    let Expr::Add(ts) = target else { return None };
    if ts.len() != 2 {
        return None;
    }
    let ((b1, arg1), (b2, arg2)) = (match_log_abs_trig(&ts[0])?, match_log_abs_trig(&ts[1])?);
    if !exact_eq(&b1, &b2) {
        return None;
    }
    let base = const_rat(&b1)?;
    if !matches_triple_angle_args(&arg1, &arg2, a)? {
        return None;
    }
    let s2 = k_sq.checked_div(&Rat::from_i64(2)).ok()?;
    let prod = s2
        .checked_mul(
            &Rat::from_i64(3)
                .checked_sub(&Rat::from_i64(4).checked_mul(&s2).ok()?)
                .ok()?,
        )
        .ok()?
        .abs();
    let ans = const_log_base(&rat_expr(&prod), &base)?;
    Some(SetOpAns::ExprVal {
        val: rat_expr(&ans),
        rule: RuleId::new("param_v43_sys_deriv_expr"),
    })
}

fn matches_triple_angle_args(arg1: &Expr, arg2: &Expr, a: &SymbolId) -> Option<bool> {
    let pi_4 = Expr::mul(vec![
        rat_expr(&Rat::new(Int::from_i64(1), Int::from_i64(4)).ok()?),
        Expr::Const(MathConst::Pi),
    ]);
    let u_arg = diff_expr(&pi_4, &Expr::Symbol(a.clone()));
    let v_arg = diff_expr(
        &Expr::mul(vec![Expr::int(3), Expr::Symbol(a.clone())]),
        &pi_4,
    );
    Some(
        (is_func_arg(arg1, FuncKind::Sin, &u_arg, a)
            && is_func_arg(arg2, FuncKind::Cos, &v_arg, a))
            || (is_func_arg(arg2, FuncKind::Sin, &u_arg, a)
                && is_func_arg(arg1, FuncKind::Cos, &v_arg, a)),
    )
}

fn match_sin_minus_cos_eq(l: &Expr, r: &Expr, a: &SymbolId) -> Option<Expr> {
    let want = diff_expr(
        &Expr::func(FuncKind::Sin, vec![Expr::Symbol(a.clone())]),
        &Expr::func(FuncKind::Cos, vec![Expr::Symbol(a.clone())]),
    );
    let neg_want = diff_expr(
        &Expr::func(FuncKind::Cos, vec![Expr::Symbol(a.clone())]),
        &Expr::func(FuncKind::Sin, vec![Expr::Symbol(a.clone())]),
    );
    for (se, ke) in [(l, r), (r, l)] {
        if !ke.free_symbols().is_empty() {
            continue;
        }
        if exact_eq_sym_trig(se, &want) || exact_eq_sym_trig(se, &neg_want) {
            return Some(ke.clone());
        }
    }
    None
}

fn exact_eq_sym_trig(a: &Expr, b: &Expr) -> bool {
    clean(&diff_expr(a, b)) == Expr::int(0)
}

fn match_log_abs_trig(e: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Func(FuncKind::Log, args) = e else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let Expr::Func(FuncKind::Abs, inner) = &args[0] else {
        return None;
    };
    if inner.len() != 1 {
        return None;
    }
    Some((args[1].clone(), inner[0].clone()))
}

fn is_func_arg(e: &Expr, kind: FuncKind, want_arg: &Expr, var: &SymbolId) -> bool {
    let Expr::Func(k, a) = e else { return false };
    if *k != kind || a.len() != 1 {
        return false;
    }
    let d = diff_expr(&a[0], want_arg);
    let _ = var;
    clean(&d) == Expr::int(0)
}

/// S4d: `set_builder((sin α ± cos α)(sin β ± cos β), {sin(α+β)=c1, cos(α-β)=c2})`.
fn try_trig_sum_diff_prod(target: &Expr, cond: &Expr) -> Option<SetOpAns> {
    let Expr::System(raw) = cond else { return None };
    let items = flatten_items(raw);
    let syms: Vec<SymbolId> = cond.free_symbols().into_iter().collect();
    if items.len() != 2 || syms.len() != 2 {
        return None;
    }
    let (a, b) = (&syms[0], &syms[1]);
    let (s_v, c_v) = parse_sin_sum_cos_diff(&items, a, b)?;
    let Expr::Mul(facs) = target else { return None };
    if facs.len() != 2 {
        return None;
    }
    let (s1, s2) = (
        match_sin_pm_cos(&facs[0], a, b)?,
        match_sin_pm_cos(&facs[1], a, b)?,
    );
    if s1.0 == s2.0 || s1.1 != s2.1 {
        return None;
    }
    let val = if s1.1 > 0 {
        c_v.checked_add(&s_v).ok()?
    } else {
        c_v.checked_sub(&s_v).ok()?
    };
    let _ = Ordering::Equal;
    Some(SetOpAns::ExprVal {
        val: rat_expr(&val),
        rule: RuleId::new("param_v43_sys_deriv_expr"),
    })
}

fn parse_sin_sum_cos_diff(items: &[Expr], a: &SymbolId, b: &SymbolId) -> Option<(Rat, Rat)> {
    let apb = Expr::add(vec![Expr::Symbol(a.clone()), Expr::Symbol(b.clone())]);
    let amb = diff_expr(&Expr::Symbol(a.clone()), &Expr::Symbol(b.clone()));
    let bma = diff_expr(&Expr::Symbol(b.clone()), &Expr::Symbol(a.clone()));
    let (mut sin_sum, mut cos_diff) = (None, None);
    for it in items {
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            return None;
        };
        for (fe, ce) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
            let Some(cv) = const_rat(ce) else { continue };
            if cv.abs() > Rat::one() {
                return None;
            }
            if let Expr::Func(FuncKind::Sin, args) = fe
                && args.len() == 1
                && exact_eq_sym_trig(&args[0], &apb)
            {
                sin_sum = Some(cv);
            } else if let Expr::Func(FuncKind::Cos, args) = fe
                && args.len() == 1
                && (exact_eq_sym_trig(&args[0], &amb) || exact_eq_sym_trig(&args[0], &bma))
            {
                cos_diff = Some(cv);
            }
        }
    }
    Some((sin_sum?, cos_diff?))
}

fn match_sin_pm_cos(e: &Expr, a: &SymbolId, b: &SymbolId) -> Option<(usize, i8)> {
    for (idx, v) in [(0usize, a), (1, b)] {
        let sa = Expr::func(FuncKind::Sin, vec![Expr::Symbol(v.clone())]);
        let ca = Expr::func(FuncKind::Cos, vec![Expr::Symbol(v.clone())]);
        if exact_eq_sym_trig(e, &diff_expr(&sa, &ca)) {
            return Some((idx, -1));
        }
        if exact_eq_sym_trig(e, &Expr::add(vec![sa, ca])) {
            return Some((idx, 1));
        }
    }
    None
}
