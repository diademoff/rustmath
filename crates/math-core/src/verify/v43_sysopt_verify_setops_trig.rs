//! Independent TCB verifier for S4 trigonometric `set_builder` projections.
//! Strict TCB isolation: independent verification primitives only.
#![forbid(unsafe_code)]

use crate::ast::{
    Bound, Confidence, Endpoint, Expr, FuncKind, Interval, MathConst, RelOp, Root, SymbolId,
};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::eval;
use super::common::{
    v_const_eq, v_const_rat, v_diff, v_flatten_items, v_flip_rel, v_func_args, v_intersect_ivs,
    v_rat_expr, v_rootset_matches, v_solve_quad_ineq,
};

pub(super) fn check_setops_trig_expr(problem: &Expr, claimed: &Expr) -> Option<Confidence> {
    let [target, cond] = v_func_args(problem, "set_builder", 2)? else {
        return None;
    };
    let ok =
        verify_log_triple(target, cond, claimed) || verify_sum_diff_prod(target, cond, claimed);
    ok.then_some(Confidence::Proved)
}

pub(super) fn check_setops_trig_roots(problem: &Expr, claimed: &[Root]) -> bool {
    let Some([target, cond]) = v_func_args(problem, "set_builder", 2) else {
        return false;
    };
    verify_cos_half(target, cond, claimed) || verify_sin2_tan(target, cond, claimed)
}

fn verify_cos_half(target: &Expr, cond: &Expr, claimed: &[Root]) -> bool {
    v_eval_cos_half(target, cond).is_some_and(|exp| v_rootset_matches(claimed, &exp))
}

fn v_eval_cos_half(target: &Expr, cond: &Expr) -> Option<Vec<Expr>> {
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
    let alpha = &syms[0];
    let hp = UniPoly::from_expr(&a[0], alpha).ok()??;
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    if hp.degree() != Some(1) || !hp.coeff(0).is_zero() || hp.coeff(1) != half {
        return None;
    }
    let Expr::System(raw) = cond else { return None };
    let items = v_flatten_items(raw);
    if items.len() != 2 {
        return None;
    }
    let (mut c1, mut c2) = (None, None);
    for it in &items {
        let (k, op, val) = v_trig_k_rel(it, alpha, FuncKind::Cos)?;
        if k == Rat::one() {
            c1 = Some((op, val));
        } else if k == Rat::from_i64(2) {
            c2 = Some((op, val));
        } else {
            return None;
        }
    }
    let ((op1, v1), (op2, v2)) = (c1?, c2?);
    let unit = Interval::new(Bound::closed(Expr::int(-1)), Bound::closed(Expr::int(1))).ok()?;
    let p1 = UniPoly::from_coeffs(vec![v1.neg_val(), Rat::one()]).ok()?;
    let p2 = UniPoly::from_coeffs(vec![
        Rat::from_i64(-1).checked_sub(&v2).ok()?,
        Rat::zero(),
        Rat::from_i64(2),
    ])
    .ok()?;
    let iv = v_intersect_ivs(
        &v_intersect_ivs(&[unit], &v_solve_quad_ineq(&p1, op1)?)?,
        &v_solve_quad_ineq(&p2, op2)?,
    )?;
    let sin2 = Rat::one()
        .checked_sub(&v_single_pt_rat(&iv)?)
        .ok()?
        .checked_div(&Rat::from_i64(2))
        .ok()?;
    (!sin2.is_negative()).then(|| v_pm_sqrt(&sin2))
}

fn verify_sin2_tan(target: &Expr, cond: &Expr, claimed: &[Root]) -> bool {
    v_eval_sin2_tan(target, cond).is_some_and(|exp| v_rootset_matches(claimed, &exp))
}

fn v_eval_sin2_tan(target: &Expr, cond: &Expr) -> Option<Vec<Expr>> {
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
    let items = v_flatten_items(raw);
    if items.len() != 2 {
        return None;
    }
    let (mut s2, mut tn) = (None, None);
    for it in &items {
        if let Some((k, op, val)) = v_trig_k_rel(it, alpha, FuncKind::Sin)
            && k == Rat::from_i64(2)
        {
            s2 = Some((op, val));
        } else if let Some((k, op, val)) = v_trig_k_rel(it, alpha, FuncKind::Tan)
            && k == Rat::one()
        {
            tn = Some((op, val));
        } else {
            return None;
        }
    }
    let ((op_s, vs), (op_t, vt)) = (s2?, tn?);
    let ps = UniPoly::from_coeffs(vec![vs.neg_val(), Rat::from_i64(2), vs.neg_val()]).ok()?;
    let pt = UniPoly::from_coeffs(vec![vt.neg_val(), Rat::one()]).ok()?;
    let iv = v_intersect_ivs(
        &v_solve_quad_ineq(&ps, op_s)?,
        &v_solve_quad_ineq(&pt, op_t)?,
    )?;
    let m2 = v_single_pt_rat(&iv)?.checked_pow(2).ok()?;
    let sin2 = m2.checked_div(&Rat::one().checked_add(&m2).ok()?).ok()?;
    Some(v_pm_sqrt(&sin2))
}

fn v_trig_k_rel(rel: &Expr, var: &SymbolId, kind: FuncKind) -> Option<(Rat, RelOp, Rat)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    for (fe, ce, uo) in [
        (l.as_ref(), r.as_ref(), *op),
        (r.as_ref(), l.as_ref(), v_flip_rel(*op)),
    ] {
        let Some(cv) = v_const_rat(ce) else { continue };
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

fn v_single_pt_rat(ivs: &[Interval]) -> Option<Rat> {
    if ivs.len() != 1 {
        return None;
    }
    let (Endpoint::Finite(lo), Endpoint::Finite(hi)) =
        (ivs[0].lower().endpoint(), ivs[0].upper().endpoint())
    else {
        return None;
    };
    (ivs[0].lower().is_inclusive() && ivs[0].upper().is_inclusive() && v_const_eq(lo, hi))
        .then(|| v_const_rat(lo))
        .flatten()
}

fn v_pm_sqrt(r: &Rat) -> Vec<Expr> {
    if r.is_zero() {
        return vec![Expr::int(0)];
    }
    let pos = Expr::func(FuncKind::Sqrt, vec![v_rat_expr(r)]);
    vec![Expr::mul(vec![Expr::int(-1), pos.clone()]), pos]
}

fn verify_log_triple(target: &Expr, cond: &Expr, claimed: &Expr) -> bool {
    v_eval_log_triple(target, cond)
        .is_some_and(|exp| v_const_eq(claimed, &Expr::int(i64::from(exp))))
}

fn v_eval_log_triple(target: &Expr, cond: &Expr) -> Option<i32> {
    let Expr::Rel(RelOp::Eq, cl, cr) = cond else {
        return None;
    };
    let syms: Vec<SymbolId> = cond.free_symbols().into_iter().collect();
    if syms.len() != 1 {
        return None;
    }
    let a = &syms[0];
    let k2 = v_rat_from_sq(&v_sin_m_cos(cl, cr, a)?)?;
    if k2.is_negative() || k2 > Rat::from_i64(2) {
        return None;
    }
    let Expr::Add(ts) = target else { return None };
    if ts.len() != 2 {
        return None;
    }
    let ((b1, arg1), (b2, arg2)) = (v_log_abs(&ts[0])?, v_log_abs(&ts[1])?);
    if !v_const_eq(&b1, &b2) {
        return None;
    }
    let base = v_const_rat(&b1)?;
    let pi_4 = Expr::mul(vec![
        v_rat_expr(&Rat::new(Int::from_i64(1), Int::from_i64(4)).ok()?),
        Expr::Const(MathConst::Pi),
    ]);
    let (ua, va) = (
        v_diff(&pi_4, &Expr::Symbol(a.clone())),
        v_diff(
            &Expr::mul(vec![Expr::int(3), Expr::Symbol(a.clone())]),
            &pi_4,
        ),
    );
    let ok = (v_is_farg(&arg1, FuncKind::Sin, &ua) && v_is_farg(&arg2, FuncKind::Cos, &va))
        || (v_is_farg(&arg2, FuncKind::Sin, &ua) && v_is_farg(&arg1, FuncKind::Cos, &va));
    if !ok {
        return None;
    }
    let s2 = k2.checked_div(&Rat::from_i64(2)).ok()?;
    let pa = s2
        .checked_mul(
            &Rat::from_i64(3)
                .checked_sub(&Rat::from_i64(4).checked_mul(&s2).ok()?)
                .ok()?,
        )
        .ok()?
        .abs();
    (-12i32..=12).find(|&k| base.checked_pow(k).ok().as_ref() == Some(&pa))
}

fn v_rat_from_sq(e: &Expr) -> Option<Rat> {
    if let Some(r) = v_const_rat(e) {
        return r.checked_mul(&r).ok();
    }
    if let Expr::Func(FuncKind::Sqrt, a) = e
        && a.len() == 1
    {
        return v_const_rat(&a[0]);
    }
    None
}

fn v_sin_m_cos(l: &Expr, r: &Expr, a: &SymbolId) -> Option<Expr> {
    let w1 = v_diff(
        &Expr::func(FuncKind::Sin, vec![Expr::Symbol(a.clone())]),
        &Expr::func(FuncKind::Cos, vec![Expr::Symbol(a.clone())]),
    );
    let w2 = v_diff(
        &Expr::func(FuncKind::Cos, vec![Expr::Symbol(a.clone())]),
        &Expr::func(FuncKind::Sin, vec![Expr::Symbol(a.clone())]),
    );
    for (se, ke) in [(l, r), (r, l)] {
        if ke.free_symbols().is_empty() && (eval::equivalent(se, &w1) || eval::equivalent(se, &w2))
        {
            return Some(ke.clone());
        }
    }
    None
}

fn v_log_abs(e: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Func(FuncKind::Log, args) = e else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let Expr::Func(FuncKind::Abs, inn) = &args[0] else {
        return None;
    };
    (inn.len() == 1).then(|| (args[1].clone(), inn[0].clone()))
}

fn v_is_farg(e: &Expr, kind: FuncKind, want: &Expr) -> bool {
    let Expr::Func(k, a) = e else { return false };
    *k == kind && a.len() == 1 && eval::equivalent(&a[0], want)
}

fn verify_sum_diff_prod(target: &Expr, cond: &Expr, claimed: &Expr) -> bool {
    v_eval_sum_diff(target, cond).is_some_and(|val| v_const_eq(claimed, &v_rat_expr(&val)))
}

fn v_eval_sum_diff(target: &Expr, cond: &Expr) -> Option<Rat> {
    let Expr::System(raw) = cond else { return None };
    let items = v_flatten_items(raw);
    let syms: Vec<SymbolId> = cond.free_symbols().into_iter().collect();
    if items.len() != 2 || syms.len() != 2 {
        return None;
    }
    let (a, b) = (&syms[0], &syms[1]);
    let (sv, cv) = v_parse_sin_sum_cos_diff(&items, a, b)?;
    let Expr::Mul(facs) = target else { return None };
    if facs.len() != 2 {
        return None;
    }
    let (s1, s2) = (v_sin_pm_cos(&facs[0], a, b)?, v_sin_pm_cos(&facs[1], a, b)?);
    if s1.0 == s2.0 || s1.1 != s2.1 {
        return None;
    }
    if s1.1 > 0 {
        cv.checked_add(&sv).ok()
    } else {
        cv.checked_sub(&sv).ok()
    }
}

fn v_parse_sin_sum_cos_diff(items: &[Expr], a: &SymbolId, b: &SymbolId) -> Option<(Rat, Rat)> {
    let (mut ss, mut cd) = (None, None);
    let apb = Expr::add(vec![Expr::Symbol(a.clone()), Expr::Symbol(b.clone())]);
    let amb = v_diff(&Expr::Symbol(a.clone()), &Expr::Symbol(b.clone()));
    let bma = v_diff(&Expr::Symbol(b.clone()), &Expr::Symbol(a.clone()));
    for it in items {
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            return None;
        };
        for (fe, ce) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
            let Some(cv) = v_const_rat(ce) else { continue };
            if cv.abs() > Rat::one() {
                return None;
            }
            if let Expr::Func(FuncKind::Sin, args) = fe
                && args.len() == 1
                && eval::equivalent(&args[0], &apb)
            {
                ss = Some(cv);
            } else if let Expr::Func(FuncKind::Cos, args) = fe
                && args.len() == 1
                && (eval::equivalent(&args[0], &amb) || eval::equivalent(&args[0], &bma))
            {
                cd = Some(cv);
            }
        }
    }
    Some((ss?, cd?))
}

fn v_sin_pm_cos(e: &Expr, a: &SymbolId, b: &SymbolId) -> Option<(usize, i8)> {
    for (idx, v) in [(0usize, a), (1, b)] {
        let sa = Expr::func(FuncKind::Sin, vec![Expr::Symbol(v.clone())]);
        let ca = Expr::func(FuncKind::Cos, vec![Expr::Symbol(v.clone())]);
        if eval::equivalent(e, &v_diff(&sa, &ca)) {
            return Some((idx, -1));
        }
        if eval::equivalent(e, &Expr::add(vec![sa, ca])) {
            return Some((idx, 1));
        }
    }
    None
}
