//! Independent TCB verifier for Family C2-deriv: embedded `Deriv` equations,
//! 2nd-deriv periodic extrema, and tangent-line multi-equation systems.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, MathConst, Obligation, RelOp, Step,
    StepKind, SymbolId, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{diff, sturm};
use super::common::{
    v_cmp, v_const_eq, v_const_rat, v_diff, v_poly_c1, v_poly_c2, v_poly_const, v_rat_expr,
    v_rootset_matches, v_sub_one,
};

pub(super) fn v_has_deriv(e: &Expr) -> bool {
    matches!(e, Expr::Deriv { .. }) || e.any_child(v_has_deriv)
}

/// Verifies embedded-deriv `PeriodicSet` and `NonlinearSystemProof` inside `check_interval`.
pub(super) fn check_interval(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || !v_has_deriv(ctx.original_problem)
        || step.kind != StepKind::Conclusion
        || step.before != *ctx.original_problem
    {
        return None;
    }
    if step.obligation == Obligation::TrigEquationProof {
        if super::deriv_ext_v::check_second_deriv_periodic(ctx) {
            return Some(Ok(Confidence::Proved));
        }
        return None;
    }
    if step.obligation == Obligation::NonlinearSystemProof {
        if super::deriv_ext_v::check_tangent_system(ctx) {
            return Some(Ok(Confidence::Proved));
        }
        return None;
    }
    None
}

/// Verifies embedded-deriv `RootSet` conclusions (`[18]`, `[109]`, `[126]`).
pub(super) fn check_roots(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real
        || !v_has_deriv(ctx.original_problem)
        || step.kind != StepKind::Conclusion
        || step.before != *ctx.original_problem
    {
        return false;
    }
    check_log_poly_deriv_eq(ctx) || check_trig_interval_deriv(ctx)
}

/// Verifies embedded-deriv `NonlinearSystemProof` inside `check_system`.
pub(super) fn check_system(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || !v_has_deriv(ctx.original_problem)
        || step.kind != StepKind::Conclusion
    {
        return None;
    }
    super::deriv_ext_v::check_tangent_system(ctx).then_some(Ok(Confidence::Proved))
}

fn check_log_poly_deriv_eq(ctx: &VerificationContext<'_>) -> bool {
    let Some((body, var)) = parse_deriv_zero_v(ctx.original_problem) else {
        return false;
    };
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    if ctx.target_vars != [var.clone()] || roots.iter().any(|rt| rt.multiplicity != 1) {
        return false;
    }
    let Some((g, exp_root)) = extract_log_deriv_factors(body, var) else {
        return false;
    };
    let Ok(pos_g) = sturm::real_root_count_above(&g, &Rat::zero()) else {
        return false;
    };
    let g_expr = g.to_expr(var);
    let exp_in_g = v_const_eq(&v_sub_one(&g_expr, var, &exp_root), &Expr::int(0));
    if roots.len() != pos_g + usize::from(!exp_in_g) {
        return false;
    }
    let mut has_exp = false;
    for (i, rt) in roots.iter().enumerate() {
        if v_cmp(&rt.expr, &Expr::int(0)) != Some(Ordering::Greater)
            || roots[i + 1..].iter().any(|o| v_const_eq(&rt.expr, &o.expr))
        {
            return false;
        }
        if v_const_eq(&rt.expr, &exp_root) {
            has_exp = true;
        } else if !v_const_eq(&v_sub_one(&g_expr, var, &rt.expr), &Expr::int(0)) {
            return false;
        }
    }
    has_exp
}

fn parse_deriv_zero_v(e: &Expr) -> Option<(&Expr, &SymbolId)> {
    let Expr::Rel(RelOp::Eq, l, r) = e else {
        return None;
    };
    match (l.as_ref(), r.as_ref()) {
        (
            Expr::Deriv {
                body,
                var: Some(v),
                order: 1,
            },
            z,
        ) if v_const_rat(z) == Some(Rat::zero()) => Some((body.as_ref(), v)),
        (
            z,
            Expr::Deriv {
                body,
                var: Some(v),
                order: 1,
            },
        ) if v_const_rat(z) == Some(Rat::zero()) => Some((body.as_ref(), v)),
        _ => None,
    }
}

fn extract_log_deriv_factors(body: &Expr, var: &SymbolId) -> Option<(UniPoly, Expr)> {
    let df = diff::differentiate(body, var).ok()?;
    let ln_sym = SymbolId::new("__vln");
    let mp = MultiPoly::from_expr(&repl_ln_v(&df, var, &ln_sym)).ok()??;
    if mp.degree_in(&ln_sym) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(&ln_sym);
    let to_up = |d: u32| -> Option<UniPoly> {
        let e = cs
            .get(&d)
            .map(MultiPoly::to_expr)
            .unwrap_or_else(|| Expr::int(0));
        UniPoly::from_expr(&e, var).ok()?
    };
    let (ap, bp) = (to_up(1)?, to_up(0)?);
    if ap.is_zero() {
        return None;
    }
    let g = ap.checked_gcd(&bp).ok()?;
    let ((a1, _), (b1, _)) = (ap.checked_div_rem(&g).ok()?, bp.checked_div_rem(&g).ok()?);
    if a1.degree() != Some(0) || b1.degree().is_some_and(|d| d > 0) {
        return None;
    }
    let ev = b1.coeff(0).neg_val().checked_div(&a1.coeff(0)).ok()?;
    Some((g, Expr::pow(Expr::Const(MathConst::E), v_rat_expr(&ev))))
}

fn repl_ln_v(e: &Expr, var: &SymbolId, sym: &SymbolId) -> Expr {
    if let Expr::Func(FuncKind::Ln, a) = e
        && a.len() == 1
        && a[0] == Expr::Symbol(var.clone())
    {
        return Expr::Symbol(sym.clone());
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| repl_ln_v(x, var, sym)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| repl_ln_v(x, var, sym)).collect()),
        Expr::Pow(b, ex) => Expr::pow(repl_ln_v(b, var, sym), repl_ln_v(ex, var, sym)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|x| repl_ln_v(x, var, sym)).collect()),
        _ => e.clone(),
    }
}

fn check_trig_interval_deriv(ctx: &VerificationContext<'_>) -> bool {
    let Some((body, var)) = parse_trig_interval_v(ctx.original_problem) else {
        return false;
    };
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    if ctx.target_vars != [var.clone()] {
        return false;
    }
    let simp = rw_cofunc_v(body, &var);
    let Ok(df) = diff::differentiate(&simp, &var) else {
        return false;
    };
    let (ss, cs) = (SymbolId::new("__vs"), SymbolId::new("__vc"));
    let Ok(Some(mp)) = MultiPoly::from_expr(&repl_sc_v(&df, &var, &ss, &cs)) else {
        return false;
    };
    let Ok(sum_sc) = MultiPoly::var(ss.clone()).checked_add(&MultiPoly::var(cs.clone())) else {
        return false;
    };
    let Ok(Some(quot)) = mp.exact_div(&sum_sc) else {
        return false;
    };
    let Some((a, b)) = red_quad_sc_v(&quot, &ss, &cs) else {
        return false;
    };
    if b.is_zero() {
        return false;
    }
    let Ok(r) = Rat::from_i64(-2)
        .checked_mul(&a)
        .and_then(|v| v.checked_div(&b))
    else {
        return false;
    };
    if !r.is_positive() || r > Rat::one() {
        return false;
    }
    let half_pi = Expr::mul(vec![Expr::rat(1, 2), Expr::Const(MathConst::Pi)]);
    let expected = if r.is_one() {
        vec![Expr::mul(vec![Expr::rat(1, 4), Expr::Const(MathConst::Pi)])]
    } else {
        let ha = Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::func(FuncKind::Asin, vec![v_rat_expr(&r)]),
        ]);
        vec![ha.clone(), v_diff(&half_pi, &ha)]
    };
    v_rootset_matches(roots, &expected)
}

fn parse_trig_interval_v(problem: &Expr) -> Option<(&Expr, SymbolId)> {
    let Expr::System(items) = problem else {
        return None;
    };
    if items.len() != 3 {
        return None;
    }
    let (mut deriv_eq, mut bounds) = (None, Vec::new());
    for it in items {
        if let Expr::Rel(RelOp::Eq, _, _) = it {
            let (body, v) = parse_deriv_zero_v(it)?;
            deriv_eq = Some((body, v.clone()));
        } else {
            bounds.push(it);
        }
    }
    let (body, var) = deriv_eq?;
    is_open_0_half_pi_v(&bounds, &var).then_some((body, var))
}

fn is_open_0_half_pi_v(bounds: &[&Expr], var: &SymbolId) -> bool {
    let half_pi = Expr::mul(vec![Expr::rat(1, 2), Expr::Const(MathConst::Pi)]);
    let (mut lo, mut hi) = (false, false);
    for b in bounds {
        let Expr::Rel(op, l, r) = b else {
            return false;
        };
        let is_v = |e: &Expr| e == &Expr::Symbol(var.clone());
        match (*op, is_v(l), is_v(r)) {
            (RelOp::Gt, true, false) if v_const_rat(r) == Some(Rat::zero()) => lo = true,
            (RelOp::Lt, false, true) if v_const_rat(l) == Some(Rat::zero()) => lo = true,
            (RelOp::Lt, true, false) if v_const_eq(r, &half_pi) => hi = true,
            (RelOp::Gt, false, true) if v_const_eq(l, &half_pi) => hi = true,
            _ => return false,
        }
    }
    lo && hi
}

fn rw_cofunc_v(e: &Expr, var: &SymbolId) -> Expr {
    if let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = e
        && a.len() == 1
        && is_half_pi_minus_v(&a[0], var)
    {
        let nk = if *k == FuncKind::Sin {
            FuncKind::Cos
        } else {
            FuncKind::Sin
        };
        return Expr::func(nk, vec![Expr::Symbol(var.clone())]);
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| rw_cofunc_v(x, var)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| rw_cofunc_v(x, var)).collect()),
        Expr::Pow(b, ex) => Expr::pow(rw_cofunc_v(b, var), rw_cofunc_v(ex, var)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|x| rw_cofunc_v(x, var)).collect()),
        _ => e.clone(),
    }
}

fn is_half_pi_minus_v(arg: &Expr, var: &SymbolId) -> bool {
    let hp = Expr::mul(vec![Expr::rat(1, 2), Expr::Const(MathConst::Pi)]);
    let a0 = v_sub_one(arg, var, &Expr::int(0));
    let a1 = v_sub_one(arg, var, &Expr::int(1));
    v_const_eq(&a0, &hp) && v_const_eq(&v_diff(&a1, &a0), &Expr::int(-1))
}

fn repl_sc_v(e: &Expr, var: &SymbolId, s: &SymbolId, c: &SymbolId) -> Expr {
    if let Expr::Func(FuncKind::Sin, a) = e
        && a.len() == 1
        && a[0] == Expr::Symbol(var.clone())
    {
        return Expr::Symbol(s.clone());
    }
    if let Expr::Func(FuncKind::Cos, a) = e
        && a.len() == 1
        && a[0] == Expr::Symbol(var.clone())
    {
        return Expr::Symbol(c.clone());
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| repl_sc_v(x, var, s, c)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| repl_sc_v(x, var, s, c)).collect()),
        Expr::Pow(b, ex) => Expr::pow(repl_sc_v(b, var, s, c), repl_sc_v(ex, var, s, c)),
        _ => e.clone(),
    }
}

fn red_quad_sc_v(mp: &MultiPoly, s: &SymbolId, c: &SymbolId) -> Option<(Rat, Rat)> {
    if !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 2) {
        return None;
    }
    let (cs2, cc2) = (v_poly_c1(mp, s, 2), v_poly_c1(mp, c, 2));
    if cs2 != cc2 || !v_poly_c1(mp, s, 1).is_zero() || !v_poly_c1(mp, c, 1).is_zero() {
        return None;
    }
    Some((
        v_poly_const(mp).checked_add(&cs2).ok()?,
        v_poly_c2(mp, s, c),
    ))
}
