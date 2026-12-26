//! Family C2-deriv: Embedded `Deriv` equations & systems (`[18]`, `[20]`, `[21]`,
//! `[24]`, `[27]`, `[109]`, `[126]`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Expr, FuncKind, MathConst, MethodId, Opts, RelOp, Report, Solution, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::super::deriv_rules::differentiate;

use super::build_root_sol;
use super::common::{
    clean, const_rat, dedup_exprs, diff_expr, exact_cmp, exact_eq, poly_coeff_1, poly_const,
    rat_expr, sub_one,
};

/// Attempts to solve embedded-derivative equations and systems.
pub(super) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if !has_any_deriv(input) || matches!(input, Expr::Deriv { .. }) {
        return Ok(None);
    }
    if let Some(res) = try_solve_log_poly_deriv_eq(input, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = try_solve_trig_interval_deriv(input, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = super::deriv_ext::try_solve_second_deriv_periodic(input, opts)? {
        return Ok(Some(res));
    }
    super::deriv_ext::try_solve_tangent_system(input)
}

pub(super) fn has_any_deriv(e: &Expr) -> bool {
    matches!(e, Expr::Deriv { .. }) || e.any_child(has_any_deriv)
}

/// D1a: `d/dx(P(x)*ln(x) + Q(x)) = 0` where `gcd(A, B)` splits `A*ln(x) + B`.
fn try_solve_log_poly_deriv_eq(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((body, var)) = parse_deriv_zero_eq(input) else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|tv| tv != var) || !contains_ln_var(body, var) {
        return Ok(None);
    }
    let Ok((df, _)) = differentiate(body, var) else {
        return Ok(None);
    };
    let Some((a_poly, b_poly)) = split_ln_linear_coeffs(&df, var)? else {
        return Ok(None);
    };
    let g = a_poly.checked_gcd(&b_poly)?;
    let (a1, _) = a_poly.checked_div_rem(&g)?;
    let (b1, _) = b_poly.checked_div_rem(&g)?;
    if a1.degree() != Some(0) || b1.degree().is_some_and(|d| d > 0) {
        return Ok(None);
    }
    let Ok(exp_val) = b1.coeff(0).neg_val().checked_div(&a1.coeff(0)) else {
        return Ok(None);
    };
    let mut roots = vec![clean(&Expr::pow(
        Expr::Const(MathConst::E),
        rat_expr(&exp_val),
    ))];
    if g.degree().is_some_and(|d| d >= 1) {
        let ext = real_roots(&g)?;
        if ext.unresolved_real {
            return Ok(None);
        }
        for (rt, _) in ext.roots {
            if exact_cmp(&rt, &Expr::int(0)) == Some(Ordering::Greater) {
                roots.push(rt);
            }
        }
    }
    Ok(build_root_sol(
        input,
        var.clone(),
        dedup_exprs(roots),
        "sys_v43_side_ineq",
        MethodId::DerivStandard,
    ))
}

fn parse_deriv_zero_eq(input: &Expr) -> Option<(&Expr, &SymbolId)> {
    let Expr::Rel(RelOp::Eq, l, r) = input else {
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
        ) if const_rat(z) == Some(Rat::zero()) => Some((body.as_ref(), v)),
        (
            z,
            Expr::Deriv {
                body,
                var: Some(v),
                order: 1,
            },
        ) if const_rat(z) == Some(Rat::zero()) => Some((body.as_ref(), v)),
        _ => None,
    }
}

fn split_ln_linear_coeffs(
    df: &Expr,
    var: &SymbolId,
) -> Result<Option<(UniPoly, UniPoly)>, Unsupported> {
    let ln_sym = SymbolId::new("__ln_x");
    let Some(mp) = MultiPoly::from_expr(&replace_ln_var(df, var, &ln_sym))? else {
        return Ok(None);
    };
    if mp.degree_in(&ln_sym) != 1 {
        return Ok(None);
    }
    let cs = mp.coeffs_in(&ln_sym);
    let to_up = |deg: u32| -> Result<Option<UniPoly>, Unsupported> {
        let e = cs
            .get(&deg)
            .map(MultiPoly::to_expr)
            .unwrap_or_else(|| Expr::int(0));
        UniPoly::from_expr(&e, var)
    };
    let (Some(a_poly), Some(b_poly)) = (to_up(1)?, to_up(0)?) else {
        return Ok(None);
    };
    Ok((!a_poly.is_zero()).then_some((a_poly, b_poly)))
}

fn contains_ln_var(e: &Expr, var: &SymbolId) -> bool {
    matches!(e, Expr::Func(FuncKind::Ln, a) if a.len() == 1 && a[0] == Expr::Symbol(var.clone()))
        || e.any_child(|c| contains_ln_var(c, var))
}

fn replace_ln_var(e: &Expr, var: &SymbolId, sym: &SymbolId) -> Expr {
    if let Expr::Func(FuncKind::Ln, a) = e
        && a.len() == 1
        && a[0] == Expr::Symbol(var.clone())
    {
        return Expr::Symbol(sym.clone());
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| replace_ln_var(x, var, sym)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| replace_ln_var(x, var, sym)).collect()),
        Expr::Pow(b, ex) => Expr::pow(replace_ln_var(b, var, sym), replace_ln_var(ex, var, sym)),
        Expr::Func(k, xs) => {
            Expr::func(*k, xs.iter().map(|x| replace_ln_var(x, var, sym)).collect())
        }
        _ => e.clone(),
    }
}

/// D1b: `{d/dx(trig(x)) = 0, 0 < x, x < pi/2}` where `f'(x) = (cos x + sin x)(a + b sin x cos x)`.
fn try_solve_trig_interval_deriv(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((body, var)) = parse_trig_interval_deriv(input) else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|tv| tv != &var) {
        return Ok(None);
    }
    let simp_body = rewrite_cofunc_half_pi(body, &var);
    let Ok((df, _)) = differentiate(&simp_body, &var) else {
        return Ok(None);
    };
    let (s_sym, c_sym) = (SymbolId::new("__s"), SymbolId::new("__c"));
    let Some(mp) = MultiPoly::from_expr(&replace_sc(&df, &var, &s_sym, &c_sym))? else {
        return Ok(None);
    };
    let sum_sc = MultiPoly::var(s_sym.clone()).checked_add(&MultiPoly::var(c_sym.clone()))?;
    let Some(quot) = mp.exact_div(&sum_sc)? else {
        return Ok(None);
    };
    let Some((a, b)) = reduce_quad_sc_mod_pyth(&quot, &s_sym, &c_sym) else {
        return Ok(None);
    };
    if b.is_zero() {
        return Ok(None);
    }
    let Ok(r) = Rat::from_i64(-2)
        .checked_mul(&a)
        .and_then(|v| v.checked_div(&b))
    else {
        return Ok(None);
    };
    if !r.is_positive() || r > Rat::one() {
        return Ok(None);
    }
    let half_pi = Expr::mul(vec![Expr::rat(1, 2), Expr::Const(MathConst::Pi)]);
    let roots = if r.is_one() {
        vec![Expr::mul(vec![Expr::rat(1, 4), Expr::Const(MathConst::Pi)])]
    } else {
        let half_asin = Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::func(FuncKind::Asin, vec![rat_expr(&r)]),
        ]);
        vec![clean(&half_asin), clean(&diff_expr(&half_pi, &half_asin))]
    };
    Ok(build_root_sol(
        input,
        var,
        dedup_exprs(roots),
        "sys_v43_side_ineq",
        MethodId::DerivStandard,
    ))
}

fn parse_trig_interval_deriv(input: &Expr) -> Option<(&Expr, SymbolId)> {
    let Expr::System(items) = input else {
        return None;
    };
    if items.len() != 3 {
        return None;
    }
    let (mut deriv_eq, mut bounds) = (None, Vec::new());
    for it in items {
        if let Expr::Rel(RelOp::Eq, _, _) = it {
            let (body, v) = parse_deriv_zero_eq(it)?;
            deriv_eq = Some((body, v.clone()));
        } else {
            bounds.push(it);
        }
    }
    let (body, var) = deriv_eq?;
    is_open_0_half_pi(&bounds, &var).then_some((body, var))
}

fn is_open_0_half_pi(bounds: &[&Expr], var: &SymbolId) -> bool {
    let half_pi = Expr::mul(vec![Expr::rat(1, 2), Expr::Const(MathConst::Pi)]);
    let (mut has_lo, mut has_hi) = (false, false);
    for b in bounds {
        let Expr::Rel(op, l, r) = b else {
            return false;
        };
        let is_v = |e: &Expr| e == &Expr::Symbol(var.clone());
        match (*op, is_v(l), is_v(r)) {
            (RelOp::Gt, true, false) if const_rat(r) == Some(Rat::zero()) => has_lo = true,
            (RelOp::Lt, false, true) if const_rat(l) == Some(Rat::zero()) => has_lo = true,
            (RelOp::Lt, true, false) if exact_eq(r, &half_pi) => has_hi = true,
            (RelOp::Gt, false, true) if exact_eq(l, &half_pi) => has_hi = true,
            _ => return false,
        }
    }
    has_lo && has_hi
}

fn rewrite_cofunc_half_pi(e: &Expr, var: &SymbolId) -> Expr {
    if let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = e
        && a.len() == 1
        && is_half_pi_minus_var(&a[0], var)
    {
        let nk = if *k == FuncKind::Sin {
            FuncKind::Cos
        } else {
            FuncKind::Sin
        };
        return Expr::func(nk, vec![Expr::Symbol(var.clone())]);
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| rewrite_cofunc_half_pi(x, var)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| rewrite_cofunc_half_pi(x, var)).collect()),
        Expr::Pow(b, ex) => Expr::pow(
            rewrite_cofunc_half_pi(b, var),
            rewrite_cofunc_half_pi(ex, var),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|x| rewrite_cofunc_half_pi(x, var)).collect(),
        ),
        _ => e.clone(),
    }
}

fn is_half_pi_minus_var(arg: &Expr, var: &SymbolId) -> bool {
    let half_pi = Expr::mul(vec![Expr::rat(1, 2), Expr::Const(MathConst::Pi)]);
    let at0 = sub_one(arg, var, &Expr::int(0));
    let at1 = sub_one(arg, var, &Expr::int(1));
    exact_eq(&at0, &half_pi) && exact_eq(&diff_expr(&at1, &at0), &Expr::int(-1))
}

fn replace_sc(e: &Expr, var: &SymbolId, s: &SymbolId, c: &SymbolId) -> Expr {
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
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| replace_sc(x, var, s, c)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| replace_sc(x, var, s, c)).collect()),
        Expr::Pow(b, ex) => Expr::pow(replace_sc(b, var, s, c), replace_sc(ex, var, s, c)),
        _ => e.clone(),
    }
}

fn reduce_quad_sc_mod_pyth(mp: &MultiPoly, s: &SymbolId, c: &SymbolId) -> Option<(Rat, Rat)> {
    if !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 2) {
        return None;
    }
    let cs2 = poly_coeff_1(mp, s, 2);
    let cc2 = poly_coeff_1(mp, c, 2);
    if cs2 != cc2 || !poly_coeff_1(mp, s, 1).is_zero() || !poly_coeff_1(mp, c, 1).is_zero() {
        return None;
    }
    let a = poly_const(mp).checked_add(&cs2).ok()?;
    let b = super::common::poly_coeff_2(mp, s, c);
    Some((a, b))
}
