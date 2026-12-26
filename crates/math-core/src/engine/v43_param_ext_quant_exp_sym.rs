//! Family D3 Part 4b: Symmetric cosh-exponential `exists` and palindromic
//! `sqrt(x)/(1+x)` existential quantifiers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::assemble_intervals;
use super::v43_param_ext_quant_ext::replace_exact;
use super::v43_param_ext_util::{
    as_i64, certified_uni_roots, diff_expr, func_call_args, mp_to_uni, sort_surds, subst_expr,
    surd_cell_samples,
};

pub(super) fn try_exp_sym_quant(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    try_sym_exp_cosh_exists(input, tv).or_else(|| try_sqrt_frac_exists(input, tv))
}

fn try_sym_exp_cosh_exists(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (b_var, param, diff) = parse_cosh_exists(input, tv)?;
    let u_sym = SymbolId::new("__cu");
    for base in [2_i64, 3, 5, 7] {
        let Some(mp) = rewrite_cosh_exp(&diff, &b_var, &u_sym, base) else {
            continue;
        };
        if mp.degree_in(&u_sym) != 2 || !mp.coeffs_in(&u_sym).get(&1).is_none_or(MultiPoly::is_zero)
        {
            continue;
        }
        let cs = mp.coeffs_in(&u_sym);
        let a = mp_to_uni(cs.get(&2)?, &param)?;
        let c = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
        return Some((param, solve_cosh_u2_ge_4(&a, &c)?));
    }
    None
}

fn parse_cosh_exists(input: &Expr, tv: Option<&SymbolId>) -> Option<(SymbolId, SymbolId, Expr)> {
    let (exp_p, core) = match input {
        Expr::System(items) if items.len() == 2 => {
            let [Expr::Symbol(p), sr] = func_call_args(&items[0], "set_in", 2)? else {
                return None;
            };
            func_call_args(sr, "set_R", 1)?;
            (Some(p.clone()), &items[1])
        }
        other => (None, other),
    };
    let [bb, Expr::Rel(RelOp::Eq, el, er)] = func_call_args(core, "exists_rel", 2)? else {
        return None;
    };
    let [Expr::Symbol(b_var), sr] = func_call_args(bb, "set_in", 2)? else {
        return None;
    };
    func_call_args(sr, "set_R", 1)?;
    let diff = diff_expr(el, er);
    let mut syms = diff.free_symbols();
    syms.remove(b_var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if exp_p.as_ref().is_some_and(|p| p != &param) || tv.is_some_and(|t| t != &param) {
        return None;
    }
    Some((b_var.clone(), param, diff))
}

fn solve_cosh_u2_ge_4(a: &UniPoly, c: &UniPoly) -> Option<Vec<Interval>> {
    let at4 = a
        .checked_scale(&Rat::from_i64(4))
        .ok()?
        .checked_add(c)
        .ok()?;
    let mut crit = Vec::new();
    for cp in [a, c, &at4] {
        crit.extend(certified_uni_roots(cp)?);
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let check = |pv: &QuadSurd| -> Option<bool> {
        let (av, cv) = (a.eval_surd(pv).ok()?, c.eval_surd(pv).ok()?);
        if av.is_zero() {
            return Some(cv.is_zero());
        }
        let w = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&cv)
            .ok()?
            .checked_div(&av)
            .ok()?;
        Some(w.cmp_real(&four).ok()? != Ordering::Less)
    };
    let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn rewrite_cosh_exp(expr: &Expr, var: &SymbolId, u_sym: &SymbolId, base: i64) -> Option<MultiPoly> {
    let t_sym = SymbolId::new("__ct");
    let s4 = subst_cosh_powers(expr, var, &t_sym, base);
    if s4.free_symbols().contains(var) {
        return None;
    }
    let (num, den) = extract_multivar_rational(&s4).ok()??;
    if den != MultiPoly::var(t_sym.clone()).checked_pow(2).ok()? || num.degree_in(&t_sym) != 4 {
        return None;
    }
    let cs = num.coeffs_in(&t_sym);
    let c4 = cs.get(&4)?;
    let c0 = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let c3 = cs.get(&3).cloned().unwrap_or_else(MultiPoly::zero);
    let c1 = cs.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let c2 = cs.get(&2).cloned().unwrap_or_else(MultiPoly::zero);
    if *c4 != c0 || c3 != c1 {
        return None;
    }
    let u = MultiPoly::var(u_sym.clone());
    let u2_m2 = u
        .checked_pow(2)
        .ok()?
        .checked_sub(&MultiPoly::constant(Rat::from_i64(2)))
        .ok()?;
    c4.checked_mul(&u2_m2)
        .ok()?
        .checked_add(&c3.checked_mul(&u).ok()?)
        .ok()?
        .checked_add(&c2)
        .ok()
}

fn subst_cosh_powers(expr: &Expr, var: &SymbolId, t_sym: &SymbolId, base: i64) -> Expr {
    let neg_v = Expr::mul(vec![Expr::int(-1), Expr::Symbol(var.clone())]);
    let t = Expr::Symbol(t_sym.clone());
    let s1 = replace_exact(
        expr,
        &Expr::pow(Expr::int(base), Expr::Symbol(var.clone())),
        &t,
    );
    let s2 = replace_exact(
        &s1,
        &Expr::pow(Expr::int(base), neg_v.clone()),
        &Expr::pow(t.clone(), Expr::int(-1)),
    );
    let s3 = replace_exact(
        &s2,
        &Expr::pow(Expr::int(base * base), Expr::Symbol(var.clone())),
        &Expr::pow(t.clone(), Expr::int(2)),
    );
    replace_exact(
        &s3,
        &Expr::pow(Expr::int(base * base), neg_v),
        &Expr::pow(t, Expr::int(-2)),
    )
}

/// `exists x >= 0: a(p)*(x/(1+x)^2) + b(p)*(sqrt(x)/(1+x)) + c(p) = 0`.
fn try_sqrt_frac_exists(input: &Expr, tv: Option<&SymbolId>) -> Option<(SymbolId, Vec<Interval>)> {
    let [Expr::Rel(RelOp::Ge, xl, xr), Expr::Rel(RelOp::Eq, el, er)] =
        func_call_args(input, "exists_rel", 2)?
    else {
        return None;
    };
    let (Expr::Symbol(x), Some(0)) = (xl.as_ref(), as_i64(xr)) else {
        return None;
    };
    let diff = diff_expr(el, er);
    let mut syms = diff.free_symbols();
    syms.remove(x);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    let (a, b, c) = extract_palindromic_sqrt_quad(&diff, x, &param)?;
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let at_h = a
        .checked_scale(&Rat::new(Int::one(), Int::from_i64(4)).ok()?)
        .ok()?
        .checked_add(&b.checked_scale(&half).ok()?)
        .ok()?
        .checked_add(&c)
        .ok()?;
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &a.checked_mul(&c)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let mut crit = Vec::new();
    for cp in [&a, &b, &c, &at_h, &disc] {
        crit.extend(certified_uni_roots(cp)?);
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let (z_s, h_s) = (QuadSurd::from_rat(&Rat::zero()), QuadSurd::from_rat(&half));
    let check = |pv: &QuadSurd| quad_has_root_in_cc(&a, &b, &c, &disc, pv, &z_s, &h_s);
    let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
    Some((param, assemble_intervals(&crit, &open_h, &pt_h)?))
}

/// Replaces `sqrt(x) -> s`, `x -> s^2` and extracts `a*s^2 + b*s*(1+s^2) + c*(1+s^2)^2`.
fn extract_palindromic_sqrt_quad(
    diff: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let s = SymbolId::new("__sfs");
    let sqrt_x = Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(x.clone())]);
    let s1 = replace_exact(diff, &sqrt_x, &Expr::Symbol(s.clone()));
    let s2 = subst_expr(&s1, x, &Expr::pow(Expr::Symbol(s.clone()), Expr::int(2)));
    if s2.free_symbols().contains(x) {
        return None;
    }
    let (mut num, den) = extract_multivar_rational(&s2).ok()??;
    let one_ps2 = MultiPoly::one()
        .checked_add(&MultiPoly::var(s.clone()).checked_pow(2).ok()?)
        .ok()?;
    let den2 = one_ps2.checked_pow(2).ok()?;
    if den == one_ps2 {
        num = num.checked_mul(&one_ps2).ok()?;
    } else if den != den2 {
        return None;
    }
    if num.degree_in(&s) > 4 {
        return None;
    }
    let cs = num.coeffs_in(&s);
    let g = |d: u32| mp_to_uni(cs.get(&d).unwrap_or(&MultiPoly::zero()), param);
    let (c0, c1, c2, c3, c4) = (g(0)?, g(1)?, g(2)?, g(3)?, g(4)?);
    if c4 != c0 || c3 != c1 {
        return None;
    }
    let a = c2
        .checked_sub(&c0.checked_scale(&Rat::from_i64(2)).ok()?)
        .ok()?;
    Some((a, c1, c0))
}

fn quad_has_root_in_cc(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    disc: &UniPoly,
    pv: &QuadSurd,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<bool> {
    let (av, bv, cv) = (
        a.eval_surd(pv).ok()?,
        b.eval_surd(pv).ok()?,
        c.eval_surd(pv).ok()?,
    );
    let z = QuadSurd::from_rat(&Rat::zero());
    if av.is_zero() {
        if bv.is_zero() {
            return Some(cv.is_zero());
        }
        let r = z.checked_sub(&cv).ok()?.checked_div(&bv).ok()?;
        return Some(
            r.cmp_real(lo).ok()? != Ordering::Less && r.cmp_real(hi).ok()? != Ordering::Greater,
        );
    }
    let dv = disc.eval_surd(pv).ok()?;
    if dv.sign_real().ok()? == Ordering::Less {
        return Some(false);
    }
    let sd = if dv.b().is_zero() {
        QuadSurd::from_sqrt_rat(dv.a()).ok()?
    } else {
        return None;
    };
    let two_a = av
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
        .ok()?;
    let nb = z.checked_sub(&bv).ok()?;
    for r in [
        nb.checked_sub(&sd).ok()?.checked_div(&two_a).ok()?,
        nb.checked_add(&sd).ok()?.checked_div(&two_a).ok()?,
    ] {
        if r.cmp_real(lo).ok()? != Ordering::Less && r.cmp_real(hi).ok()? != Ordering::Greater {
            return Some(true);
        }
    }
    Some(false)
}
