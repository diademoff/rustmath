//! Family D2 (core): Parametric optimization thresholds over compact intervals
//! (quadratic and exponential-to-quadratic).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, Interval, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::{assemble_intervals, finalize_expr_ans, finalize_param_set};
use super::v43_param_ext_opt_abs::{
    solve_coercive_abs_quad_opt, try_chebyshev_minimax, try_vieta_opt_ext,
};
use super::v43_param_ext_opt_expr::try_bare_opt_or_tuple;
use super::v43_param_ext_util::{
    as_rat, certified_uni_roots, collect_math_symbols, flip_op, func_call_args, mp_to_uni,
    rat_expr, rel_holds, sort_surds, surd_cell_samples,
};

pub(super) fn try_solve_opt(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(res) = try_opt_threshold_rel(input, opts.target_var()) {
        return Ok(Some(res));
    }
    if let Some(res) = try_bare_opt_or_tuple(input, opts.target_var()) {
        return Ok(Some(res));
    }
    if let Some(val) = try_chebyshev_minimax(input).or_else(|| try_vieta_opt_ext(input)) {
        return Ok(finalize_expr_ans(input, val));
    }
    Ok(None)
}

fn try_opt_threshold_rel(input: &Expr, opt_tv: Option<&SymbolId>) -> Option<(Solution, Report)> {
    let Expr::Rel(op, l, r) = input else {
        return None;
    };
    let (is_min, binder, body, eff_op, bound_e) = extract_opt_rel(*op, l, r)?;
    if let Some((var, lo, hi, param)) = parse_compact_opt_binder(binder, body, bound_e, opt_tv) {
        let bound_u = UniPoly::from_expr(bound_e, &param).ok()??;
        if let Some(ivs) =
            solve_compact_poly_opt_rel(is_min, &var, &param, &lo, &hi, body, eff_op, &bound_u)
        {
            return finalize_param_set(input, &param, ivs);
        }
        if let Some(ivs) =
            solve_compact_exp_opt_rel(is_min, &var, &param, &lo, &hi, body, eff_op, &bound_u)
        {
            return finalize_param_set(input, &param, ivs);
        }
    }
    if let Some((var, param)) = parse_reals_opt_binder(binder, body, bound_e, opt_tv) {
        let bound_u = UniPoly::from_expr(bound_e, &param).ok()??;
        if let Some(ivs) = solve_coercive_abs_quad_opt(is_min, &var, &param, body, eff_op, &bound_u)
        {
            return finalize_param_set(input, &param, ivs);
        }
    }
    None
}

fn extract_opt_rel<'a>(
    op: RelOp,
    l: &'a Expr,
    r: &'a Expr,
) -> Option<(bool, &'a Expr, &'a Expr, RelOp, &'a Expr)> {
    if let Some([b, f]) = func_call_args(l, "opt_min", 2) {
        return Some((true, b, f, op, r));
    }
    if let Some([b, f]) = func_call_args(l, "opt_max", 2) {
        return Some((false, b, f, op, r));
    }
    if let Some([b, f]) = func_call_args(r, "opt_min", 2) {
        return Some((true, b, f, flip_op(op), l));
    }
    if let Some([b, f]) = func_call_args(r, "opt_max", 2) {
        return Some((false, b, f, flip_op(op), l));
    }
    None
}

pub(super) fn parse_compact_opt_binder(
    binder: &Expr,
    body: &Expr,
    extra: &Expr,
    opt_tv: Option<&SymbolId>,
) -> Option<(SymbolId, UniPoly, UniPoly, SymbolId)> {
    let [Expr::Symbol(var), set_e] = func_call_args(binder, "set_in", 2)? else {
        return None;
    };
    let [lo_e, hi_e] = func_call_args(set_e, "interval_cc", 2)? else {
        return None;
    };
    let mut syms = BTreeSet::new();
    collect_math_symbols(body, &mut syms);
    collect_math_symbols(extra, &mut syms);
    collect_math_symbols(lo_e, &mut syms);
    collect_math_symbols(hi_e, &mut syms);
    syms.remove(var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if opt_tv.is_some_and(|t| t != &param) {
        return None;
    }
    let lo = UniPoly::from_expr(lo_e, &param).ok()??;
    let hi = UniPoly::from_expr(hi_e, &param).ok()??;
    Some((var.clone(), lo, hi, param))
}

fn parse_reals_opt_binder(
    binder: &Expr,
    body: &Expr,
    extra: &Expr,
    opt_tv: Option<&SymbolId>,
) -> Option<(SymbolId, SymbolId)> {
    let [Expr::Symbol(var), set_e] = func_call_args(binder, "set_in", 2)? else {
        return None;
    };
    func_call_args(set_e, "set_R", 1)?;
    let mut syms = BTreeSet::new();
    collect_math_symbols(body, &mut syms);
    collect_math_symbols(extra, &mut syms);
    syms.remove(var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if opt_tv.is_some_and(|t| t != &param) {
        return None;
    }
    Some((var.clone(), param))
}

#[allow(clippy::too_many_arguments)]
fn solve_compact_poly_opt_rel(
    is_min: bool,
    var: &SymbolId,
    param: &SymbolId,
    lo: &UniPoly,
    hi: &UniPoly,
    body: &Expr,
    op: RelOp,
    bound: &UniPoly,
) -> Option<Vec<Interval>> {
    let mp = MultiPoly::from_expr(body).ok()??;
    if mp.degree_in(var) > 2 {
        return None;
    }
    let cs = mp.coeffs_in(var);
    let c2 = mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), param)?;
    let c1 = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
    let c0 = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    let crit = quad_opt_crit_surds(&c2, &c1, &c0, lo, hi, Some(bound))?;
    let probes = surd_cell_samples(&crit)?;
    let eval_at = |p: &QuadSurd| -> Option<bool> {
        let lv = lo.eval_surd(p).ok()?;
        let hv = hi.eval_surd(p).ok()?;
        if lv.cmp_real(&hv).ok()? == Ordering::Greater {
            return Some(false);
        }
        let val = eval_quad_opt_on_iv(&c2, &c1, &c0, p, &lv, &hv, is_min)?;
        let bv = bound.eval_surd(p).ok()?;
        Some(rel_holds(op, val.cmp_real(&bv).ok()?))
    };
    let open_h = probes.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn quad_opt_crit_surds(
    c2: &UniPoly,
    c1: &UniPoly,
    c0: &UniPoly,
    lo: &UniPoly,
    hi: &UniPoly,
    bound: Option<&UniPoly>,
) -> Option<Vec<QuadSurd>> {
    let two = Rat::from_i64(2);
    let four = Rat::from_i64(4);
    let f_lo = eval_quad_poly(c2, c1, c0, lo)?;
    let f_hi = eval_quad_poly(c2, c1, c0, hi)?;
    let mut polys = vec![
        c2.clone(),
        hi.checked_sub(lo).ok()?,
        c2.checked_mul(lo)
            .ok()?
            .checked_scale(&two)
            .ok()?
            .checked_add(c1)
            .ok()?,
        c2.checked_mul(hi)
            .ok()?
            .checked_scale(&two)
            .ok()?
            .checked_add(c1)
            .ok()?,
        f_lo.checked_sub(&f_hi).ok()?,
    ];
    if let Some(b) = bound {
        polys.push(f_lo.checked_sub(b).ok()?);
        polys.push(f_hi.checked_sub(b).ok()?);
        let vert_num = c2
            .checked_mul(&c0.checked_sub(b).ok()?)
            .ok()?
            .checked_scale(&four)
            .ok()?
            .checked_sub(&c1.checked_mul(c1).ok()?)
            .ok()?;
        polys.push(vert_num);
    }
    let mut crit = Vec::new();
    for p in &polys {
        crit.extend(certified_uni_roots(p)?);
    }
    sort_surds(crit)
}

pub(super) fn eval_quad_poly(
    c2: &UniPoly,
    c1: &UniPoly,
    c0: &UniPoly,
    x: &UniPoly,
) -> Option<UniPoly> {
    let x2 = x.checked_mul(x).ok()?;
    c2.checked_mul(&x2)
        .ok()?
        .checked_add(&c1.checked_mul(x).ok()?)
        .ok()?
        .checked_add(c0)
        .ok()
}

fn eval_quad_opt_on_iv(
    c2: &UniPoly,
    c1: &UniPoly,
    c0: &UniPoly,
    p: &QuadSurd,
    lo: &QuadSurd,
    hi: &QuadSurd,
    is_min: bool,
) -> Option<QuadSurd> {
    let a = c2.eval_surd(p).ok()?;
    let b = c1.eval_surd(p).ok()?;
    let c = c0.eval_surd(p).ok()?;
    let eval_x = |x: &QuadSurd| -> Option<QuadSurd> {
        let x2 = x.checked_mul(x).ok()?;
        a.checked_mul(&x2)
            .ok()?
            .checked_add(&b.checked_mul(x).ok()?)
            .ok()?
            .checked_add(&c)
            .ok()
    };
    let mut cands = vec![eval_x(lo)?, eval_x(hi)?];
    if !a.is_zero() {
        let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
        let v = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&b)
            .ok()?
            .checked_div(&two_a)
            .ok()?;
        if v.cmp_real(lo).ok()? != Ordering::Less && v.cmp_real(hi).ok()? != Ordering::Greater {
            cands.push(eval_x(&v)?);
        }
    }
    pick_extremum(&cands, is_min)
}

pub(super) fn pick_extremum(vals: &[QuadSurd], is_min: bool) -> Option<QuadSurd> {
    let mut best = vals.first()?.clone();
    for v in vals.iter().skip(1) {
        let ord = v.cmp_real(&best).ok()?;
        if (is_min && ord == Ordering::Less) || (!is_min && ord == Ordering::Greater) {
            best = v.clone();
        }
    }
    Some(best)
}

#[allow(clippy::too_many_arguments)]
fn solve_compact_exp_opt_rel(
    is_min: bool,
    var: &SymbolId,
    param: &SymbolId,
    lo: &UniPoly,
    hi: &UniPoly,
    body: &Expr,
    op: RelOp,
    bound: &UniPoly,
) -> Option<Vec<Interval>> {
    if lo.degree().unwrap_or(0) > 0 || hi.degree().unwrap_or(0) > 0 {
        return None;
    }
    let (lo_r, hi_r) = (lo.coeff(0), hi.coeff(0));
    if !lo_r.is_integer() || !hi_r.is_integer() || lo_r > hi_r {
        return None;
    }
    let lo_i = i32::try_from(lo_r.numer().to_i64()?).ok()?;
    let hi_i = i32::try_from(hi_r.numer().to_i64()?).ok()?;
    let t_sym = SymbolId::new("__ext_et");
    for base in [2_i64, 3, 5, 7] {
        for neg_dir in [false, true] {
            let Some(rw) = rewrite_exp_in_t(body, var, &t_sym, base, neg_dir) else {
                continue;
            };
            if rw.free_symbols().contains(var) {
                continue;
            }
            let b_rat = Rat::from_i64(base);
            let (t_lo, t_hi) = if neg_dir {
                (
                    b_rat.checked_pow(-hi_i).ok()?,
                    b_rat.checked_pow(-lo_i).ok()?,
                )
            } else {
                (b_rat.checked_pow(lo_i).ok()?, b_rat.checked_pow(hi_i).ok()?)
            };
            if let Some(ivs) = solve_compact_poly_opt_rel(
                is_min,
                &t_sym,
                param,
                &UniPoly::constant(t_lo),
                &UniPoly::constant(t_hi),
                &rw,
                op,
                bound,
            ) {
                return Some(ivs);
            }
        }
    }
    None
}

/// Rewrites `(base^m)^(k*x + c)` as `base^(m*c) * t^(dir*m*k)` for `t = base^(dir*x)`.
pub(super) fn rewrite_exp_in_t(
    expr: &Expr,
    var: &SymbolId,
    t_sym: &SymbolId,
    base: i64,
    neg_dir: bool,
) -> Option<Expr> {
    if !expr.free_symbols().contains(var) {
        return Some(expr.clone());
    }
    match expr {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_exp_in_t(x, var, t_sym, base, neg_dir))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_exp_in_t(x, var, t_sym, base, neg_dir))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => rewrite_exp_pow(b, e, var, t_sym, base, neg_dir),
        _ => None,
    }
}

fn rewrite_exp_pow(
    b: &Expr,
    e: &Expr,
    var: &SymbolId,
    t_sym: &SymbolId,
    base: i64,
    neg_dir: bool,
) -> Option<Expr> {
    let m = exact_rat_base_log(&as_rat(b)?, base)?;
    let e_u = UniPoly::from_expr(e, var).ok()??;
    if e_u.degree() != Some(1) {
        return None;
    }
    let m_rat = Rat::from_i64(m);
    let shift_exp = m_rat.checked_mul(&e_u.coeff(0)).ok()?;
    let t_exp_rat = m_rat.checked_mul(&e_u.coeff(1)).ok()?;
    if !shift_exp.is_integer() || !t_exp_rat.is_integer() {
        return None;
    }
    let shift_i = i32::try_from(shift_exp.numer().to_i64()?).ok()?;
    let mut t_pow = t_exp_rat.numer().to_i64()?;
    if neg_dir {
        t_pow = -t_pow;
    }
    if !(0..=4).contains(&t_pow) {
        return None;
    }
    let scale = Rat::from_i64(base).checked_pow(shift_i).ok()?;
    let t_term = match t_pow {
        0 => Expr::int(1),
        1 => Expr::Symbol(t_sym.clone()),
        p => Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(p)),
    };
    Some(if scale.is_one() {
        t_term
    } else {
        Expr::mul(vec![rat_expr(&scale), t_term])
    })
}

pub(super) fn exact_rat_base_log(val: &Rat, base: i64) -> Option<i64> {
    if !val.is_positive() || base <= 1 {
        return None;
    }
    let b = Rat::from_i64(base);
    let mut cur = Rat::one();
    for k in 0..=6_i64 {
        if *val == cur {
            return Some(k);
        }
        if k > 0 && val.checked_recip().ok()? == cur {
            return Some(-k);
        }
        cur = cur.checked_mul(&b).ok()?;
    }
    None
}
