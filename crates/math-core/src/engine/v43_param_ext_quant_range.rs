//! Family D3 Part 3b: Log-param quadratic `exists x` and `set_in(b^Q, [L, R])`
//! exponential range quantifiers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;
use crate::verify::sturm_real_root_count;

use super::v43_param_ext_build::assemble_intervals;
use super::v43_param_ext_opt::exact_rat_base_log;
use super::v43_param_ext_quant_ext::replace_exact;
use super::v43_param_ext_util::{
    as_i64, as_rat, certified_uni_roots, diff_expr, floor_surd, func_call_args, mp_to_uni,
    rel_holds, sort_surds, surd_cell_samples,
};

pub(super) fn try_quant_range(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    try_exists_quad_in_log_param(input, tv)
        .or_else(|| try_int_param_exp_range(input, tv))
        .or_else(|| try_forall_exp_rat_range(input, tv))
}

fn try_exists_quad_in_log_param(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let [
        Expr::Symbol(x),
        Expr::Rel(op @ (RelOp::Gt | RelOp::Ge), l, r),
    ] = func_call_args(input, "exists_rel", 2)?
    else {
        return None;
    };
    let diff = diff_expr(l, r);
    let (log_e, base_r, param) = find_log_y_sq(&diff, x)?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    let u_sym = SymbolId::new("__lu");
    let mp = MultiPoly::from_expr(&replace_exact(&diff, &log_e, &Expr::Symbol(u_sym.clone())))
        .ok()??;
    if mp.degree_in(x) != 2 || mp.degree_in(&param) > 0 {
        return None;
    }
    let cs = mp.coeffs_in(x);
    let a = cs.get(&2)?.as_constant()?.clone();
    if !a.is_negative() {
        return None;
    }
    let b = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &u_sym)?;
    let c = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &u_sym)?;
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &c.checked_scale(&a.checked_mul(&Rat::from_i64(4)).ok()?)
                .ok()?,
        )
        .ok()?;
    Some((param, solve_log_y_sq_disc(&disc, &base_r, *op)?))
}

fn solve_log_y_sq_disc(disc: &UniPoly, base_r: &Rat, op: RelOp) -> Option<Vec<Interval>> {
    let u_roots = certified_uni_roots(disc)?;
    let u_probes = surd_cell_samples(&u_roots)?;
    let mut y_crit = vec![QuadSurd::from_rat(&Rat::zero())];
    for ur in &u_roots {
        if !ur.b().is_zero() || !ur.a().is_integer() {
            return None;
        }
        let k = i32::try_from(ur.a().numer().to_i64()?).ok()?;
        let sy = QuadSurd::from_sqrt_rat(&base_r.checked_pow(k).ok()?).ok()?;
        y_crit.push(QuadSurd::from_rat(&Rat::zero()).checked_sub(&sy).ok()?);
        y_crit.push(sy);
    }
    let y_crit = sort_surds(y_crit)?;
    let probes = surd_cell_samples(&y_crit)?;
    let check_y = |yv: &QuadSurd| check_log_y_sq_at(disc, &u_roots, &u_probes, base_r, op, yv);
    let open_h = probes.iter().map(check_y).collect::<Option<Vec<_>>>()?;
    let pt_h = y_crit.iter().map(check_y).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&y_crit, &open_h, &pt_h)
}

fn check_log_y_sq_at(
    disc: &UniPoly,
    u_roots: &[QuadSurd],
    u_probes: &[QuadSurd],
    base_r: &Rat,
    op: RelOp,
    yv: &QuadSurd,
) -> Option<bool> {
    if yv.is_zero() {
        return Some(false);
    }
    let gt1 = *base_r > Rat::one();
    let y2 = yv.checked_mul(yv).ok()?;
    let mut idx = 0usize;
    for ur in u_roots {
        let k = i32::try_from(ur.a().numer().to_i64()?).ok()?;
        let ord = y2
            .cmp_real(&QuadSurd::from_rat(&base_r.checked_pow(k).ok()?))
            .ok()?;
        if ord == Ordering::Equal {
            return Some(rel_holds(op, disc.eval_surd(ur).ok()?.sign_real().ok()?));
        }
        if (gt1 && ord == Ordering::Greater) || (!gt1 && ord == Ordering::Less) {
            idx += 1;
        }
    }
    let up = if gt1 {
        &u_probes[idx]
    } else {
        &u_probes[u_roots.len() - idx]
    };
    Some(rel_holds(op, disc.eval_surd(up).ok()?.sign_real().ok()?))
}

fn find_log_y_sq(expr: &Expr, x: &SymbolId) -> Option<(Expr, Rat, SymbolId)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let b = as_rat(&args[1])?;
            if !b.is_positive() || b.is_one() {
                return None;
            }
            if let Expr::Pow(base, exp) = &args[0]
                && as_i64(exp) == Some(2)
                && let Expr::Symbol(y) = base.as_ref()
                && y != x
            {
                return Some((expr.clone(), b, y.clone()));
            }
            None
        }
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().find_map(|i| find_log_y_sq(i, x)),
        Expr::Pow(a, b) => find_log_y_sq(a, x).or_else(|| find_log_y_sq(b, x)),
        _ => None,
    }
}

fn try_int_param_exp_range(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (param, x, exp_e, u_hi) = parse_int_param_exp_range(input, tv)?;
    let mp = MultiPoly::from_expr(exp_e).ok()??;
    if mp.degree_in(&x) != 2 {
        return None;
    }
    let cs = mp.coeffs_in(&x);
    let c2 = cs.get(&2)?.as_constant()?.clone();
    if !c2.is_positive() {
        return None;
    }
    let c1 = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?;
    let c0 = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
    let cond = c0
        .checked_sub(&UniPoly::constant(Rat::from_i64(u_hi)))
        .ok()?
        .checked_scale(&c2.checked_mul(&Rat::from_i64(4)).ok()?)
        .ok()?
        .checked_sub(&c1.checked_mul(&c1).ok()?)
        .ok()?;
    Some((param, collect_int_nonpos_pts(&cond)?))
}

fn parse_int_param_exp_range<'a>(
    input: &'a Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, SymbolId, &'a Expr, i64)> {
    let Expr::System(items) = input else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let [Expr::Symbol(param), sz] = func_call_args(&items[0], "set_in", 2)? else {
        return None;
    };
    func_call_args(sz, "set_Z", 1)?;
    if tv.is_some_and(|t| t != param) {
        return None;
    }
    let [xb, body] = func_call_args(&items[1], "exists_rel", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), sr] = func_call_args(xb, "set_in", 2)? else {
        return None;
    };
    func_call_args(sr, "set_R", 1)?;
    let [Expr::Pow(base_e, exp_e), iv_e] = func_call_args(body, "set_in", 2)? else {
        return None;
    };
    let [lo_e, hi_e] = func_call_args(iv_e, "interval_cc", 2)? else {
        return None;
    };
    let (base_r, lo_r, hi_r) = (as_rat(base_e)?, as_rat(lo_e)?, as_rat(hi_e)?);
    if !base_r.is_positive() || base_r.is_one() || lo_r > hi_r || !hi_r.is_positive() {
        return None;
    }
    let gt1 = base_r > Rat::one();
    let ref_b = if gt1 && base_r.is_integer() {
        base_r.numer().to_i64()?
    } else if !gt1 && base_r.numer().is_one() {
        base_r.denom().to_i64()?
    } else {
        return None;
    };
    let u_hi = if gt1 {
        exact_rat_base_log(&hi_r, ref_b)?
    } else {
        -exact_rat_base_log(&lo_r, ref_b)?
    };
    Some((param.clone(), x.clone(), exp_e.as_ref(), u_hi))
}

fn collect_int_nonpos_pts(cond: &UniPoly) -> Option<Vec<Interval>> {
    let crit = certified_uni_roots(cond)?;
    let probes = surd_cell_samples(&crit)?;
    if cond.eval_surd(probes.first()?).ok()?.sign_real().ok()? != Ordering::Greater
        || cond.eval_surd(probes.last()?).ok()?.sign_real().ok()? != Ordering::Greater
    {
        return None;
    }
    let (Some(first), Some(last)) = (crit.first(), crit.last()) else {
        return Some(Vec::new());
    };
    let lo_i = floor_surd(first)?.to_i64()?.checked_sub(1)?;
    let hi_i = floor_surd(last)?.to_i64()?.checked_add(1)?;
    if hi_i - lo_i > 64 {
        return None;
    }
    let mut out = Vec::new();
    for k in lo_i..=hi_i {
        if !cond.eval_rat(&Rat::from_i64(k)).ok()?.is_positive() {
            out.push(Interval::point(Expr::int(k)));
        }
    }
    Some(out)
}

fn try_forall_exp_rat_range(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (x, param, exp_e, u_lo, u_hi) = parse_forall_exp_rat_range(input, tv)?;
    let (num, den) = extract_multivar_rational(&exp_e).ok()??;
    if den.degree_in(&param) > 0 || num.degree_in(&x) > 2 || den.degree_in(&x) != 2 {
        return None;
    }
    let den_u = UniPoly::from_expr(&den.to_expr(), &x).ok()??;
    if !den_u.leading_coeff().is_some_and(Rat::is_positive)
        || sturm_real_root_count(&den_u).ok() != Some(0)
    {
        return None;
    }
    let p_lo = num
        .checked_sub(&den.checked_scale(&Rat::from_i64(u_lo)).ok()?)
        .ok()?;
    let p_hi = den
        .checked_scale(&Rat::from_i64(u_hi))
        .ok()?
        .checked_sub(&num)
        .ok()?;
    Some((
        param.clone(),
        solve_two_quads_nonneg(&p_lo, &p_hi, &x, &param)?,
    ))
}

fn parse_forall_exp_rat_range(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, SymbolId, Expr, i64, i64)> {
    let [Expr::Symbol(x), body] = func_call_args(input, "forall_rel", 2)? else {
        return None;
    };
    let [val_e, iv_e] = func_call_args(body, "set_in", 2)? else {
        return None;
    };
    let [lo_e, hi_e] = func_call_args(iv_e, "interval_cc", 2)? else {
        return None;
    };
    let (lo_r, hi_r) = (as_rat(lo_e)?, as_rat(hi_e)?);
    let (c1, base, exp_e, c0) = parse_affine_exp(val_e, x)?;
    if !c1.is_positive() || base <= 1 {
        return None;
    }
    let (b_lo, b_hi) = (
        lo_r.checked_sub(&c0).ok()?.checked_div(&c1).ok()?,
        hi_r.checked_sub(&c0).ok()?.checked_div(&c1).ok()?,
    );
    if !b_lo.is_positive() || b_lo > b_hi {
        return None;
    }
    let (u_lo, u_hi) = (
        exact_rat_base_log(&b_lo, base)?,
        exact_rat_base_log(&b_hi, base)?,
    );
    let mut syms = exp_e.free_symbols();
    syms.remove(x);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    Some((x.clone(), param, exp_e, u_lo, u_hi))
}

fn solve_two_quads_nonneg(
    p1: &MultiPoly,
    p2: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Interval>> {
    let (a1, b1, c1) = quad_uni_in_param(p1, x, param)?;
    let (a2, b2, c2) = quad_uni_in_param(p2, x, param)?;
    let d1 = quad_disc_uni(&a1, &b1, &c1)?;
    let d2 = quad_disc_uni(&a2, &b2, &c2)?;
    let mut crit = Vec::new();
    for cp in [&a1, &a2, &d1, &d2] {
        crit.extend(certified_uni_roots(cp)?);
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let check = |pv: &QuadSurd| -> Option<bool> {
        Some(quad_nonneg_at(&a1, &b1, &c1, &d1, pv)? && quad_nonneg_at(&a2, &b2, &c2, &d2, pv)?)
    };
    let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn quad_disc_uni(a: &UniPoly, b: &UniPoly, c: &UniPoly) -> Option<UniPoly> {
    b.checked_mul(b)
        .ok()?
        .checked_sub(
            &a.checked_mul(c)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()
}

fn quad_nonneg_at(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    d: &UniPoly,
    pv: &QuadSurd,
) -> Option<bool> {
    let av = a.eval_surd(pv).ok()?;
    if av.is_zero() {
        return Some(
            b.eval_surd(pv).ok()?.is_zero()
                && c.eval_surd(pv).ok()?.sign_real().ok()? != Ordering::Less,
        );
    }
    Some(
        av.sign_real().ok()? == Ordering::Greater
            && d.eval_surd(pv).ok()?.sign_real().ok()? != Ordering::Greater,
    )
}

fn parse_affine_exp(expr: &Expr, x: &SymbolId) -> Option<(Rat, i64, Expr, Rat)> {
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut c0, mut exp_term) = (Rat::zero(), None);
    for t in terms {
        if let Some(r) = as_rat(t) {
            c0 = c0.checked_add(&r).ok()?;
        } else if exp_term.is_none() {
            exp_term = Some(t);
        } else {
            return None;
        }
    }
    let (c1, pow_e) = match exp_term? {
        p @ Expr::Pow(_, _) => (Rat::one(), p),
        Expr::Mul(fs) if fs.len() == 2 => match (as_rat(&fs[0]), &fs[1], &fs[0], as_rat(&fs[1])) {
            (Some(r), p @ Expr::Pow(_, _), _, _) | (_, _, p @ Expr::Pow(_, _), Some(r)) => (r, p),
            _ => return None,
        },
        _ => return None,
    };
    let Expr::Pow(b, e) = pow_e else { return None };
    e.free_symbols()
        .contains(x)
        .then(|| Some((c1, as_i64(b)?, e.as_ref().clone(), c0)))
        .flatten()
}

fn quad_uni_in_param(
    mp: &MultiPoly,
    x: &SymbolId,
    p: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let cs = mp.coeffs_in(x);
    Some((
        mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), p)?,
        mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), p)?,
        mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), p)?,
    ))
}
