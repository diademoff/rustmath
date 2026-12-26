//! Independent verifier for Family D2 (Vieta): nested and system-based
//! extended Vieta optimization queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::{compare_surds, sorted_critical};
use super::v43_param_ext_verify_util::{
    v_certified_roots, v_diff_expr, v_func_args, v_mp_to_uni, v_rat_cell_samples,
};

pub(super) fn v_vieta_ext_expected(input: &Expr) -> Option<Expr> {
    v_vieta_nested_expected(input).or_else(|| v_vieta_sys_expected(input))
}

fn v_vieta_nested_expected(input: &Expr) -> Option<Expr> {
    let (is_min, is_arg, [ab, sb]) = v_parse_opt_tag(input)? else {
        return None;
    };
    let [Expr::Symbol(a), sr] = v_func_args(ab, "set_in", 2)? else {
        return None;
    };
    v_func_args(sr, "set_R", 1)?;
    let [obj_e, ew] = v_func_args(sb, "set_builder", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), Expr::System(os)] = v_func_args(ew, "eval_where", 2)? else {
        return None;
    };
    if os.len() != 2 {
        return None;
    }
    let [Expr::Symbol(y), yr] = v_func_args(&os[0], "set_in", 2)? else {
        return None;
    };
    v_func_args(yr, "set_R", 1)?;
    let Expr::System(eqs) = &os[1] else {
        return None;
    };
    if eqs.len() != 2 {
        return None;
    }
    let (su, pu, d) = v_sum_prod_or_sq(eqs, x, y, a)?;
    let ou = v_sym_vieta_obj(obj_e, x, y, &su, &pu)?;
    v_opt_poly_on_ge0(&ou, &[d], is_min, is_arg)
}

fn v_vieta_sys_expected(input: &Expr) -> Option<Expr> {
    let Expr::System(items) = input else {
        return None;
    };
    if !(2..=3).contains(&items.len()) {
        return None;
    }
    let Expr::Rel(RelOp::Eq, l, r) = &items[0] else {
        return None;
    };
    let [Expr::Symbol(x1), Expr::Symbol(x2)] = v_func_args(l, "set_list", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), Expr::Rel(RelOp::Eq, el, er)] = v_func_args(r, "set_builder", 2)? else {
        return None;
    };
    let (is_min, is_arg, [Expr::Symbol(a), obj_e]) = v_parse_opt_tag(items.last()?)? else {
        return None;
    };
    let diff = v_diff_expr(el, er);
    if let Ok(Some(mp)) = MultiPoly::from_expr(&diff)
        && mp.degree_in(x) == 2
        && mp.coeffs_in(x).get(&2).and_then(MultiPoly::as_constant) == Some(&Rat::one())
    {
        let cs = mp.coeffs_in(x);
        let bu = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), a)?;
        let cu = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), a)?;
        let disc = bu
            .checked_mul(&bu)
            .ok()?
            .checked_sub(&cu.checked_scale(&Rat::from_i64(4)).ok()?)
            .ok()?;
        let ou = v_sym_vieta_obj(obj_e, x1, x2, &bu.checked_neg().ok()?, &cu)?;
        return v_opt_poly_on_ge0(&ou, &[disc], is_min, is_arg);
    }
    v_vieta_rad_expected(&diff, x, x1, x2, a, obj_e, is_min, is_arg)
}

#[allow(clippy::too_many_arguments)]
fn v_vieta_rad_expected(
    diff: &Expr,
    x: &SymbolId,
    x1: &SymbolId,
    x2: &SymbolId,
    a: &SymbolId,
    obj_e: &Expr,
    is_min: bool,
    is_arg: bool,
) -> Option<Expr> {
    let rad = v_find_param_sqrt(diff, x)?;
    let ss = SymbolId::new("__vvsr");
    let sw = v_replace_exact(
        diff,
        &Expr::func(FuncKind::Sqrt, vec![rad.clone()]),
        &Expr::Symbol(ss.clone()),
    );
    let mp = MultiPoly::from_expr(&sw).ok()??;
    if mp.degree_in(x) != 2 || mp.coeffs_in(x).get(&2)?.as_constant() != Some(&Rat::one()) {
        return None;
    }
    let cs = mp.coeffs_in(x);
    let bmp = cs.get(&1)?;
    let cu = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), a)?;
    if bmp.degree_in(&ss) != 1 || !bmp.coeffs_in(&ss).get(&0).is_none_or(MultiPoly::is_zero) {
        return None;
    }
    let bs = v_mp_to_uni(bmp.coeffs_in(&ss).get(&1)?, a)?;
    let ru = UniPoly::from_expr(&rad, a).ok()??;
    let s2 = bs.checked_mul(&bs).ok()?.checked_mul(&ru).ok()?;
    let disc = s2
        .checked_sub(&cu.checked_scale(&Rat::from_i64(4)).ok()?)
        .ok()?;
    let obj_mp = MultiPoly::from_expr(obj_e).ok()??;
    let x12 = MultiPoly::var(x1.clone())
        .checked_pow(2)
        .ok()?
        .checked_add(&MultiPoly::var(x2.clone()).checked_pow(2).ok()?)
        .ok()?;
    if obj_mp != x12 {
        return None;
    }
    v_opt_poly_on_ge0(
        &s2.checked_sub(&cu.checked_scale(&Rat::from_i64(2)).ok()?)
            .ok()?,
        &[ru, disc],
        is_min,
        is_arg,
    )
}

fn v_parse_opt_tag(e: &Expr) -> Option<(bool, bool, &[Expr])> {
    for (t, m, a) in [
        ("opt_min", true, false),
        ("opt_max", false, false),
        ("opt_argmin", true, true),
        ("opt_argmax", false, true),
    ] {
        if let Some(args) = v_func_args(e, t, 2) {
            return Some((m, a, args));
        }
    }
    None
}

fn v_sum_prod_or_sq(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    a: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let (Expr::Rel(RelOp::Eq, l0, r0), Expr::Rel(RelOp::Eq, l1, r1)) = (&eqs[0], &eqs[1]) else {
        return None;
    };
    let p0 = MultiPoly::from_expr(&v_diff_expr(l0, r0)).ok()??;
    let p1 = MultiPoly::from_expr(&v_diff_expr(l1, r1)).ok()??;
    let (mx, my) = (MultiPoly::var(x.clone()), MultiPoly::var(y.clone()));
    let rem0 = p0.checked_sub(&mx.checked_add(&my).ok()?).ok()?;
    if rem0.degree_in(x) != 0 || rem0.degree_in(y) != 0 {
        return None;
    }
    let su = v_mp_to_uni(&rem0.checked_neg().ok()?, a)?;
    if let Some((pu, d)) = v_extract_prod_or_sq_second(&p1, &mx, &my, x, y, a, &su) {
        return Some((su, pu, d));
    }
    None
}

fn v_extract_prod_or_sq_second(
    p1: &MultiPoly,
    mx: &MultiPoly,
    my: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    a: &SymbolId,
    su: &UniPoly,
) -> Option<(UniPoly, UniPoly)> {
    let r_xy = p1.checked_sub(&mx.checked_mul(my).ok()?).ok()?;
    if r_xy.degree_in(x) == 0 && r_xy.degree_in(y) == 0 {
        let pu = v_mp_to_uni(&r_xy.checked_neg().ok()?, a)?;
        let d = su
            .checked_mul(su)
            .ok()?
            .checked_sub(&pu.checked_scale(&Rat::from_i64(4)).ok()?)
            .ok()?;
        return Some((pu, d));
    }
    let x2y2 = mx
        .checked_pow(2)
        .ok()?
        .checked_add(&my.checked_pow(2).ok()?)
        .ok()?;
    let r_sq = p1.checked_sub(&x2y2).ok()?;
    if r_sq.degree_in(x) == 0 && r_sq.degree_in(y) == 0 {
        let qu = v_mp_to_uni(&r_sq.checked_neg().ok()?, a)?;
        let s2 = su.checked_mul(su).ok()?;
        let pu = s2
            .checked_sub(&qu)
            .ok()?
            .checked_scale(&Rat::new(Int::one(), Int::from_i64(2)).ok()?)
            .ok()?;
        let d = qu
            .checked_scale(&Rat::from_i64(2))
            .ok()?
            .checked_sub(&s2)
            .ok()?;
        return Some((pu, d));
    }
    None
}

fn v_sym_vieta_obj(
    obj: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    s: &UniPoly,
    p: &UniPoly,
) -> Option<UniPoly> {
    let mp = MultiPoly::from_expr(obj).ok()??;
    if mp
        == MultiPoly::var(x.clone())
            .checked_add(&MultiPoly::var(y.clone()))
            .ok()?
    {
        return Some(s.clone());
    }
    if mp
        == MultiPoly::var(x.clone())
            .checked_mul(&MultiPoly::var(y.clone()))
            .ok()?
    {
        return Some(p.clone());
    }
    let x2y2 = MultiPoly::var(x.clone())
        .checked_pow(2)
        .ok()?
        .checked_add(&MultiPoly::var(y.clone()).checked_pow(2).ok()?)
        .ok()?;
    (mp == x2y2)
        .then(|| {
            s.checked_mul(s)
                .ok()?
                .checked_sub(&p.checked_scale(&Rat::from_i64(2)).ok()?)
                .ok()
        })
        .flatten()
}

fn v_opt_poly_on_ge0(obj: &UniPoly, doms: &[UniPoly], is_min: bool, is_arg: bool) -> Option<Expr> {
    let mut crit = v_certified_roots(&obj.derivative().ok()?)?;
    for d in doms {
        crit.extend(v_certified_roots(d)?);
    }
    let crit = sorted_critical(crit)?;
    let probes = v_rat_cell_samples(&crit)?;
    let in_dom = |pt: &QuadSurd| -> Option<bool> {
        for d in doms {
            if d.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Less {
                return Some(false);
            }
        }
        Some(true)
    };
    if in_dom(probes.first()?)? || in_dom(probes.last()?)? {
        let l = obj.leading_coeff()?;
        if obj.degree() != Some(2) || (is_min && !l.is_positive()) || (!is_min && !l.is_negative())
        {
            return None;
        }
    }
    let mut best: Option<(QuadSurd, QuadSurd)> = None;
    for pt in &crit {
        if !in_dom(pt)? {
            continue;
        }
        let val = obj.eval_surd(pt).ok()?;
        let take = match &best {
            None => true,
            Some((_, bv)) => {
                let ord = compare_surds(&val, bv)?;
                (is_min && ord == Ordering::Less) || (!is_min && ord == Ordering::Greater)
            }
        };
        if take {
            best = Some((pt.clone(), val));
        }
    }
    let (pt, val) = best?;
    Some(if is_arg { pt.to_expr() } else { val.to_expr() })
}

fn v_find_param_sqrt(e: &Expr, x: &SymbolId) -> Option<Expr> {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && !a[0].free_symbols().contains(x) => {
            Some(a[0].clone())
        }
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().find_map(|i| v_find_param_sqrt(i, x)),
        Expr::Pow(b, p) => v_find_param_sqrt(b, x).or_else(|| v_find_param_sqrt(p, x)),
        _ => None,
    }
}

fn v_replace_exact(e: &Expr, from: &Expr, to: &Expr) -> Expr {
    if e == from {
        return to.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|i| v_replace_exact(i, from, to)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|i| v_replace_exact(i, from, to)).collect()),
        Expr::Pow(b, p) => Expr::pow(v_replace_exact(b, from, to), v_replace_exact(p, from, to)),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|i| v_replace_exact(i, from, to)).collect(),
        ),
        _ => e.clone(),
    }
}
