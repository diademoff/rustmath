//! Family D2 (Vieta): Extended Vieta `opt_argmax`/`opt_argmin` over symmetric root systems.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_util::{
    certified_uni_roots, clean_expr, diff_expr, func_call_args, mp_to_uni, sort_surds,
    surd_cell_samples,
};

pub(super) fn try_vieta_opt_ext(input: &Expr) -> Option<Expr> {
    try_vieta_nested_set_builder(input).or_else(|| try_vieta_root_sys_ext(input))
}

fn try_vieta_nested_set_builder(input: &Expr) -> Option<Expr> {
    let (is_min, is_arg, [a_bind, sb]) = parse_opt_tag(input)? else {
        return None;
    };
    let [Expr::Symbol(a_sym), set_r] = func_call_args(a_bind, "set_in", 2)? else {
        return None;
    };
    func_call_args(set_r, "set_R", 1)?;
    let [obj_e, ew] = func_call_args(sb, "set_builder", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), Expr::System(outer)] = func_call_args(ew, "eval_where", 2)? else {
        return None;
    };
    if outer.len() != 2 {
        return None;
    }
    let [Expr::Symbol(y), y_set] = func_call_args(&outer[0], "set_in", 2)? else {
        return None;
    };
    func_call_args(y_set, "set_R", 1)?;
    let Expr::System(eqs) = &outer[1] else {
        return None;
    };
    if eqs.len() != 2 {
        return None;
    }
    let (s_u, p_u, dom_ge0) = extract_sum_and_prod_or_sq(eqs, x, y, a_sym)?;
    let obj_u = eval_sym_vieta_obj(obj_e, x, y, &s_u, &p_u)?;
    optimize_poly_on_ge0_list(&obj_u, &[dom_ge0], is_min, is_arg)
}

fn try_vieta_root_sys_ext(input: &Expr) -> Option<Expr> {
    let Expr::System(items) = input else {
        return None;
    };
    if !(2..=3).contains(&items.len()) {
        return None;
    }
    let Expr::Rel(RelOp::Eq, l, r) = &items[0] else {
        return None;
    };
    let [Expr::Symbol(x1), Expr::Symbol(x2)] = func_call_args(l, "set_list", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), Expr::Rel(RelOp::Eq, el, er)] = func_call_args(r, "set_builder", 2)?
    else {
        return None;
    };
    let (is_min, is_arg, [Expr::Symbol(a_sym), obj_e]) = parse_opt_tag(items.last()?)? else {
        return None;
    };
    let diff = diff_expr(el, er);
    if let Some(ans) = try_vieta_monic_quad(&diff, x, x1, x2, a_sym, obj_e, is_min, is_arg) {
        return Some(ans);
    }
    try_vieta_rad_quad(&diff, x, x1, x2, a_sym, obj_e, is_min, is_arg)
}

#[allow(clippy::too_many_arguments)]
fn try_vieta_monic_quad(
    diff: &Expr,
    x: &SymbolId,
    x1: &SymbolId,
    x2: &SymbolId,
    a_sym: &SymbolId,
    obj_e: &Expr,
    is_min: bool,
    is_arg: bool,
) -> Option<Expr> {
    let mp = MultiPoly::from_expr(diff).ok()??;
    if mp.degree_in(x) != 2 || mp.coeffs_in(x).get(&2)?.as_constant() != Some(&Rat::one()) {
        return None;
    }
    let cs = mp.coeffs_in(x);
    let b_u = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), a_sym)?;
    let c_u = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), a_sym)?;
    let disc = b_u
        .checked_mul(&b_u)
        .ok()?
        .checked_sub(&c_u.checked_scale(&Rat::from_i64(4)).ok()?)
        .ok()?;
    let obj_u = eval_sym_vieta_obj(obj_e, x1, x2, &b_u.checked_neg().ok()?, &c_u)?;
    optimize_poly_on_ge0_list(&obj_u, &[disc], is_min, is_arg)
}

#[allow(clippy::too_many_arguments)]
fn try_vieta_rad_quad(
    diff: &Expr,
    x: &SymbolId,
    x1: &SymbolId,
    x2: &SymbolId,
    a_sym: &SymbolId,
    obj_e: &Expr,
    is_min: bool,
    is_arg: bool,
) -> Option<Expr> {
    let rad_e = find_param_sqrt(diff, x)?;
    let s_sym = SymbolId::new("__vsr");
    let sw = replace_exact_expr(
        diff,
        &Expr::func(FuncKind::Sqrt, vec![rad_e.clone()]),
        &Expr::Symbol(s_sym.clone()),
    );
    let mp = MultiPoly::from_expr(&sw).ok()??;
    if mp.degree_in(x) != 2 || mp.coeffs_in(x).get(&2)?.as_constant() != Some(&Rat::one()) {
        return None;
    }
    let cs = mp.coeffs_in(x);
    let b_mp = cs.get(&1)?;
    let c_u = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), a_sym)?;
    if b_mp.degree_in(&s_sym) != 1
        || !b_mp
            .coeffs_in(&s_sym)
            .get(&0)
            .is_none_or(MultiPoly::is_zero)
    {
        return None;
    }
    let b_s = mp_to_uni(b_mp.coeffs_in(&s_sym).get(&1)?, a_sym)?;
    let rad_u = UniPoly::from_expr(&rad_e, a_sym).ok()??;
    let s2_u = b_s.checked_mul(&b_s).ok()?.checked_mul(&rad_u).ok()?;
    let disc = s2_u
        .checked_sub(&c_u.checked_scale(&Rat::from_i64(4)).ok()?)
        .ok()?;
    if MultiPoly::from_expr(obj_e).ok()?? != sum_of_squares_mp(x1, x2)? {
        return None;
    }
    let obj_u = s2_u
        .checked_sub(&c_u.checked_scale(&Rat::from_i64(2)).ok()?)
        .ok()?;
    optimize_poly_on_ge0_list(&obj_u, &[rad_u, disc], is_min, is_arg)
}

fn sum_of_squares_mp(x: &SymbolId, y: &SymbolId) -> Option<MultiPoly> {
    MultiPoly::var(x.clone())
        .checked_pow(2)
        .ok()?
        .checked_add(&MultiPoly::var(y.clone()).checked_pow(2).ok()?)
        .ok()
}

fn parse_opt_tag(expr: &Expr) -> Option<(bool, bool, &[Expr])> {
    for (tag, is_min, is_arg) in [
        ("opt_min", true, false),
        ("opt_max", false, false),
        ("opt_argmin", true, true),
        ("opt_argmax", false, true),
    ] {
        if let Some(a) = func_call_args(expr, tag, 2) {
            return Some((is_min, is_arg, a));
        }
    }
    None
}

fn extract_sum_and_prod_or_sq(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    a: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let (Expr::Rel(RelOp::Eq, l0, r0), Expr::Rel(RelOp::Eq, l1, r1)) = (&eqs[0], &eqs[1]) else {
        return None;
    };
    let p0 = MultiPoly::from_expr(&diff_expr(l0, r0)).ok()??;
    let p1 = MultiPoly::from_expr(&diff_expr(l1, r1)).ok()??;
    let x_plus_y = MultiPoly::var(x.clone())
        .checked_add(&MultiPoly::var(y.clone()))
        .ok()?;
    let rem0 = p0.checked_sub(&x_plus_y).ok()?;
    if rem0.degree_in(x) != 0 || rem0.degree_in(y) != 0 {
        return None;
    }
    let s_u = mp_to_uni(&rem0.checked_neg().ok()?, a)?;
    let xy = MultiPoly::var(x.clone())
        .checked_mul(&MultiPoly::var(y.clone()))
        .ok()?;
    let rem1_xy = p1.checked_sub(&xy).ok()?;
    if rem1_xy.degree_in(x) == 0 && rem1_xy.degree_in(y) == 0 {
        let p_u = mp_to_uni(&rem1_xy.checked_neg().ok()?, a)?;
        let d = s_u
            .checked_mul(&s_u)
            .ok()?
            .checked_sub(&p_u.checked_scale(&Rat::from_i64(4)).ok()?)
            .ok()?;
        return Some((s_u, p_u, d));
    }
    let rem1_sq = p1.checked_sub(&sum_of_squares_mp(x, y)?).ok()?;
    if rem1_sq.degree_in(x) == 0 && rem1_sq.degree_in(y) == 0 {
        let q_u = mp_to_uni(&rem1_sq.checked_neg().ok()?, a)?;
        let s2 = s_u.checked_mul(&s_u).ok()?;
        let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
        let p_u = s2.checked_sub(&q_u).ok()?.checked_scale(&half).ok()?;
        let d = q_u
            .checked_scale(&Rat::from_i64(2))
            .ok()?
            .checked_sub(&s2)
            .ok()?;
        return Some((s_u, p_u, d));
    }
    None
}

fn eval_sym_vieta_obj(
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
    if mp == sum_of_squares_mp(x, y)? {
        return s
            .checked_mul(s)
            .ok()?
            .checked_sub(&p.checked_scale(&Rat::from_i64(2)).ok()?)
            .ok();
    }
    None
}

fn optimize_poly_on_ge0_list(
    obj: &UniPoly,
    dom_polys: &[UniPoly],
    is_min: bool,
    is_arg: bool,
) -> Option<Expr> {
    let mut crit = certified_uni_roots(&obj.derivative().ok()?)?;
    for dp in dom_polys {
        crit.extend(certified_uni_roots(dp)?);
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let in_dom = |pt: &QuadSurd| -> Option<bool> {
        for dp in dom_polys {
            if dp.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Less {
                return Some(false);
            }
        }
        Some(true)
    };
    if in_dom(probes.first()?)? || in_dom(probes.last()?)? {
        let lead = obj.leading_coeff()?;
        if obj.degree() != Some(2)
            || (is_min && !lead.is_positive())
            || (!is_min && !lead.is_negative())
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
                let ord = val.cmp_real(bv).ok()?;
                (is_min && ord == Ordering::Less) || (!is_min && ord == Ordering::Greater)
            }
        };
        if take {
            best = Some((pt.clone(), val));
        }
    }
    let (pt, val) = best?;
    Some(clean_expr(if is_arg {
        pt.to_expr()
    } else {
        val.to_expr()
    }))
}

fn find_param_sqrt(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && !a[0].free_symbols().contains(x) => {
            Some(a[0].clone())
        }
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().find_map(|i| find_param_sqrt(i, x)),
        Expr::Pow(b, e) => find_param_sqrt(b, x).or_else(|| find_param_sqrt(e, x)),
        _ => None,
    }
}

fn replace_exact_expr(expr: &Expr, from: &Expr, to: &Expr) -> Expr {
    if expr == from {
        return to.clone();
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| replace_exact_expr(x, from, to)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| replace_exact_expr(x, from, to)).collect()),
        Expr::Pow(b, e) => Expr::pow(
            replace_exact_expr(b, from, to),
            replace_exact_expr(e, from, to),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|x| replace_exact_expr(x, from, to)).collect(),
        ),
        _ => expr.clone(),
    }
}
