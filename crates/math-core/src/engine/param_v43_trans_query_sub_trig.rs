//! Trigonometric & harmonic substitution builders with monotone-piece decomposition for Part B.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::query::{DomRange, QKind};
use super::query_sub::{TIv, TransModel, extract_poly_x_coeffs, map_opt};
use super::trig_angle::{LinAngle, unwrap_trig_lin};
use super::trig_quad_lift::{find_primary_trig_atom, replace_trig_linear, replace_trig_sq};
use super::util::{as_exact_rat, diff_expr, flip_op, mp_to_uni, tan_cot_pi_rat, trig_pi_rat};

/// Builds a polynomial-in-trig substitution model with exact monotone-piece images over `x_dom`.
pub(super) fn try_trig_sub_model(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    x_dom: &DomRange,
    param: &SymbolId,
    kind: QKind,
) -> Option<TransModel> {
    let diff = diff_expr(lhs, rhs);
    let (fk, angle) = find_primary_trig_atom(&diff, x)?;
    let t_sym = SymbolId::new("__q_trig_t");
    if x_dom.is_all_reals()
        && matches!(fk, FuncKind::Sin | FuncKind::Cos)
        && !matches!(kind, QKind::Card(..) | QKind::ExistsUnique)
        && let Some(rw) = replace_trig_sq(&diff, x, fk, &angle, &t_sym)
        && !rw.free_symbols().contains(x)
        && let Some(coeffs) = extract_poly_x_coeffs(&rw, &t_sym, param, 4)
    {
        return Some(TransModel::PolySub {
            op,
            coeffs,
            pieces: vec![TIv {
                lo: Some((QuadSurd::from_rat(&Rat::zero()), true)),
                hi: Some((QuadSurd::from_rat(&Rat::one()), true)),
            }],
            inf_mult: true,
        });
    }
    let rw = replace_trig_linear(&diff, x, fk, &angle, &t_sym)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    let coeffs = extract_poly_x_coeffs(&rw, &t_sym, param, 4)?;
    let (pieces, inf_mult) = trig_pieces_for_dom(fk, &angle, x_dom)?;
    if inf_mult && matches!(kind, QKind::Card(..) | QKind::ExistsUnique) {
        return None;
    }
    Some(TransModel::PolySub {
        op,
        coeffs,
        pieces,
        inf_mult,
    })
}

fn trig_pieces_for_dom(
    fk: FuncKind,
    angle: &LinAngle,
    x_dom: &DomRange,
) -> Option<(Vec<TIv>, bool)> {
    if x_dom.is_all_reals() {
        let iv = match fk {
            FuncKind::Sin | FuncKind::Cos => TIv {
                lo: Some((QuadSurd::from_rat(&Rat::from_i64(-1)), true)),
                hi: Some((QuadSurd::from_rat(&Rat::one()), true)),
            },
            FuncKind::Tan | FuncKind::Cot => TIv { lo: None, hi: None },
            _ => return None,
        };
        return Some((vec![iv], true));
    }
    if !x_dom.pi_scaled || !x_dom.excl.is_empty() {
        return None;
    }
    let ((x_lo, lo_i), (x_hi, hi_i)) = (x_dom.lo.as_ref()?, x_dom.hi.as_ref()?);
    let u1 = x_lo
        .checked_mul(&angle.k)
        .ok()?
        .checked_add(&angle.d_pi)
        .ok()?;
    let u2 = x_hi
        .checked_mul(&angle.k)
        .ok()?
        .checked_add(&angle.d_pi)
        .ok()?;
    let (u_lo, u_li, u_hi, u_hi_i) = if angle.k.is_negative() {
        (u2, *hi_i, u1, *lo_i)
    } else {
        (u1, *lo_i, u2, *hi_i)
    };
    let span = u_hi.checked_sub(&u_lo).ok()?;
    if span.is_negative() || span > Rat::from_i64(20) {
        return None;
    }
    let pieces = match fk {
        FuncKind::Sin => sin_cos_monotone_pieces(true, &u_lo, u_li, &u_hi, u_hi_i)?,
        FuncKind::Cos => sin_cos_monotone_pieces(false, &u_lo, u_li, &u_hi, u_hi_i)?,
        FuncKind::Tan => tan_cot_monotone_pieces(true, &u_lo, u_li, &u_hi, u_hi_i)?,
        FuncKind::Cot => tan_cot_monotone_pieces(false, &u_lo, u_li, &u_hi, u_hi_i)?,
        _ => return None,
    };
    Some((pieces, false))
}

fn sin_cos_monotone_pieces(
    is_sin: bool,
    u_lo: &Rat,
    u_li: bool,
    u_hi: &Rat,
    u_hi_i: bool,
) -> Option<Vec<TIv>> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let offset = if is_sin { half } else { Rat::zero() };
    let n_min = floor_rat(&u_lo.checked_add(&offset).ok()?)? - 1;
    let n_max = floor_rat(&u_hi.checked_add(&offset).ok()?)? + 1;
    let fk = if is_sin { FuncKind::Sin } else { FuncKind::Cos };
    let mut out = Vec::new();
    for n in n_min..=n_max {
        let p_lo = Rat::from_i64(n).checked_sub(&offset).ok()?;
        let p_hi = Rat::from_i64(n + 1).checked_sub(&offset).ok()?;
        let (a, ai) = max_bound(&p_lo, true, u_lo, u_li);
        let (b, bi) = min_bound(&p_hi, false, u_hi, u_hi_i);
        if a > b || (a == b && !(ai && bi)) {
            continue;
        }
        let va = trig_pi_rat(fk, &a)?;
        let vb = trig_pi_rat(fk, &b)?;
        let iv = if va.cmp_real(&vb).ok()? != Ordering::Greater {
            TIv {
                lo: Some((va, ai)),
                hi: Some((vb, bi)),
            }
        } else {
            TIv {
                lo: Some((vb, bi)),
                hi: Some((va, ai)),
            }
        };
        out.push(iv);
    }
    Some(out)
}

fn tan_cot_monotone_pieces(
    is_tan: bool,
    u_lo: &Rat,
    u_li: bool,
    u_hi: &Rat,
    u_hi_i: bool,
) -> Option<Vec<TIv>> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let offset = if is_tan { half } else { Rat::zero() };
    let n_min = floor_rat(&u_lo.checked_add(&offset).ok()?)? - 1;
    let n_max = floor_rat(&u_hi.checked_add(&offset).ok()?)? + 1;
    let mut out = Vec::new();
    for n in n_min..=n_max {
        let p_lo = Rat::from_i64(n).checked_sub(&offset).ok()?;
        let p_hi = Rat::from_i64(n + 1).checked_sub(&offset).ok()?;
        let (a, ai) = max_bound(&p_lo, false, u_lo, u_li);
        let (b, bi) = min_bound(&p_hi, false, u_hi, u_hi_i);
        if a > b || (a == b && !(ai && bi)) {
            continue;
        }
        let va = if a != p_lo {
            Some(tan_cot_pi_rat(is_tan, &a)?)
        } else {
            None
        };
        let vb = if b != p_hi {
            Some(tan_cot_pi_rat(is_tan, &b)?)
        } else {
            None
        };
        let iv = if is_tan {
            TIv {
                lo: va.map(|v| (v, ai)),
                hi: vb.map(|v| (v, bi)),
            }
        } else {
            TIv {
                lo: vb.map(|v| (v, bi)),
                hi: va.map(|v| (v, ai)),
            }
        };
        out.push(iv);
    }
    Some(out)
}

/// Builds a double-angle harmonic absolute-value bound model `|A*sin^2 + B*sin*cos + C*cos^2 + D| <= b`.
pub(super) fn try_harmonic_abs(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    x_dom: &DomRange,
    param: &SymbolId,
    kind: QKind,
) -> Option<TransModel> {
    if !x_dom.is_all_reals() || !matches!(kind, QKind::ForAll | QKind::Exists | QKind::NotExists) {
        return None;
    }
    let (eff_op, inner, bound) = match (lhs, as_exact_rat(rhs)) {
        (Expr::Func(FuncKind::Abs, a), Some(b)) if a.len() == 1 => (op, &a[0], b),
        _ => match (as_exact_rat(lhs), rhs) {
            (Some(b), Expr::Func(FuncKind::Abs, a)) if a.len() == 1 => (flip_op(op), &a[0], b),
            _ => return None,
        },
    };
    if !matches!(eff_op, RelOp::Le | RelOp::Lt) {
        return None;
    }
    let (center, cos_c, sin_c) = extract_quad_sincos_double(inner, x, param)?;
    Some(TransModel::HarmonicAbs {
        op: eff_op,
        center,
        cos_c,
        sin_c,
        bound,
    })
}

/// Builds a linear harmonic model `c1(a)*sin(x) + c2(a)*cos(x) + c0(a) op 0` over `R`.
pub(super) fn try_harmonic_lin(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    x_dom: &DomRange,
    param: &SymbolId,
    kind: QKind,
) -> Option<TransModel> {
    if !x_dom.is_all_reals() || matches!(kind, QKind::Card(..) | QKind::ExistsUnique) {
        return None;
    }
    let diff = diff_expr(lhs, rhs);
    let (s_sym, c_sym) = (SymbolId::new("__hs"), SymbolId::new("__hc"));
    let rw = replace_unit_sin_cos(&diff, x, &s_sym, &c_sym)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    let mp = MultiPoly::from_expr(&rw).ok()??;
    if mp.degree_in(&s_sym) > 1 || mp.degree_in(&c_sym) > 1 {
        return None;
    }
    let s_cs = mp.coeffs_in(&s_sym);
    let c1_mp = s_cs.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    if c1_mp.degree_in(&c_sym) > 0 {
        return None;
    }
    let c_cs = s_cs
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .coeffs_in(&c_sym);
    let c2_mp = c_cs.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let c0_mp = c_cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    if c1_mp.is_zero() || c2_mp.is_zero() {
        return None;
    }
    Some(TransModel::HarmonicLin {
        op,
        c0: mp_to_uni(&c0_mp, param)?,
        c1: mp_to_uni(&c1_mp, param)?,
        c2: mp_to_uni(&c2_mp, param)?,
    })
}

fn extract_quad_sincos_double(
    expr: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let (s_sym, c_sym) = (SymbolId::new("__hs"), SymbolId::new("__hc"));
    let rw = replace_unit_sin_cos(expr, x, &s_sym, &c_sym)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    let mp = MultiPoly::from_expr(&rw).ok()??;
    let s_cs = mp.coeffs_in(&s_sym);
    if s_cs.keys().any(|&d| d > 2) {
        return None;
    }
    let a_mp = s_cs.get(&2).cloned().unwrap_or_else(MultiPoly::zero);
    let s1_mp = s_cs.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let s0_mp = s_cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    if a_mp.degree_in(&c_sym) > 0 || s1_mp.degree_in(&c_sym) != 1 || s0_mp.degree_in(&c_sym) > 2 {
        return None;
    }
    let s1_c = s1_mp.coeffs_in(&c_sym);
    let s0_c = s0_mp.coeffs_in(&c_sym);
    if s1_c.contains_key(&0) || s0_c.contains_key(&1) {
        return None;
    }
    let au = mp_to_uni(&a_mp, param)?;
    let bu = mp_to_uni(s1_c.get(&1)?, param)?;
    let cu = mp_to_uni(s0_c.get(&2).unwrap_or(&MultiPoly::zero()), param)?;
    let du = mp_to_uni(s0_c.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let center = au
        .checked_add(&cu)
        .ok()?
        .checked_scale(&half)
        .ok()?
        .checked_add(&du)
        .ok()?;
    let cos_c = cu.checked_sub(&au).ok()?.checked_scale(&half).ok()?;
    let sin_c = bu.checked_scale(&half).ok()?;
    Some((center, cos_c, sin_c))
}

fn replace_unit_sin_cos(expr: &Expr, x: &SymbolId, s: &SymbolId, c: &SymbolId) -> Option<Expr> {
    if let Some((fk, ang)) = unwrap_trig_lin(expr, x)
        && ang.k.is_one()
        && ang.d_pi.is_zero()
    {
        return match fk {
            FuncKind::Sin => Some(Expr::Symbol(s.clone())),
            FuncKind::Cos => Some(Expr::Symbol(c.clone())),
            _ => None,
        };
    }
    map_opt(expr, |ch| replace_unit_sin_cos(ch, x, s, c))
}

fn floor_rat(r: &Rat) -> Option<i64> {
    r.numer().checked_div_euclid(&r.denom()).ok()?.to_i64()
}

fn max_bound(a: &Rat, ai: bool, b: &Rat, bi: bool) -> (Rat, bool) {
    match a.cmp(b) {
        Ordering::Greater => (a.clone(), ai),
        Ordering::Less => (b.clone(), bi),
        Ordering::Equal => (a.clone(), ai && bi),
    }
}

fn min_bound(a: &Rat, ai: bool, b: &Rat, bi: bool) -> (Rat, bool) {
    match a.cmp(b) {
        Ordering::Less => (a.clone(), ai),
        Ordering::Greater => (b.clone(), bi),
        Ordering::Equal => (a.clone(), ai && bi),
    }
}
