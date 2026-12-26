//! Independent TCB trigonometric & harmonic substitution builders for Part B queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::super::interval_roots;
use super::query_cert::{VDomRange, VQKind};
use super::query_eval::{VModel, VTIv};
use super::query_sub_explog::{map_q, poly_coeffs_tcb};
use super::trig_cert::VLinAngle;
use super::trig_extra::unwrap_trig_lin_tcb;
use super::trig_quad_lift::{collect_trig_tcb, rw_trig_lin_tcb, rw_trig_sq_tcb};
use super::util::{
    as_rat_tcb, diff_expr_tcb, flip_op, mp_to_uni_tcb, tan_cot_pi_rat_tcb, trig_pi_rat_tcb,
};

pub(super) fn try_trig_sub_tcb(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    x: &SymbolId,
    dom: &VDomRange,
    p: &SymbolId,
    kind: VQKind,
) -> Option<VModel> {
    let diff = diff_expr_tcb(l, r);
    let mut found = Vec::new();
    collect_trig_tcb(&diff, x, &mut found);
    found.sort_by_key(|a| a.1.k.abs());
    let (fk, angle) = found.first()?.clone();
    let t = SymbolId::new("__vqt");
    if dom.is_all_reals()
        && matches!(fk, FuncKind::Sin | FuncKind::Cos)
        && !matches!(kind, VQKind::Card(..) | VQKind::ExistsUnique)
        && let Some(rw) = rw_trig_sq_tcb(&diff, x, fk, &angle, &t)
        && !rw.free_symbols().contains(x)
        && let Some(coeffs) = poly_coeffs_tcb(&rw, &t, p, 4)
    {
        return Some(VModel::PolySub {
            op,
            coeffs,
            pieces: vec![VTIv {
                lo: Some((QuadSurd::from_rat(&Rat::zero()), true)),
                hi: Some((QuadSurd::from_rat(&Rat::one()), true)),
            }],
            inf_mult: true,
        });
    }
    let rw = rw_trig_lin_tcb(&diff, x, fk, &angle, &t)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    let coeffs = poly_coeffs_tcb(&rw, &t, p, 4)?;
    let (pieces, inf_mult) = trig_pieces_tcb(fk, &angle, dom)?;
    if inf_mult && matches!(kind, VQKind::Card(..) | VQKind::ExistsUnique) {
        return None;
    }
    Some(VModel::PolySub {
        op,
        coeffs,
        pieces,
        inf_mult,
    })
}

fn trig_pieces_tcb(fk: FuncKind, angle: &VLinAngle, dom: &VDomRange) -> Option<(Vec<VTIv>, bool)> {
    if dom.is_all_reals() {
        let iv = match fk {
            FuncKind::Sin | FuncKind::Cos => VTIv {
                lo: Some((QuadSurd::from_rat(&Rat::from_i64(-1)), true)),
                hi: Some((QuadSurd::from_rat(&Rat::one()), true)),
            },
            FuncKind::Tan | FuncKind::Cot => VTIv { lo: None, hi: None },
            _ => return None,
        };
        return Some((vec![iv], true));
    }
    if !dom.pi_scaled || !dom.excl.is_empty() {
        return None;
    }
    let ((xl, li), (xh, hi)) = (dom.lo.as_ref()?, dom.hi.as_ref()?);
    let u1 = xl
        .checked_mul(&angle.k)
        .ok()?
        .checked_add(&angle.d_pi)
        .ok()?;
    let u2 = xh
        .checked_mul(&angle.k)
        .ok()?
        .checked_add(&angle.d_pi)
        .ok()?;
    let (ul, uli, uh, uhi) = if angle.k.is_negative() {
        (u2, *hi, u1, *li)
    } else {
        (u1, *li, u2, *hi)
    };
    let span = uh.checked_sub(&ul).ok()?;
    if span.is_negative() || span > Rat::from_i64(20) {
        return None;
    }
    let pieces = match fk {
        FuncKind::Sin | FuncKind::Cos => vsc_monotone_pieces(fk, &ul, uli, &uh, uhi)?,
        FuncKind::Tan | FuncKind::Cot => {
            vtc_monotone_pieces(fk == FuncKind::Tan, &ul, uli, &uh, uhi)?
        }
        _ => return None,
    };
    Some((pieces, false))
}

fn vsc_monotone_pieces(
    fk: FuncKind,
    ul: &Rat,
    uli: bool,
    uh: &Rat,
    uhi: bool,
) -> Option<Vec<VTIv>> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let off = if fk == FuncKind::Sin {
        half
    } else {
        Rat::zero()
    };
    let n0 = floor_rat_tcb(&ul.checked_add(&off).ok()?)? - 1;
    let n1 = floor_rat_tcb(&uh.checked_add(&off).ok()?)? + 1;
    let mut out = Vec::new();
    for n in n0..=n1 {
        let pl = Rat::from_i64(n).checked_sub(&off).ok()?;
        let ph = Rat::from_i64(n + 1).checked_sub(&off).ok()?;
        let (a, ai) = max_b(&pl, true, ul, uli);
        let (b, bi) = min_b(&ph, false, uh, uhi);
        if a > b || (a == b && !(ai && bi)) {
            continue;
        }
        let (va, vb) = (trig_pi_rat_tcb(fk, &a)?, trig_pi_rat_tcb(fk, &b)?);
        out.push(
            if interval_roots::compare_surds(&va, &vb)? != Ordering::Greater {
                VTIv {
                    lo: Some((va, ai)),
                    hi: Some((vb, bi)),
                }
            } else {
                VTIv {
                    lo: Some((vb, bi)),
                    hi: Some((va, ai)),
                }
            },
        );
    }
    Some(out)
}

fn vtc_monotone_pieces(is_t: bool, ul: &Rat, uli: bool, uh: &Rat, uhi: bool) -> Option<Vec<VTIv>> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let off = if is_t { half } else { Rat::zero() };
    let n0 = floor_rat_tcb(&ul.checked_add(&off).ok()?)? - 1;
    let n1 = floor_rat_tcb(&uh.checked_add(&off).ok()?)? + 1;
    let mut out = Vec::new();
    for n in n0..=n1 {
        let pl = Rat::from_i64(n).checked_sub(&off).ok()?;
        let ph = Rat::from_i64(n + 1).checked_sub(&off).ok()?;
        let (a, ai) = max_b(&pl, false, ul, uli);
        let (b, bi) = min_b(&ph, false, uh, uhi);
        if a > b || (a == b && !(ai && bi)) {
            continue;
        }
        let va = if a != pl {
            Some(tan_cot_pi_rat_tcb(is_t, &a)?)
        } else {
            None
        };
        let vb = if b != ph {
            Some(tan_cot_pi_rat_tcb(is_t, &b)?)
        } else {
            None
        };
        out.push(if is_t {
            VTIv {
                lo: va.map(|v| (v, ai)),
                hi: vb.map(|v| (v, bi)),
            }
        } else {
            VTIv {
                lo: vb.map(|v| (v, bi)),
                hi: va.map(|v| (v, ai)),
            }
        });
    }
    Some(out)
}

pub(super) fn try_harm_abs_tcb(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    x: &SymbolId,
    dom: &VDomRange,
    p: &SymbolId,
    kind: VQKind,
) -> Option<VModel> {
    if !dom.is_all_reals() || kind != VQKind::ForAll {
        return None;
    }
    let (eff, inner, b) = match (l, as_rat_tcb(r)) {
        (Expr::Func(FuncKind::Abs, a), Some(b)) if a.len() == 1 => (op, &a[0], b),
        _ => match (as_rat_tcb(l), r) {
            (Some(b), Expr::Func(FuncKind::Abs, a)) if a.len() == 1 => (flip_op(op), &a[0], b),
            _ => return None,
        },
    };
    if !matches!(eff, RelOp::Le | RelOp::Lt) {
        return None;
    }
    extract_harm_abs_polys(eff, inner, b, x, p)
}

fn extract_harm_abs_polys(
    eff: RelOp,
    inner: &Expr,
    bound: Rat,
    x: &SymbolId,
    p: &SymbolId,
) -> Option<VModel> {
    let (s, c) = (SymbolId::new("__vs"), SymbolId::new("__vc"));
    let rw = rw_sc_tcb(inner, x, &s, &c)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    let mp = MultiPoly::from_expr(&rw).ok()??;
    let sc = mp.coeffs_in(&s);
    if sc.keys().any(|&d| d > 2) {
        return None;
    }
    let (am, s1, s0) = (
        sc.get(&2).cloned().unwrap_or_else(MultiPoly::zero),
        sc.get(&1).cloned().unwrap_or_else(MultiPoly::zero),
        sc.get(&0).cloned().unwrap_or_else(MultiPoly::zero),
    );
    if am.degree_in(&c) > 0 || s1.degree_in(&c) != 1 || s0.degree_in(&c) > 2 {
        return None;
    }
    let (s1c, s0c) = (s1.coeffs_in(&c), s0.coeffs_in(&c));
    if s1c.contains_key(&0) || s0c.contains_key(&1) {
        return None;
    }
    let (au, bu, cu, du) = (
        mp_to_uni_tcb(&am, p)?,
        mp_to_uni_tcb(s1c.get(&1)?, p)?,
        mp_to_uni_tcb(s0c.get(&2).unwrap_or(&MultiPoly::zero()), p)?,
        mp_to_uni_tcb(s0c.get(&0).unwrap_or(&MultiPoly::zero()), p)?,
    );
    let h = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    Some(VModel::HarmonicAbs {
        op: eff,
        center: au
            .checked_add(&cu)
            .ok()?
            .checked_scale(&h)
            .ok()?
            .checked_add(&du)
            .ok()?,
        cos_c: cu.checked_sub(&au).ok()?.checked_scale(&h).ok()?,
        sin_c: bu.checked_scale(&h).ok()?,
        bound,
    })
}

pub(super) fn try_harm_lin_tcb(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    x: &SymbolId,
    dom: &VDomRange,
    p: &SymbolId,
    kind: VQKind,
) -> Option<VModel> {
    if !dom.is_all_reals() || matches!(kind, VQKind::Card(..) | VQKind::ExistsUnique) {
        return None;
    }
    let (s, c) = (SymbolId::new("__vs"), SymbolId::new("__vc"));
    let rw = rw_sc_tcb(&diff_expr_tcb(l, r), x, &s, &c)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    let mp = MultiPoly::from_expr(&rw).ok()??;
    if mp.degree_in(&s) > 1 || mp.degree_in(&c) > 1 {
        return None;
    }
    let sc = mp.coeffs_in(&s);
    let c1m = sc.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    if c1m.degree_in(&c) > 0 {
        return None;
    }
    let cc = sc
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .coeffs_in(&c);
    let c2m = cc.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let c0m = cc.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    if c1m.is_zero() || c2m.is_zero() {
        return None;
    }
    Some(VModel::HarmonicLin {
        op,
        c0: mp_to_uni_tcb(&c0m, p)?,
        c1: mp_to_uni_tcb(&c1m, p)?,
        c2: mp_to_uni_tcb(&c2m, p)?,
    })
}

fn rw_sc_tcb(e: &Expr, x: &SymbolId, s: &SymbolId, c: &SymbolId) -> Option<Expr> {
    if let Some((fk, ang)) = unwrap_trig_lin_tcb(e, x)
        && ang.k.is_one()
        && ang.d_pi.is_zero()
    {
        return match fk {
            FuncKind::Sin => Some(Expr::Symbol(s.clone())),
            FuncKind::Cos => Some(Expr::Symbol(c.clone())),
            _ => None,
        };
    }
    map_q(e, |ch| rw_sc_tcb(ch, x, s, c))
}

fn floor_rat_tcb(r: &Rat) -> Option<i64> {
    r.numer().checked_div_euclid(&r.denom()).ok()?.to_i64()
}

fn max_b(a: &Rat, ai: bool, b: &Rat, bi: bool) -> (Rat, bool) {
    match a.cmp(b) {
        Ordering::Greater => (a.clone(), ai),
        Ordering::Less => (b.clone(), bi),
        Ordering::Equal => (a.clone(), ai && bi),
    }
}

fn min_b(a: &Rat, ai: bool, b: &Rat, bi: bool) -> (Rat, bool) {
    match a.cmp(b) {
        Ordering::Less => (a.clone(), ai),
        Ordering::Greater => (b.clone(), bi),
        Ordering::Equal => (a.clone(), ai && bi),
    }
}
