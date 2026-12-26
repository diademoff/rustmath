//! Critical-point collection and CAD point evaluation for Part B transcendental models.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::RelOp;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::query::{DomRange, QKind};
use super::query_alg::{
    build_log_diff_coeffs, build_surd_diff, eval_bipoly_at_surd_norm, eval_coeffs_at,
    eval_surd_poly, piece_nonempty, pieces_contain, poly_disc_polys, push_poly, resultant_deg2,
    surd_poly_roots, surd_pow_i32, tiv_contains,
};
use super::query_sub::{TIv, TransModel};
use super::roots::{cell_samples_surd, sort_dedup_surds};
use super::util::{flip_op, rel_holds};

/// Collects all univariate critical polynomials in `param` for `model`.
pub(super) fn collect_model_crit(model: &TransModel, out: &mut Vec<UniPoly>) -> Option<()> {
    match model {
        TransModel::PolySub { coeffs, pieces, .. } => {
            collect_poly_sub_crit(coeffs, pieces, out)?;
        }
        TransModel::LogArgRel {
            base_num,
            base_den,
            exp_k,
            p_coeffs,
            q_coeffs,
            x_dom,
            ..
        } => {
            collect_log_arg_crit(
                base_num,
                base_den,
                *exp_k,
                p_coeffs,
                q_coeffs.as_deref(),
                x_dom,
                out,
            )?;
        }
        TransModel::HarmonicAbs {
            center,
            cos_c,
            sin_c,
            bound,
            ..
        } => {
            collect_harmonic_abs_crit(center, cos_c, sin_c, bound, out)?;
        }
        TransModel::HarmonicLin { c0, c1, c2, .. } => {
            push_poly(out, c0);
            let r_sq = c1
                .checked_mul(c1)
                .ok()?
                .checked_add(&c2.checked_mul(c2).ok()?)
                .ok()?;
            push_poly(out, &r_sq);
            push_poly(out, &c0.checked_mul(c0).ok()?.checked_sub(&r_sq).ok()?);
        }
    }
    Some(())
}

fn collect_poly_sub_crit(coeffs: &[UniPoly], pieces: &[TIv], out: &mut Vec<UniPoly>) -> Option<()> {
    for c in coeffs.iter().rev().take(2) {
        push_poly(out, c);
    }
    for d in poly_disc_polys(coeffs)? {
        push_poly(out, &d);
    }
    for iv in pieces {
        for (val, _) in [&iv.lo, &iv.hi].into_iter().flatten() {
            push_poly(out, &eval_bipoly_at_surd_norm(coeffs, val)?);
        }
    }
    Some(())
}

fn collect_log_arg_crit(
    base_num: &UniPoly,
    base_den: &UniPoly,
    exp_k: i32,
    p_coeffs: &[UniPoly],
    q_coeffs: Option<&[UniPoly]>,
    x_dom: &DomRange,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    push_poly(out, base_num);
    push_poly(out, base_den);
    push_poly(out, &base_num.checked_sub(base_den).ok()?);
    let r_coeffs = build_log_diff_coeffs(base_num, base_den, exp_k, p_coeffs, q_coeffs)?;
    collect_single_poly_crit(p_coeffs, x_dom, out)?;
    collect_single_poly_crit(&r_coeffs, x_dom, out)?;
    if let Some(q) = q_coeffs {
        collect_single_poly_crit(q, x_dom, out)?;
        push_poly(out, &resultant_deg2(p_coeffs, q)?);
    }
    push_poly(out, &resultant_deg2(p_coeffs, &r_coeffs)?);
    Some(())
}

fn collect_single_poly_crit(
    coeffs: &[UniPoly],
    x_dom: &DomRange,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    for c in coeffs.iter().rev().take(2) {
        push_poly(out, c);
    }
    for d in poly_disc_polys(coeffs)? {
        push_poly(out, &d);
    }
    if let Some((lo, _)) = &x_dom.lo {
        push_poly(
            out,
            &eval_bipoly_at_surd_norm(coeffs, &QuadSurd::from_rat(lo))?,
        );
    }
    if let Some((hi, _)) = &x_dom.hi {
        push_poly(
            out,
            &eval_bipoly_at_surd_norm(coeffs, &QuadSurd::from_rat(hi))?,
        );
    }
    Some(())
}

fn collect_harmonic_abs_crit(
    center: &UniPoly,
    cos_c: &UniPoly,
    sin_c: &UniPoly,
    bound: &Rat,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    let b_poly = UniPoly::constant(bound.clone());
    let r_sq = cos_c
        .checked_mul(cos_c)
        .ok()?
        .checked_add(&sin_c.checked_mul(sin_c).ok()?)
        .ok()?;
    let m_minus = b_poly.checked_sub(center).ok()?;
    let m_plus = b_poly.checked_add(center).ok()?;
    push_poly(out, center);
    push_poly(out, &m_minus);
    push_poly(out, &m_plus);
    push_poly(
        out,
        &m_minus
            .checked_mul(&m_minus)
            .ok()?
            .checked_sub(&r_sq)
            .ok()?,
    );
    push_poly(
        out,
        &m_plus.checked_mul(&m_plus).ok()?.checked_sub(&r_sq).ok()?,
    );
    Some(())
}

/// Evaluates whether `model` with quantifier/cardinality `kind` holds at `p_val`.
pub(super) fn eval_model_at(model: &TransModel, kind: QKind, p_val: &QuadSurd) -> Option<bool> {
    match model {
        TransModel::PolySub {
            op,
            coeffs,
            pieces,
            inf_mult,
        } => eval_poly_sub_at(*op, coeffs, pieces, *inf_mult, kind, p_val),
        TransModel::LogArgRel {
            op,
            base_num,
            base_den,
            exp_k,
            p_coeffs,
            q_coeffs,
            x_dom,
        } => eval_log_arg_at(
            *op,
            base_num,
            base_den,
            *exp_k,
            p_coeffs,
            q_coeffs.as_deref(),
            x_dom,
            kind,
            p_val,
        ),
        TransModel::HarmonicAbs {
            op,
            center,
            cos_c,
            sin_c,
            bound,
        } => eval_harmonic_abs_at(*op, center, cos_c, sin_c, bound, kind, p_val),
        TransModel::HarmonicLin { op, c0, c1, c2 } => {
            eval_harmonic_lin_at(*op, c0, c1, c2, kind, p_val)
        }
    }
}

fn eval_poly_sub_at(
    op: RelOp,
    coeffs: &[UniPoly],
    pieces: &[TIv],
    inf_mult: bool,
    kind: QKind,
    p_val: &QuadSurd,
) -> Option<bool> {
    let f_at_p = eval_coeffs_at(coeffs, p_val)?;
    if matches!(kind, QKind::Card(..) | QKind::ExistsUnique) {
        if op != RelOp::Eq || inf_mult {
            return None;
        }
        return eval_card_at(&f_at_p, pieces, kind);
    }
    let mut pts = surd_poly_roots(&f_at_p)?;
    for iv in pieces {
        if let Some((v, _)) = &iv.lo {
            pts.push(v.clone());
        }
        if let Some((v, _)) = &iv.hi {
            pts.push(v.clone());
        }
    }
    let pts = sort_dedup_surds(pts)?;
    let samples = cell_samples_surd(&pts)?;
    let (mut all_ok, mut any_ok) = (true, false);
    for t in pts.iter().chain(samples.iter()) {
        if pieces_contain(pieces, t)? {
            let h = rel_holds(op, eval_surd_poly(&f_at_p, t)?.sign_real().ok()?);
            all_ok &= h;
            any_ok |= h;
        }
    }
    Some(match kind {
        QKind::ForAll => all_ok,
        QKind::Exists => any_ok,
        QKind::NotExists => !any_ok,
        _ => return None,
    })
}

fn eval_card_at(f_at_p: &[QuadSurd], pieces: &[TIv], kind: QKind) -> Option<bool> {
    if f_at_p.iter().all(QuadSurd::is_zero) {
        let non_empty = pieces.iter().any(piece_nonempty);
        return Some(match kind {
            QKind::ExistsUnique => false,
            QKind::Card(op, target) => rel_holds(
                op,
                if non_empty {
                    Ordering::Greater
                } else {
                    0_usize.cmp(&target)
                },
            ),
            _ => return None,
        });
    }
    let roots = surd_poly_roots(f_at_p)?;
    let mut count = 0_usize;
    for r in &roots {
        for iv in pieces {
            if tiv_contains(iv, r)? {
                count += 1;
            }
        }
    }
    Some(match kind {
        QKind::ExistsUnique => count == 1,
        QKind::Card(op, target) => rel_holds(op, count.cmp(&target)),
        _ => return None,
    })
}

#[allow(clippy::too_many_arguments)]
fn eval_log_arg_at(
    op: RelOp,
    base_num: &UniPoly,
    base_den: &UniPoly,
    exp_k: i32,
    p_coeffs: &[UniPoly],
    q_coeffs: Option<&[UniPoly]>,
    x_dom: &DomRange,
    kind: QKind,
    p_val: &QuadSurd,
) -> Option<bool> {
    let bd = base_den.eval_surd(p_val).ok()?;
    if bd.is_zero() {
        return Some(false);
    }
    let b_val = base_num.eval_surd(p_val).ok()?.checked_div(&bd).ok()?;
    let one = QuadSurd::from_rat(&Rat::one());
    if b_val.sign_real().ok()? != Ordering::Greater || b_val.cmp_real(&one).ok()? == Ordering::Equal
    {
        return Some(false);
    }
    let eff_op = if b_val.cmp_real(&one).ok()? == Ordering::Greater {
        op
    } else {
        flip_op(op)
    };
    let bk = surd_pow_i32(&b_val, exp_k)?;
    let p_at = eval_coeffs_at(p_coeffs, p_val)?;
    let q_at = match q_coeffs {
        Some(qs) => Some(eval_coeffs_at(qs, p_val)?),
        None => None,
    };
    let r_at = build_surd_diff(&p_at, q_at.as_deref(), &bk)?;
    log_arg_grid_check(eff_op, &p_at, q_at.as_deref(), &r_at, x_dom, kind)
}

fn log_arg_grid_check(
    eff_op: RelOp,
    p_at: &[QuadSurd],
    q_at: Option<&[QuadSurd]>,
    r_at: &[QuadSurd],
    x_dom: &DomRange,
    kind: QKind,
) -> Option<bool> {
    let mut pts = surd_poly_roots(p_at)?;
    pts.extend(surd_poly_roots(r_at)?);
    if let Some(qa) = q_at {
        pts.extend(surd_poly_roots(qa)?);
    }
    if let Some((lo, _)) = &x_dom.lo {
        pts.push(QuadSurd::from_rat(lo));
    }
    if let Some((hi, _)) = &x_dom.hi {
        pts.push(QuadSurd::from_rat(hi));
    }
    let pts = sort_dedup_surds(pts)?;
    let samples = cell_samples_surd(&pts)?;
    let (mut all_ok, mut any_ok) = (true, false);
    for xv in pts.iter().chain(samples.iter()) {
        if x_dom.contains_surd(xv)? {
            let p_pos = eval_surd_poly(p_at, xv)?.sign_real().ok()? == Ordering::Greater;
            let q_pos = match q_at {
                Some(qa) => eval_surd_poly(qa, xv)?.sign_real().ok()? == Ordering::Greater,
                None => true,
            };
            let r_ok = rel_holds(eff_op, eval_surd_poly(r_at, xv)?.sign_real().ok()?);
            let h = p_pos && q_pos && r_ok;
            all_ok &= h;
            any_ok |= h;
        }
    }
    Some(match kind {
        QKind::ForAll => all_ok,
        QKind::Exists => any_ok,
        QKind::NotExists => !any_ok,
        _ => return None,
    })
}

fn eval_harmonic_abs_at(
    op: RelOp,
    center: &UniPoly,
    cos_c: &UniPoly,
    sin_c: &UniPoly,
    bound: &Rat,
    kind: QKind,
    p_val: &QuadSurd,
) -> Option<bool> {
    if kind != QKind::ForAll {
        return None;
    }
    let c_v = center.eval_surd(p_val).ok()?;
    let cc = cos_c.eval_surd(p_val).ok()?;
    let sc = sin_c.eval_surd(p_val).ok()?;
    let r_sq = cc
        .checked_mul(&cc)
        .ok()?
        .checked_add(&sc.checked_mul(&sc).ok()?)
        .ok()?;
    let abs_c = if c_v.sign_real().ok()? == Ordering::Less {
        c_v.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
            .ok()?
    } else {
        c_v
    };
    let margin = QuadSurd::from_rat(bound).checked_sub(&abs_c).ok()?;
    Some(match margin.sign_real().ok()? {
        Ordering::Less => false,
        Ordering::Equal => op == RelOp::Le && r_sq.is_zero(),
        Ordering::Greater => rel_holds(op, r_sq.cmp_real(&margin.checked_mul(&margin).ok()?).ok()?),
    })
}

fn eval_harmonic_lin_at(
    op: RelOp,
    c0: &UniPoly,
    c1: &UniPoly,
    c2: &UniPoly,
    kind: QKind,
    p_val: &QuadSurd,
) -> Option<bool> {
    let v0 = c0.eval_surd(p_val).ok()?;
    let v1 = c1.eval_surd(p_val).ok()?;
    let v2 = c2.eval_surd(p_val).ok()?;
    let r_sq = v1
        .checked_mul(&v1)
        .ok()?
        .checked_add(&v2.checked_mul(&v2).ok()?)
        .ok()?;
    let cmp_sq = v0.checked_mul(&v0).ok()?.cmp_real(&r_sq).ok()?;
    let v0_sgn = v0.sign_real().ok()?;
    let has_zero = cmp_sq != Ordering::Greater;
    let has_pos = v0_sgn == Ordering::Greater || cmp_sq == Ordering::Less;
    let has_neg = v0_sgn == Ordering::Less || cmp_sq == Ordering::Less;
    let any_ok = (has_zero && rel_holds(op, Ordering::Equal))
        || (has_pos && rel_holds(op, Ordering::Greater))
        || (has_neg && rel_holds(op, Ordering::Less));
    let all_ok = (!has_zero || rel_holds(op, Ordering::Equal))
        && (!has_pos || rel_holds(op, Ordering::Greater))
        && (!has_neg || rel_holds(op, Ordering::Less));
    Some(match kind {
        QKind::ForAll => all_ok,
        QKind::Exists => any_ok,
        QKind::NotExists => !any_ok,
        _ => return None,
    })
}
