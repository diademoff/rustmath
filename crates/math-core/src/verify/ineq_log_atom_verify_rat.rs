//! Independent TCB verification for rational-argument log-atom inequalities
//! via Sturm-certified `u(x) = B^{t_i}` sign-chart reconstruction.
//!
//! Zero `solver` / `canon::canon` / `poly::factor` imports.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Endpoint, Expr, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::exp_subst_eval::{scale_vec, vec_to_const_rat};
use super::super::ineq_log_atom_verify_parse::{LogAtomSpec, PrimeVec};
use super::super::ineq_varbase_verify::{assemble_intervals, intervals_match};
use super::super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::super::{exact_eval, rational_eval, sturm};

type YSpan = (Option<QuadSurd>, bool, Option<QuadSurd>, bool);

pub(super) fn verify_rational_u(
    spec: &LogAtomSpec,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let t_ivs = expected_t_poly_rat(spec)?;
    let expected = expected_x_rational(spec, &t_ivs, var)?;
    let matched = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(e, g)| intervals_match(e, g));
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

pub(super) fn expected_t_poly_rat(spec: &LogAtomSpec) -> Option<Vec<Interval>> {
    let (op, l, r) = rel_parts(&spec.t_ineq)?;
    if let Some((num, den)) = rational_eval::univariate_fraction(l, r, &spec.t_sym) {
        let mut crit = Vec::new();
        cert_roots_into(&num, &mut crit)?;
        cert_roots_into(&den, &mut crit)?;
        if spec.need_u_neq_one {
            crit.push(QuadSurd::from_rat(&Rat::zero()));
        }
        let critical = sorted_critical(crit)?;
        let samples = cell_samples(&critical)?;
        let holds_pt = |pt: &QuadSurd| -> Option<bool> {
            if spec.need_u_neq_one && pt.sign_real().ok()? == Ordering::Equal {
                return Some(false);
            }
            let dv = den.eval_surd(pt).ok()?.sign_real().ok()?;
            if dv == Ordering::Equal {
                return Some(false);
            }
            let nv = num.eval_surd(pt).ok()?.sign_real().ok()?;
            Some(super::super::ineq_verify::holds(
                op,
                if dv == Ordering::Less {
                    nv.reverse()
                } else {
                    nv
                },
            ))
        };
        let cell_ok: Option<Vec<bool>> = samples.iter().map(holds_pt).collect();
        let root_ok: Option<Vec<bool>> = critical.iter().map(holds_pt).collect();
        return assemble_intervals(&critical, &cell_ok?, &root_ok?);
    }
    super::super::ineq_rad_ext_verify::expected_single_sqrt_intervals(&spec.t_ineq, &spec.t_sym)
        .or_else(|| expected_t_abs_rat(spec, op, l, r))
}

fn expected_t_abs_rat(spec: &LogAtomSpec, op: RelOp, l: &Expr, r: &Expr) -> Option<Vec<Interval>> {
    let mut crit =
        super::super::ineq_shapes_abs_rat::rational_abs_critical_points(l, r, &spec.t_sym)?;
    if spec.need_u_neq_one {
        crit.push(QuadSurd::from_rat(&Rat::zero()));
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let eval_pt = |pt: &QuadSurd| -> Option<bool> {
        if spec.need_u_neq_one && pt.sign_real().ok()? == Ordering::Equal {
            return Some(false);
        }
        let (Some(lv), Some(rv)) = (
            exact_eval::eval_at_point(l, &spec.t_sym, pt),
            exact_eval::eval_at_point(r, &spec.t_sym, pt),
        ) else {
            return Some(false);
        };
        let s = lv.checked_sub(&rv).ok()?.sign_real().ok()?;
        Some(super::super::ineq_verify::holds(op, s))
    };
    let cell_ok: Option<Vec<bool>> = samples.iter().map(eval_pt).collect();
    let root_ok: Option<Vec<bool>> = critical.iter().map(eval_pt).collect();
    assemble_intervals(&critical, &cell_ok?, &root_ok?)
}

fn pow_unit_surd(unit_pv: &PrimeVec, t_expr: &Expr) -> Option<QuadSurd> {
    let q = QuadSurd::try_from_expr(t_expr).ok()??;
    if !q.b().is_zero() {
        return None;
    }
    let twice = q.a().checked_mul(&Rat::from_i64(2)).ok()?;
    let k2 = twice
        .is_integer()
        .then(|| twice.numer().to_i64())
        .flatten()?;
    if !(-24..=24).contains(&k2) {
        return None;
    }
    let scaled = scale_vec(unit_pv, &Rat::from_i64(k2))?;
    let val_sq = vec_to_const_rat(&scaled)?;
    QuadSurd::from_sqrt_rat(&val_sq).ok()
}

fn cert_roots_into(poly: &UniPoly, crit: &mut Vec<QuadSurd>) -> Option<()> {
    let rs = roots_of(poly)?;
    if sturm::real_root_count(poly) != Ok(rs.len()) {
        return None;
    }
    crit.extend(rs);
    Some(())
}

fn build_cert_y_spans(
    spec: &LogAtomSpec,
    t_ivs: &[Interval],
    un: &UniPoly,
    ud: &UniPoly,
    crit: &mut Vec<QuadSurd>,
) -> Option<Vec<YSpan>> {
    let mut spans = Vec::with_capacity(t_ivs.len());
    for iv in t_ivs {
        let lo = match iv.lower().endpoint() {
            Endpoint::NegInf => Some(QuadSurd::from_rat(&Rat::zero())),
            Endpoint::Finite(e) => {
                let y = pow_unit_surd(&spec.unit_pv, e)?;
                collect_cert_u_eq_y(un, ud, &y, crit)?;
                Some(y)
            }
            Endpoint::PosInf => return None,
        };
        let hi = match iv.upper().endpoint() {
            Endpoint::PosInf => None,
            Endpoint::Finite(e) => {
                let y = pow_unit_surd(&spec.unit_pv, e)?;
                collect_cert_u_eq_y(un, ud, &y, crit)?;
                Some(y)
            }
            Endpoint::NegInf => return None,
        };
        let lo_c =
            matches!(iv.lower().endpoint(), Endpoint::Finite(_)) && iv.lower().is_inclusive();
        let hi_c =
            matches!(iv.upper().endpoint(), Endpoint::Finite(_)) && iv.upper().is_inclusive();
        spans.push((lo, lo_c, hi, hi_c));
    }
    Some(spans)
}

fn in_any_span(uv: &QuadSurd, spans: &[YSpan]) -> Option<bool> {
    for (lo, lo_c, hi, hi_c) in spans {
        let ok_lo = match lo {
            None => true,
            Some(v) => super::super::ineq_verify::holds(
                if *lo_c { RelOp::Ge } else { RelOp::Gt },
                uv.checked_sub(v).ok()?.sign_real().ok()?,
            ),
        };
        let ok_hi = match hi {
            None => true,
            Some(v) => super::super::ineq_verify::holds(
                if *hi_c { RelOp::Le } else { RelOp::Lt },
                uv.checked_sub(v).ok()?.sign_real().ok()?,
            ),
        };
        if ok_lo && ok_hi {
            return Some(true);
        }
    }
    Some(false)
}

pub(super) fn expected_x_rational(
    spec: &LogAtomSpec,
    t_ivs: &[Interval],
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let (un, ud) = rational_eval::univariate_fraction(&spec.atom_u, &Expr::int(0), var)?;
    let mut crit = Vec::new();
    cert_roots_into(&un, &mut crit)?;
    cert_roots_into(&ud, &mut crit)?;
    if spec.need_u_neq_one {
        cert_roots_into(&un.checked_sub(&ud).ok()?, &mut crit)?;
    }
    let y_spans = build_cert_y_spans(spec, t_ivs, &un, &ud, &mut crit)?;
    let mut extra = Vec::new();
    for e in &spec.extra_pos_exprs {
        let (en, ed) = rational_eval::univariate_fraction(e, &Expr::int(0), var)?;
        cert_roots_into(&en, &mut crit)?;
        cert_roots_into(&ed, &mut crit)?;
        extra.push((en, ed));
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let one = QuadSurd::from_rat(&Rat::one());
    let holds_pt = |pt: &QuadSurd| -> Option<bool> {
        let dv = ud.eval_surd(pt).ok()?;
        if dv.sign_real().ok()? == Ordering::Equal {
            return Some(false);
        }
        let uv = un.eval_surd(pt).ok()?.checked_div(&dv).ok()?;
        if uv.sign_real().ok()? != Ordering::Greater
            || (spec.need_u_neq_one
                && uv.checked_sub(&one).ok()?.sign_real().ok()? == Ordering::Equal)
        {
            return Some(false);
        }
        for (en, ed) in &extra {
            let d = ed.eval_surd(pt).ok()?;
            if d.sign_real().ok()? == Ordering::Equal
                || en
                    .eval_surd(pt)
                    .ok()?
                    .checked_div(&d)
                    .ok()?
                    .sign_real()
                    .ok()?
                    != Ordering::Greater
            {
                return Some(false);
            }
        }
        in_any_span(&uv, &y_spans)
    };
    let cell_ok: Option<Vec<bool>> = samples.iter().map(holds_pt).collect();
    let root_ok: Option<Vec<bool>> = critical.iter().map(holds_pt).collect();
    assemble_intervals(&critical, &cell_ok?, &root_ok?)
}

fn collect_cert_u_eq_y(
    un: &UniPoly,
    ud: &UniPoly,
    y: &QuadSurd,
    crit: &mut Vec<QuadSurd>,
) -> Option<()> {
    if y.b().is_zero() {
        return cert_roots_into(&un.checked_sub(&ud.checked_scale(y.a()).ok()?).ok()?, crit);
    }
    if un.degree().unwrap_or(0) <= 1 && ud.degree().unwrap_or(0) <= 1 {
        let a = QuadSurd::from_rat(&un.coeff(1))
            .checked_sub(&y.checked_mul(&QuadSurd::from_rat(&ud.coeff(1))).ok()?)
            .ok()?;
        let b = QuadSurd::from_rat(&un.coeff(0))
            .checked_sub(&y.checked_mul(&QuadSurd::from_rat(&ud.coeff(0))).ok()?)
            .ok()?;
        if a.sign_real().ok()? != Ordering::Equal {
            crit.push(
                b.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
                    .ok()?
                    .checked_div(&a)
                    .ok()?,
            );
        }
        return Some(());
    }
    None
}
