//! Independent Micro-TCB checker for `v4.3.0` interval-bounded trigonometric
//! equations and inequalities (`TrigIntervalQ`).

use crate::multivar_q::{ExactMvTerm, mv_eval, parse_mv_poly};
use crate::ode_poly_q::poly_scale;
use crate::poly_q::{poly_add, poly_mul, poly_pow};
use crate::rat::{CertRat, ExactRat};
use crate::schema_v43::{
    TrigIntervalKind, TrigIntervalSpec, TrigIntervalWitness, TrigWitnessPoint,
};
use crate::v43_alg_q::verify_split_factor;
use crate::{Budget, CertError};

/// Verifies interval-bounded trigonometric equation/inequality witnesses `(t, c, s)`
/// satisfying `t_lo <= t_0 < ... < t_{m-1} <= t_hi`, `c^2 + s^2 = 1`, tangent-half-angle
/// parameterization, residual `= 0` or `>= 0`, and optional complete Weierstrass factorization.
pub fn check_trig_interval_q(
    spec: &TrigIntervalSpec,
    points: &[TrigWitnessPoint],
    witness: &TrigIntervalWitness,
    is_complete: bool,
    budget: &Budget,
) -> Result<(), CertError> {
    if witness.points != points {
        return Err(CertError::ConclusionMismatch);
    }
    if points.len() > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    let bits = budget.max_int_bits;
    let t_lo = spec.t_lo.to_exact(bits)?;
    let t_hi = spec.t_hi.to_exact(bits)?;
    if t_lo.cmp_exact(&t_hi).is_gt() {
        return Err(CertError::NonCanonicalWitness);
    }
    let poly = parse_mv_poly(2, &spec.trig_poly, budget)?;
    if is_complete {
        if spec.kind != TrigIntervalKind::Equation || witness.complete_factor.is_none() {
            return Err(CertError::CompletenessUnproved);
        }
    } else if witness.complete_factor.is_some() || points.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    check_trig_points(spec.kind, &poly, points, &t_lo, &t_hi, bits)?;
    if let Some(cf) = &witness.complete_factor {
        verify_weierstrass_completeness(&poly, points, cf, (&t_lo, &t_hi), budget)?;
    }
    Ok(())
}

fn verify_weierstrass_completeness(
    poly: &[ExactMvTerm],
    points: &[TrigWitnessPoint],
    cf: &crate::schema_v43::SplitFactorWitness,
    bounds: (&ExactRat, &ExactRat),
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let w_poly = expand_weierstrass_poly(poly, budget)?;
    let (factored, _, parsed) = verify_split_factor(cf, budget)?;
    if factored != w_poly {
        return Err(CertError::ConclusionMismatch);
    }
    let mut expected_ts = Vec::new();
    for (r_cert, _) in &parsed {
        let r_ex = r_cert.to_exact(bits)?;
        if !r_ex.cmp_exact(bounds.0).is_lt() && !r_ex.cmp_exact(bounds.1).is_gt() {
            expected_ts.push(r_cert.clone());
        }
    }
    let claimed_ts: Vec<CertRat> = points.iter().map(|p| p.half_tan.clone()).collect();
    if claimed_ts != expected_ts {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn check_trig_points(
    kind: TrigIntervalKind,
    poly: &[ExactMvTerm],
    points: &[TrigWitnessPoint],
    t_lo: &ExactRat,
    t_hi: &ExactRat,
    bits: u64,
) -> Result<(), CertError> {
    let one = ExactRat::one();
    let two = CertRat::from_int(2).to_exact(bits)?;
    let mut prev_t: Option<ExactRat> = None;
    for pt in points {
        let t = pt.half_tan.to_exact(bits)?;
        let c = pt.cos_val.to_exact(bits)?;
        let s = pt.sin_val.to_exact(bits)?;
        if t.cmp_exact(t_lo).is_lt() || t.cmp_exact(t_hi).is_gt() {
            return Err(CertError::ConclusionMismatch);
        }
        if prev_t.as_ref().is_some_and(|p| !p.cmp_exact(&t).is_lt()) {
            return Err(CertError::NonCanonicalWitness);
        }
        let t2 = t.checked_mul(&t, bits)?;
        let den = one.checked_add(&t2, bits)?;
        let num_c = one.checked_sub(&t2, bits)?;
        let num_s = two.checked_mul(&t, bits)?;
        let circle = c
            .checked_mul(&c, bits)?
            .checked_add(&s.checked_mul(&s, bits)?, bits)?;
        if circle != one
            || c.checked_mul(&den, bits)? != num_c
            || s.checked_mul(&den, bits)? != num_s
        {
            return Err(CertError::ConclusionMismatch);
        }
        let res = mv_eval(poly, &[c, s], bits)?;
        let ok = match kind {
            TrigIntervalKind::Equation => res.is_zero(),
            TrigIntervalKind::InequalityGe => res.sign_i8() >= 0,
        };
        if !ok {
            return Err(CertError::ConclusionMismatch);
        }
        prev_t = Some(t);
    }
    Ok(())
}

fn expand_weierstrass_poly(
    poly: &[ExactMvTerm],
    budget: &Budget,
) -> Result<Vec<ExactRat>, CertError> {
    let bits = budget.max_int_bits;
    let total_deg = poly
        .iter()
        .map(|t| t.exps[0].saturating_add(t.exps[1]))
        .max()
        .unwrap_or(0);
    if (total_deg as usize).saturating_mul(2) > budget.max_degree {
        return Err(CertError::BudgetExceeded("polynomial_degree"));
    }
    let one = ExactRat::one();
    let zero = ExactRat::zero();
    let two = CertRat::from_int(2).to_exact(bits)?;
    let cos_num = vec![one.clone(), zero.clone(), one.neg()];
    let sin_num = vec![zero, two];
    let den_poly = vec![one.clone(), ExactRat::zero(), one];
    let mut acc: Vec<ExactRat> = Vec::new();
    for t in poly {
        let e_c = t.exps[0];
        let e_s = t.exps[1];
        let e_d = total_deg.saturating_sub(e_c.saturating_add(e_s));
        let p_c = poly_pow(&cos_num, e_c, budget)?;
        let p_s = poly_pow(&sin_num, e_s, budget)?;
        let p_d = poly_pow(&den_poly, e_d, budget)?;
        let prod = poly_mul(&poly_mul(&p_c, &p_s, budget)?, &p_d, budget)?;
        acc = poly_add(&acc, &poly_scale(&t.coeff, &prod, bits)?, bits)?;
    }
    Ok(acc)
}
