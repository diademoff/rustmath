//! Independent Micro-TCB checker for `v4.3.0` 1-parameter algebraic quantifier /
//! quadratic root-count partition (`ParamQuantifierQ`).

use crate::area_sign::check_all_real_roots_listed;
use crate::ineq_q::{push_coalesced, validate_claimed_intervals};
use crate::ode_poly_q::{poly_eval, poly_scale};
use crate::poly_q::{decode_canonical_witness, poly_mul, poly_sub};
use crate::rat::{CertRat, ExactRat};
use crate::schema_types::{CertBound, CertInterval};
use crate::schema_v43::{ParamQuantKind, ParamQuantifierSpec, ParamQuantifierWitness};
use crate::v43_alg_q::closed_point;
use crate::{Budget, CertError};

#[derive(Clone, Copy, PartialEq, Eq)]
enum QuadRootCard {
    Finite(u8),
    AllReals,
}

struct QuadPolys {
    a: Vec<ExactRat>,
    b: Vec<ExactRat>,
    c: Vec<ExactRat>,
    disc: Vec<ExactRat>,
}

fn matches_quantifier(card: QuadRootCard, q: ParamQuantKind) -> bool {
    match q {
        ParamQuantKind::Exists => !matches!(card, QuadRootCard::Finite(0)),
        ParamQuantKind::Forall => matches!(card, QuadRootCard::AllReals),
        ParamQuantKind::ExactCard { count } => {
            matches!(card, QuadRootCard::Finite(n) if n == count)
        }
    }
}

fn classify_quad_at(
    polys: &QuadPolys,
    param: &ExactRat,
    bits: u64,
) -> Result<QuadRootCard, CertError> {
    if !poly_eval(&polys.a, param, bits)?.is_zero() {
        let vd = poly_eval(&polys.disc, param, bits)?;
        return Ok(match vd.sign_i8() {
            s if s < 0 => QuadRootCard::Finite(0),
            0 => QuadRootCard::Finite(1),
            _ => QuadRootCard::Finite(2),
        });
    }
    if !poly_eval(&polys.b, param, bits)?.is_zero() {
        return Ok(QuadRootCard::Finite(1));
    }
    if !poly_eval(&polys.c, param, bits)?.is_zero() {
        return Ok(QuadRootCard::Finite(0));
    }
    Ok(QuadRootCard::AllReals)
}

fn check_critical_completeness(
    polys: &QuadPolys,
    crit: &[ExactRat],
    bits: u64,
) -> Result<(), CertError> {
    if !polys.a.is_empty() {
        check_all_real_roots_listed(&polys.a, crit, bits)?;
        check_all_real_roots_listed(&polys.disc, crit, bits)?;
        for r in crit {
            let root_a = poly_eval(&polys.a, r, bits)?.is_zero();
            let root_d = !polys.disc.is_empty() && poly_eval(&polys.disc, r, bits)?.is_zero();
            if !root_a && !root_d {
                return Err(CertError::NonCanonicalWitness);
            }
        }
        return Ok(());
    }
    let active = if !polys.b.is_empty() {
        &polys.b
    } else {
        &polys.c
    };
    if active.is_empty() {
        return if crit.is_empty() {
            Ok(())
        } else {
            Err(CertError::NonCanonicalWitness)
        };
    }
    check_all_real_roots_listed(active, crit, bits)?;
    for r in crit {
        if !poly_eval(active, r, bits)?.is_zero() {
            return Err(CertError::NonCanonicalWitness);
        }
    }
    Ok(())
}

fn parse_partition_witness(
    witness: &ParamQuantifierWitness,
    budget: &Budget,
) -> Result<(Vec<ExactRat>, Vec<ExactRat>), CertError> {
    if witness.critical_points.len() > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    if witness.cell_samples.len() != witness.critical_points.len() + 1 {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let bits = budget.max_int_bits;
    let mut crit = Vec::with_capacity(witness.critical_points.len());
    for pt in &witness.critical_points {
        let ex = pt.to_exact(bits)?;
        if crit
            .last()
            .is_some_and(|p: &ExactRat| !p.cmp_exact(&ex).is_lt())
        {
            return Err(CertError::NonCanonicalWitness);
        }
        crit.push(ex);
    }
    let mut samples = Vec::with_capacity(witness.cell_samples.len());
    for (idx, s_raw) in witness.cell_samples.iter().enumerate() {
        let s = s_raw.to_exact(bits)?;
        if idx > 0 && !crit[idx - 1].cmp_exact(&s).is_lt() {
            return Err(CertError::NonCanonicalWitness);
        }
        if idx < crit.len() && !s.cmp_exact(&crit[idx]).is_lt() {
            return Err(CertError::NonCanonicalWitness);
        }
        samples.push(s);
    }
    Ok((crit, samples))
}

fn build_param_intervals(
    polys: &QuadPolys,
    quantifier: ParamQuantKind,
    crit_raw: &[CertRat],
    crit: &[ExactRat],
    samples: &[ExactRat],
    bits: u64,
) -> Result<Vec<CertInterval>, CertError> {
    let k = crit.len();
    let mut expected: Vec<CertInterval> = Vec::new();
    for (idx, sample) in samples.iter().enumerate() {
        if matches_quantifier(classify_quad_at(polys, sample, bits)?, quantifier) {
            let lower = CertBound {
                value: idx.checked_sub(1).map(|j| crit_raw[j].clone()),
                closed: false,
            };
            let upper = CertBound {
                value: (idx < k).then(|| crit_raw[idx].clone()),
                closed: false,
            };
            push_coalesced(&mut expected, CertInterval { lower, upper });
        }
        if idx < k && matches_quantifier(classify_quad_at(polys, &crit[idx], bits)?, quantifier) {
            push_coalesced(&mut expected, closed_point(crit_raw[idx].clone()));
        }
    }
    Ok(expected)
}

/// Verifies 1-parameter algebraic quantifier / root-count partition for `A(a)x^2 + B(a)x + C(a) = 0`
/// by certifying completeness of critical points (`A(a) = 0` or `D(a) = 0`), verifying every critical
/// point and interior cell sample via exact rational discriminant arithmetic, and coalescing cells.
pub fn check_param_quantifier_q(
    spec: &ParamQuantifierSpec,
    claimed: &[CertInterval],
    witness: &ParamQuantifierWitness,
    budget: &Budget,
) -> Result<(), CertError> {
    if let ParamQuantKind::ExactCard { count } = spec.quantifier
        && count > 2
    {
        return Err(CertError::NonCanonicalWitness);
    }
    let bits = budget.max_int_bits;
    validate_claimed_intervals(claimed, bits)?;
    let a = decode_canonical_witness(&spec.poly_a, budget)?;
    let b = decode_canonical_witness(&spec.poly_b, budget)?;
    let c = decode_canonical_witness(&spec.poly_c, budget)?;
    let four = CertRat::from_int(4).to_exact(bits)?;
    let disc = poly_sub(
        &poly_mul(&b, &b, budget)?,
        &poly_scale(&four, &poly_mul(&a, &c, budget)?, bits)?,
        bits,
    )?;
    let polys = QuadPolys { a, b, c, disc };
    let (crit, samples) = parse_partition_witness(witness, budget)?;
    check_critical_completeness(&polys, &crit, bits)?;
    let expected = build_param_intervals(
        &polys,
        spec.quantifier,
        &witness.critical_points,
        &crit,
        &samples,
        bits,
    )?;
    if claimed != expected.as_slice() {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
