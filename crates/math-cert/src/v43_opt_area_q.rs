//! Independent Micro-TCB checkers for `v4.3.0` global polynomial optimization (`OptExtremumQ`)
//! and piecewise-polynomial planar region area (`PlanarAreaQ`).

use crate::area_sign::check_partition;
use crate::ode_poly_q::{parse_canonical_poly, poly_deriv, poly_eval, poly_scale};
use crate::poly_q::{decode_canonical_witness, poly_add, poly_mul, poly_sub};
use crate::rat::{CertRat, ExactRat};
use crate::schema_v43::{
    OptExtremumSpec, OptExtremumWitness, OptKind, PlanarAreaSpec, PlanarAreaWitness, SosTerm,
};
use crate::{Budget, CertError};

/// Evaluates an SOS sum `sum_k c_k * q_k(x)^2`, enforcing `c_k > 0` and canonical nonzero `q_k`.
pub(crate) fn eval_sos_poly(
    terms: &[SosTerm],
    budget: &Budget,
) -> Result<Vec<ExactRat>, CertError> {
    if terms.len() > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    let bits = budget.max_int_bits;
    let mut acc: Vec<ExactRat> = Vec::new();
    for term in terms {
        let c = term.coeff.to_exact(bits)?;
        if c.sign_i8() <= 0 {
            return Err(CertError::NonCanonicalWitness);
        }
        let q = decode_canonical_witness(&term.poly, budget)?;
        if q.is_empty() {
            return Err(CertError::NonCanonicalWitness);
        }
        let q_sq = poly_mul(&q, &q, budget)?;
        let scaled = poly_scale(&c, &q_sq, bits)?;
        acc = poly_add(&acc, &scaled, bits)?;
    }
    Ok(acc)
}

/// Verifies global polynomial extremum `p(x) >= m` (or `<= M`) via exact SOS identity
/// `p(x) - m = sum_k c_k * q_k(x)^2` (`c_k > 0`) plus rational attainment `p(x_0) = m`.
pub fn check_opt_extremum_q(
    spec: &OptExtremumSpec,
    value: &CertRat,
    attainer: &CertRat,
    witness: &OptExtremumWitness,
    budget: &Budget,
) -> Result<(), CertError> {
    if &witness.attainer != attainer {
        return Err(CertError::ConclusionMismatch);
    }
    let bits = budget.max_int_bits;
    let p = decode_canonical_witness(&spec.poly, budget)?;
    let val = value.to_exact(bits)?;
    let x0 = attainer.to_exact(bits)?;
    if poly_eval(&p, &x0, bits)? != val {
        return Err(CertError::ConclusionMismatch);
    }
    let val_poly = if val.is_zero() { Vec::new() } else { vec![val] };
    let target = match spec.kind {
        OptKind::GlobalMin => poly_sub(&p, &val_poly, bits)?,
        OptKind::GlobalMax => poly_sub(&val_poly, &p, bits)?,
    };
    let sos = eval_sos_poly(&witness.sos_terms, budget)?;
    if sos != target {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn decode_antideriv(raw: &[CertRat], budget: &Budget) -> Result<Vec<ExactRat>, CertError> {
    if raw.len() > budget.max_degree.saturating_add(2) {
        return Err(CertError::BudgetExceeded("polynomial_degree"));
    }
    parse_canonical_poly(raw, budget.max_int_bits)
}

/// Verifies piecewise-polynomial planar area `sum_i integral_{x_i}^{x_{i+1}} (U_i - L_i) dx = A`
/// with strictly sorted breakpoints, exact antiderivatives `F_i' = U_i - L_i`, and exact Sturm
/// sign-constancy plus nonnegative strip area proving `U_i(x) >= L_i(x)` on every `[x_i, x_{i+1}]`.
pub fn check_planar_area_q(
    spec: &PlanarAreaSpec,
    area: &CertRat,
    witness: &PlanarAreaWitness,
    budget: &Budget,
) -> Result<(), CertError> {
    if spec.breakpoints.len() > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    if spec.breakpoints.len() < 2
        || spec.pieces.len() + 1 != spec.breakpoints.len()
        || witness.antiderivs.len() != spec.pieces.len()
    {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let bits = budget.max_int_bits;
    let claimed = area.to_exact(bits)?;
    let mut pts = Vec::with_capacity(spec.breakpoints.len());
    for bp in &spec.breakpoints {
        let ex = bp.to_exact(bits)?;
        if pts
            .last()
            .is_some_and(|prev: &ExactRat| !prev.cmp_exact(&ex).is_lt())
        {
            return Err(CertError::NonCanonicalWitness);
        }
        pts.push(ex);
    }
    let mut total = ExactRat::zero();
    for (idx, (piece, f_raw)) in spec
        .pieces
        .iter()
        .zip(witness.antiderivs.iter())
        .enumerate()
    {
        let sub = check_area_strip(piece, f_raw, &pts[idx], &pts[idx + 1], budget)?;
        total = total.checked_add(&sub, bits)?;
    }
    if total != claimed {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn check_area_strip(
    piece: &crate::schema_v43::PlanarAreaPiece,
    f_raw: &[CertRat],
    a: &ExactRat,
    b: &ExactRat,
    budget: &Budget,
) -> Result<ExactRat, CertError> {
    let bits = budget.max_int_bits;
    let upper = decode_canonical_witness(&piece.upper, budget)?;
    let lower = decode_canonical_witness(&piece.lower, budget)?;
    let diff = poly_sub(&upper, &lower, bits)?;
    let antideriv = decode_antideriv(f_raw, budget)?;
    if poly_deriv(&antideriv, bits)? != diff {
        return Err(CertError::ConclusionMismatch);
    }
    // Zero sign-changing roots in (a, b) plus nonnegative integral certifies U_i >= L_i on [a, b].
    check_partition(&diff, &[a.clone(), b.clone()], bits)?;
    let sub =
        poly_eval(&antideriv, b, bits)?.checked_sub(&poly_eval(&antideriv, a, bits)?, bits)?;
    let sgn = sub.sign_i8();
    if sgn < 0 || (!diff.is_empty() && sgn <= 0) {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(sub)
}
