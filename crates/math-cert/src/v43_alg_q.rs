//! Independent Micro-TCB checkers for `v4.3.0` algebraic routes:
//! `LogExpSubstQ` (guarded log/exp substitution) and `AbsPiecewiseQ` (piecewise-abs inequality).

use core::cmp::Ordering;

use crate::area_sign::{check_all_sign_changes_listed, side_sign};
use crate::ineq_q::{
    build_canonical_intervals, expand_sorted_factors, push_coalesced, sign_matches,
    validate_claimed_intervals,
};
use crate::ode_poly_q::{poly_eval, poly_scale};
use crate::poly_q::{decode_canonical_witness, poly_add, poly_mul};
use crate::rat::{CertRat, ExactRat};
use crate::schema_types::{CertBound, CertInterval, CertRelOp};
use crate::schema_v43::{
    AbsCellWitness, AbsPiecewiseSpec, AbsPiecewiseWitness, LogExpSubstKind, LogExpSubstSpec,
    LogExpSubstWitness, SplitFactorWitness,
};
use crate::v43_opt_area_q::eval_sos_poly;
use crate::{Budget, CertError};

pub(crate) type SplitResult = (Vec<ExactRat>, i8, Vec<(CertRat, u32)>);

/// Expands `leading * prod_i (x - r_i)^m_i * pos_cofactor(x)`, certifying `pos_cofactor > 0`.
pub(crate) fn verify_split_factor(
    sf: &SplitFactorWitness,
    budget: &Budget,
) -> Result<SplitResult, CertError> {
    let bits = budget.max_int_bits;
    let lead = sf.leading.to_exact(bits)?;
    if lead.is_zero() {
        return Err(CertError::NonCanonicalWitness);
    }
    let (mut poly, parsed) = expand_sorted_factors(&lead, &sf.factors, budget)?;
    if let Some(pc) = &sf.pos_cofactor {
        let q = decode_canonical_witness(&pc.poly, budget)?;
        if q.len() <= 1 || pc.sos_terms.is_empty() {
            return Err(CertError::NonCanonicalWitness);
        }
        let c0 = pc.pos_const.to_exact(bits)?;
        if c0.sign_i8() <= 0 {
            return Err(CertError::NonCanonicalWitness);
        }
        let sos = eval_sos_poly(&pc.sos_terms, budget)?;
        if poly_add(&[c0], &sos, bits)? != q {
            return Err(CertError::ConclusionMismatch);
        }
        poly = poly_mul(&poly, &q, budget)?;
    }
    Ok((poly, lead.sign_i8(), parsed))
}

fn is_admissible_u(
    kind: LogExpSubstKind,
    r_ex: &ExactRat,
    guards: &[Vec<ExactRat>],
    bits: u64,
) -> Result<bool, CertError> {
    if kind == LogExpSubstKind::ExpPos && r_ex.sign_i8() <= 0 {
        return Ok(false);
    }
    for g in guards {
        if poly_eval(g, r_ex, bits)?.sign_i8() <= 0 {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Verifies guarded log/exp polynomial reduction `P(u) = 0` over `Q[u]` with exact
/// cofactor factorization and strict positivity/domain partitioning into `(kept_u, rejected_u)`.
pub fn check_log_exp_subst_q(
    spec: &LogExpSubstSpec,
    kept_u: &[CertRat],
    rejected_u: &[CertRat],
    witness: &LogExpSubstWitness,
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let base = spec.base.to_exact(bits)?;
    if base.sign_i8() <= 0 || base == ExactRat::one() {
        return Err(CertError::NonCanonicalWitness);
    }
    let poly_u = decode_canonical_witness(&spec.poly_u, budget)?;
    if poly_u.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    if spec.positive_guards.len() > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    let mut guards = Vec::with_capacity(spec.positive_guards.len());
    for g in &spec.positive_guards {
        guards.push(decode_canonical_witness(g, budget)?);
    }
    let (factored, _, parsed) = verify_split_factor(&witness.factorization, budget)?;
    if factored != poly_u {
        return Err(CertError::ConclusionMismatch);
    }
    let (mut exp_kept, mut exp_rej) = (Vec::new(), Vec::new());
    for (r_cert, _) in &parsed {
        let r_ex = r_cert.to_exact(bits)?;
        if is_admissible_u(spec.kind, &r_ex, &guards, bits)? {
            exp_kept.push(r_cert.clone());
        } else {
            exp_rej.push(r_cert.clone());
        }
    }
    if kept_u != exp_kept.as_slice() || rejected_u != exp_rej.as_slice() {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies piecewise-abs polynomial inequality `sum_j w_j |A_j(x)| + B(x) rel 0`,
/// checking sorted breakpoints, sign constancy per cell, piece reconstruction, and
/// complete canonical interval sign-chart coalescing.
pub fn check_abs_piecewise_q(
    spec: &AbsPiecewiseSpec,
    claimed: &[CertInterval],
    witness: &AbsPiecewiseWitness,
    budget: &Budget,
) -> Result<(), CertError> {
    if spec.abs_terms.len() > budget.max_nodes || witness.breakpoints.len() > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    if witness.cells.len() != witness.breakpoints.len() + 1 {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let bits = budget.max_int_bits;
    validate_claimed_intervals(claimed, bits)?;
    let bp_exact = parse_strict_points(&witness.breakpoints, bits)?;
    let base_poly = decode_canonical_witness(&spec.base_poly, budget)?;
    let mut terms = Vec::with_capacity(spec.abs_terms.len());
    for t in &spec.abs_terms {
        let w = t.weight.to_exact(bits)?;
        let inner = decode_canonical_witness(&t.inner, budget)?;
        check_all_sign_changes_listed(&inner, &bp_exact, bits)?;
        terms.push((w, inner));
    }
    let expected = build_abs_solution(spec.rel, &base_poly, &terms, &bp_exact, witness, budget)?;
    if claimed != expected.as_slice() {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn build_abs_solution(
    rel: CertRelOp,
    base_poly: &[ExactRat],
    terms: &[(ExactRat, Vec<ExactRat>)],
    bp_exact: &[ExactRat],
    witness: &AbsPiecewiseWitness,
    budget: &Budget,
) -> Result<Vec<CertInterval>, CertError> {
    let bits = budget.max_int_bits;
    let k = bp_exact.len();
    let mut expected: Vec<CertInterval> = Vec::new();
    for (idx, cell) in witness.cells.iter().enumerate() {
        let sample = cell_sample_point(bp_exact, idx, bits)?;
        let lo = idx
            .checked_sub(1)
            .map(|j| (&witness.breakpoints[j], &bp_exact[j]));
        let hi = (idx < k).then(|| (&witness.breakpoints[idx], &bp_exact[idx]));
        let ctx = AbsCellCtx {
            rel,
            base: base_poly,
            terms,
            sample: &sample,
            bounds: (lo, hi),
        };
        verify_abs_cell(&ctx, cell, &mut expected, budget)?;
        if idx < k {
            let val = eval_abs_expr_at(base_poly, terms, &bp_exact[idx], bits)?;
            if sign_matches(rel, val.sign_i8()) {
                push_coalesced(
                    &mut expected,
                    closed_point(witness.breakpoints[idx].clone()),
                );
            }
        }
    }
    Ok(expected)
}

pub(crate) fn closed_point(pt: CertRat) -> CertInterval {
    CertInterval {
        lower: CertBound {
            value: Some(pt.clone()),
            closed: true,
        },
        upper: CertBound {
            value: Some(pt),
            closed: true,
        },
    }
}

type OpenCellBounds<'a> = (
    Option<(&'a CertRat, &'a ExactRat)>,
    Option<(&'a CertRat, &'a ExactRat)>,
);

struct AbsCellCtx<'a> {
    rel: CertRelOp,
    base: &'a [ExactRat],
    terms: &'a [(ExactRat, Vec<ExactRat>)],
    sample: &'a ExactRat,
    bounds: OpenCellBounds<'a>,
}

fn verify_abs_cell(
    ctx: &AbsCellCtx<'_>,
    cell: &AbsCellWitness,
    out: &mut Vec<CertInterval>,
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    if cell.abs_signs.len() != ctx.terms.len() {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let mut recon = ctx.base.to_vec();
    for ((w, inner), &pos) in ctx.terms.iter().zip(cell.abs_signs.iter()) {
        if !inner.is_empty() && (side_sign(inner, ctx.sample, false, bits)? > 0) != pos {
            return Err(CertError::ConclusionMismatch);
        }
        let sw = if pos { w.clone() } else { w.neg() };
        recon = poly_add(&recon, &poly_scale(&sw, inner, bits)?, bits)?;
    }
    if decode_canonical_witness(&cell.piece_poly, budget)? != recon {
        return Err(CertError::ConclusionMismatch);
    }
    if recon.is_empty() {
        if cell.factorization.is_some() {
            return Err(CertError::NonCanonicalWitness);
        }
        if matches!(ctx.rel, CertRelOp::Le | CertRelOp::Ge) {
            push_coalesced(out, open_cell_interval(ctx.bounds));
        }
        return Ok(());
    }
    let Some(sf) = &cell.factorization else {
        return Err(CertError::NonCanonicalWitness);
    };
    let (factored, lead_sign, parsed) = verify_split_factor(sf, budget)?;
    if factored != recon {
        return Err(CertError::ConclusionMismatch);
    }
    for iv in build_canonical_intervals(ctx.rel, lead_sign, &parsed) {
        if let Some(clipped) = intersect_open_cell(&iv, ctx.bounds, bits)? {
            push_coalesced(out, clipped);
        }
    }
    Ok(())
}

fn open_cell_interval(bounds: OpenCellBounds<'_>) -> CertInterval {
    CertInterval {
        lower: CertBound {
            value: bounds.0.map(|(c, _)| c.clone()),
            closed: false,
        },
        upper: CertBound {
            value: bounds.1.map(|(c, _)| c.clone()),
            closed: false,
        },
    }
}

fn intersect_open_cell(
    iv: &CertInterval,
    bounds: OpenCellBounds<'_>,
    bits: u64,
) -> Result<Option<CertInterval>, CertError> {
    let lower = clamp_bound(&iv.lower, bounds.0, true, bits)?;
    let upper = clamp_bound(&iv.upper, bounds.1, false, bits)?;
    if let (Some(lo_c), Some(hi_c)) = (&lower.value, &upper.value) {
        let ord = lo_c.to_exact(bits)?.cmp_exact(&hi_c.to_exact(bits)?);
        if ord == Ordering::Greater || (ord == Ordering::Equal && !(lower.closed && upper.closed)) {
            return Ok(None);
        }
    }
    Ok(Some(CertInterval { lower, upper }))
}

fn clamp_bound(
    b: &CertBound,
    limit: Option<(&CertRat, &ExactRat)>,
    is_lower: bool,
    bits: u64,
) -> Result<CertBound, CertError> {
    let Some((lim_c, lim_ex)) = limit else {
        return Ok(b.clone());
    };
    if let Some(val_c) = &b.value {
        let ord = val_c.to_exact(bits)?.cmp_exact(lim_ex);
        if (is_lower && ord == Ordering::Greater) || (!is_lower && ord == Ordering::Less) {
            return Ok(b.clone());
        }
    }
    Ok(CertBound {
        value: Some(lim_c.clone()),
        closed: false,
    })
}

fn parse_strict_points(raw: &[CertRat], bits: u64) -> Result<Vec<ExactRat>, CertError> {
    let mut out = Vec::with_capacity(raw.len());
    for r in raw {
        let ex = r.to_exact(bits)?;
        if out
            .last()
            .is_some_and(|p: &ExactRat| !p.cmp_exact(&ex).is_lt())
        {
            return Err(CertError::NonCanonicalWitness);
        }
        out.push(ex);
    }
    Ok(out)
}

fn cell_sample_point(bp: &[ExactRat], idx: usize, bits: u64) -> Result<ExactRat, CertError> {
    if bp.is_empty() {
        return Ok(ExactRat::zero());
    }
    if idx == 0 {
        return bp[0].checked_sub(&ExactRat::one(), bits);
    }
    if idx == bp.len() {
        return bp[idx - 1].checked_add(&ExactRat::one(), bits);
    }
    let two = CertRat::from_int(2).to_exact(bits)?;
    bp[idx - 1]
        .checked_add(&bp[idx], bits)?
        .checked_div(&two, bits)
}

fn eval_abs_expr_at(
    base: &[ExactRat],
    terms: &[(ExactRat, Vec<ExactRat>)],
    x: &ExactRat,
    bits: u64,
) -> Result<ExactRat, CertError> {
    let mut acc = poly_eval(base, x, bits)?;
    for (w, inner) in terms {
        let v = poly_eval(inner, x, bits)?.abs();
        acc = acc.checked_add(&w.checked_mul(&v, bits)?, bits)?;
    }
    Ok(acc)
}
