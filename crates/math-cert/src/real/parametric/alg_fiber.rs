//! Independent exact fiber verification over an irrational algebraic parameter
//! `alpha in (lo, hi)` defined by square-free `M(a) = 0`.
//!
//! Uses dynamic evaluation mod `M(a)` and `math-cert`'s own `tarski` sign oracle.
//! Zero root search occurs here; the witness supplies `cover` and rational root
//! points/brackets, and this module independently checks divisibility,
//! square-freeness, exact global Sturm root count, and cell-by-cell signs.
#![forbid(unsafe_code)]

use super::alg_field::AlgField;
use super::bipoly::{BiP, parse_bipoly};
use super::eval::eval_pred_dag_on_signs;
use super::program::{CompiledPredDag, PolyPool};
use super::wire::{AlgebraicFiberWitness, Degeneracy, FiberPoint, FiberSummary};
use crate::real::{
    Meter, Result, State,
    arithmetic::{P, constant, rational},
};
use crate::{CertError, ExactRat as Q};

type AlgPoly = Vec<P>;

fn trim_ap(p: &mut AlgPoly, f: &AlgField, m: &mut Meter<'_>) -> Result<()> {
    while let Some(top) = p.last() {
        if f.sign(top, m)? == 0 {
            p.pop();
        } else {
            break;
        }
    }
    Ok(())
}

fn specialize_bi(p: &[P], f: &AlgField, m: &mut Meter<'_>) -> Result<AlgPoly> {
    let mut out = Vec::with_capacity(p.len());
    for c in p {
        out.push(f.reduce(c, m)?);
    }
    trim_ap(&mut out, f, m)?;
    Ok(out)
}

fn ap_deriv(p: &AlgPoly, f: &AlgField, m: &mut Meter<'_>) -> Result<AlgPoly> {
    if p.len() <= 1 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(p.len() - 1);
    for (k, c) in p.iter().enumerate().skip(1) {
        let ki = i64::try_from(k).map_err(|_| CertError::BudgetExceeded("degree"))?;
        let kr = Q::from_pair(ki, 1, m.bits())?;
        let scaled = m.product(c, &constant(kr))?;
        out.push(f.reduce(&scaled, m)?);
    }
    trim_ap(&mut out, f, m)?;
    Ok(out)
}

fn ap_div_rem(
    a: &AlgPoly,
    d: &AlgPoly,
    f: &mut AlgField,
    m: &mut Meter<'_>,
) -> Result<(AlgPoly, AlgPoly)> {
    let dlc = d.last().ok_or(CertError::NonCanonicalWitness)?.clone();
    let mut r = a.clone();
    trim_ap(&mut r, f, m)?;
    if r.len() < d.len() {
        return Ok((Vec::new(), r));
    }
    let inv_lc = f.inv(&dlc, m)?;
    let q_len = r.len() - d.len() + 1;
    let mut q = vec![Vec::new(); q_len];
    while r.len() >= d.len() {
        m.pay(d.len(), 0)?;
        let shift = r.len() - d.len();
        let top = r.last().ok_or(CertError::NonCanonicalWitness)?.clone();
        let k = f.mul(&top, &inv_lc, m)?;
        for (slot, dc) in r[shift..].iter_mut().zip(d) {
            let prod = f.mul(&k, dc, m)?;
            let sub = m.combine(slot, &prod, true)?;
            *slot = f.reduce(&sub, m)?;
        }
        q[shift] = k;
        trim_ap(&mut r, f, m)?;
    }
    trim_ap(&mut q, f, m)?;
    Ok((q, r))
}

fn ap_gcd(mut a: AlgPoly, mut d: AlgPoly, f: &mut AlgField, m: &mut Meter<'_>) -> Result<AlgPoly> {
    trim_ap(&mut a, f, m)?;
    trim_ap(&mut d, f, m)?;
    while !d.is_empty() {
        let r = ap_div_rem(&a, &d, f, m)?.1;
        a = d;
        d = r;
    }
    Ok(a)
}

fn ap_sqfree(p: &AlgPoly, f: &mut AlgField, m: &mut Meter<'_>) -> Result<AlgPoly> {
    if p.len() <= 1 {
        return Ok(Vec::new());
    }
    let dp = ap_deriv(p, f, m)?;
    let g = ap_gcd(p.clone(), dp, f, m)?;
    Ok(ap_div_rem(p, &g, f, m)?.0)
}

fn ap_eval_x_sign(p: &AlgPoly, x: &Q, f: &AlgField, m: &mut Meter<'_>) -> Result<i8> {
    let mut acc = Vec::new();
    let x_c = constant(x.clone());
    for c in p.iter().rev() {
        let scaled = m.product(&acc, &x_c)?;
        acc = m.combine(&scaled, c, false)?;
    }
    f.sign(&acc, m)
}

fn sturm_total_roots(p: &AlgPoly, f: &mut AlgField, m: &mut Meter<'_>) -> Result<usize> {
    if p.len() <= 1 {
        return Ok(0);
    }
    let mut a = p.clone();
    let mut d = ap_deriv(p, f, m)?;
    let (mut neg_inf, mut pos_inf) = (Vec::new(), Vec::new());
    loop {
        let lc = a.last().ok_or(CertError::NonCanonicalWitness)?;
        let hi = f.sign(lc, m)?;
        let lo = if a.len().is_multiple_of(2) { -hi } else { hi };
        neg_inf.push(lo);
        pos_inf.push(hi);
        if d.is_empty() {
            if a.len() != 1 {
                return Err(CertError::NonCanonicalWitness);
            }
            break;
        }
        let rem = ap_div_rem(&a, &d, f, m)?.1;
        let mut neg_rem = Vec::with_capacity(rem.len());
        for c in rem {
            neg_rem.push(m.combine(&[], &c, true)?);
        }
        a = d;
        d = neg_rem;
    }
    Ok(variations(&neg_inf).saturating_sub(variations(&pos_inf)))
}

fn variations(signs: &[i8]) -> usize {
    let mut prev = 0i8;
    let mut count = 0usize;
    for &s in signs {
        if s == 0 {
            continue;
        }
        if prev != 0 && prev * s < 0 {
            count += 1;
        }
        prev = s;
    }
    count
}

enum FiberPos {
    Rational(Q),
    Box(Q, Q),
}

fn interior_q(a: Option<&Q>, b: Option<&Q>, m: &mut Meter<'_>) -> Result<Q> {
    m.pay(4, 4 * size_of::<Q>())?;
    if a.is_none_or(|x| x.sign_i8() < 0) && b.is_none_or(|x| x.sign_i8() > 0) {
        return Ok(Q::zero());
    }
    let bits = m.bits();
    match (a, b) {
        (Some(lo), Some(hi)) => lo
            .checked_add(hi, bits)?
            .checked_div(&Q::one().checked_add(&Q::one(), bits)?, bits),
        (Some(lo), None) => lo.checked_add(&Q::one(), bits),
        (None, Some(hi)) => hi.checked_sub(&Q::one(), bits),
        (None, None) => Ok(Q::zero()),
    }
}

/// Independently verifies the algebraic fiber witness at `a = alpha`, returns
/// the exact `FiberSummary` and any degeneracies detected on this fiber.
pub(super) fn replay_algebraic_fiber(
    pred: &CompiledPredDag,
    assumptions: &[CompiledPredDag],
    pool: &PolyPool,
    factors: &[BiP],
    witness: &AlgebraicFiberWitness,
    field: &mut AlgField,
    m: &mut Meter<'_>,
) -> Result<(FiberSummary, Vec<Degeneracy>)> {
    let cover_bi = parse_bipoly(&witness.cover, m)?;
    let cover = specialize_bi(&cover_bi, field, m)?;
    if cover.is_empty() || cover.len() != cover_bi.len() {
        return Err(CertError::NonCanonicalWitness);
    }
    let expected_roots = sturm_total_roots(&cover, field, m)?;
    if witness.points.len() != expected_roots {
        return Err(CertError::CompletenessUnproved);
    }
    let (spec_polys, sqfree_polys, mut degens) = specialize_pool(pool, &cover, field, m)?;
    detect_factor_collisions(factors, field, &mut degens, m)?;
    let positions = verify_fiber_positions(&cover, &witness.points, field, m)?;
    let summary = evaluate_fiber_cells(
        pred,
        assumptions,
        &spec_polys,
        &sqfree_polys,
        &positions,
        field,
        m,
    )?;
    degens.sort();
    Ok((summary, degens))
}

fn specialize_pool(
    pool: &PolyPool,
    cover: &AlgPoly,
    field: &mut AlgField,
    m: &mut Meter<'_>,
) -> Result<(Vec<AlgPoly>, Vec<AlgPoly>, Vec<Degeneracy>)> {
    let mut spec_polys = Vec::with_capacity(pool.polys.len());
    let mut sqfree_polys = Vec::with_capacity(pool.polys.len());
    let mut degens = Vec::new();
    for (idx, orig) in pool.polys.iter().enumerate() {
        let sp = specialize_bi(orig, field, m)?;
        if orig.len() > 1 && sp.len() < orig.len() {
            push_degen(&mut degens, Degeneracy::LeadingCoefficientZero);
        }
        let sf = if sp.is_empty() {
            push_degen(&mut degens, Degeneracy::PolynomialVanished);
            if pool.denom_indices.contains(&idx) {
                push_degen(&mut degens, Degeneracy::DenominatorVanished);
            }
            Vec::new()
        } else if sp.len() > 1 {
            let sf = ap_sqfree(&sp, field, m)?;
            if !ap_div_rem(cover, &sf, field, m)?.1.is_empty() {
                return Err(CertError::CompletenessUnproved);
            }
            sf
        } else {
            Vec::new()
        };
        spec_polys.push(sp);
        sqfree_polys.push(sf);
    }
    Ok((spec_polys, sqfree_polys, degens))
}

fn verify_fiber_positions(
    cover: &AlgPoly,
    points: &[FiberPoint],
    field: &AlgField,
    m: &mut Meter<'_>,
) -> Result<Vec<FiberPos>> {
    let cap = points.len().saturating_mul(2).saturating_add(1);
    m.pay(
        points.len().saturating_add(1),
        cap.saturating_mul(size_of::<FiberPos>()),
    )?;
    let mut positions = Vec::with_capacity(cap);
    let mut prev: Option<Q> = None;
    for pt in points {
        let (lo, hi, pos) = match pt {
            FiberPoint::Rational { value } => {
                let q = rational(value, m)?;
                if ap_eval_x_sign(cover, &q, field, m)? != 0 {
                    return Err(CertError::ConclusionMismatch);
                }
                (q.clone(), q.clone(), FiberPos::Rational(q))
            }
            FiberPoint::Isolated { lower, upper } => {
                let (lo, hi) = (rational(lower, m)?, rational(upper, m)?);
                if lo >= hi
                    || ap_eval_x_sign(cover, &lo, field, m)? * ap_eval_x_sign(cover, &hi, field, m)?
                        != -1
                {
                    return Err(CertError::CompletenessUnproved);
                }
                (lo.clone(), hi.clone(), FiberPos::Box(lo, hi))
            }
        };
        if prev.as_ref().is_some_and(|x| *x >= lo) {
            return Err(CertError::NonCanonicalWitness);
        }
        positions.push(FiberPos::Rational(interior_q(prev.as_ref(), Some(&lo), m)?));
        positions.push(pos);
        prev = Some(hi);
    }
    positions.push(FiberPos::Rational(interior_q(prev.as_ref(), None, m)?));
    Ok(positions)
}

fn evaluate_fiber_cells(
    pred: &CompiledPredDag,
    assumptions: &[CompiledPredDag],
    spec_polys: &[AlgPoly],
    sqfree_polys: &[AlgPoly],
    positions: &[FiberPos],
    field: &AlgField,
    m: &mut Meter<'_>,
) -> Result<FiberSummary> {
    let mut summary = FiberSummary {
        admitted_cells: 0,
        true_points: 0,
        true_intervals: 0,
        false_cells: 0,
        undefined_cells: 0,
    };
    let mut signs = vec![0i8; spec_polys.len()];
    for (cell_idx, pos) in positions.iter().enumerate() {
        m.pay(spec_polys.len() + 1, 0)?;
        for (i, sp) in spec_polys.iter().enumerate() {
            signs[i] = eval_poly_at_pos(sp, &sqfree_polys[i], pos, field, m)?;
        }
        let mut admitted = true;
        for a in assumptions {
            if eval_pred_dag_on_signs(a, &signs, m)? != State::True {
                admitted = false;
                break;
            }
        }
        if !admitted {
            continue;
        }
        summary.admitted_cells += 1;
        match eval_pred_dag_on_signs(pred, &signs, m)? {
            State::True => {
                if cell_idx % 2 == 1 {
                    summary.true_points += 1;
                } else {
                    summary.true_intervals += 1;
                }
            }
            State::False => summary.false_cells += 1,
            _ => summary.undefined_cells += 1,
        }
    }
    Ok(summary)
}

fn eval_poly_at_pos(
    sp: &AlgPoly,
    sf: &AlgPoly,
    pos: &FiberPos,
    f: &AlgField,
    m: &mut Meter<'_>,
) -> Result<i8> {
    if sp.is_empty() {
        return Ok(0);
    }
    if sp.len() == 1 {
        return f.sign(&sp[0], m);
    }
    match pos {
        FiberPos::Rational(q) => ap_eval_x_sign(sp, q, f, m),
        FiberPos::Box(lo, hi) => {
            if ap_eval_x_sign(sf, lo, f, m)? != ap_eval_x_sign(sf, hi, f, m)? {
                Ok(0)
            } else {
                ap_eval_x_sign(sp, lo, f, m)
            }
        }
    }
}

fn detect_factor_collisions(
    factors: &[BiP],
    field: &mut AlgField,
    degens: &mut Vec<Degeneracy>,
    m: &mut Meter<'_>,
) -> Result<()> {
    let mut specs = Vec::with_capacity(factors.len());
    for fac in factors {
        let sp = specialize_bi(fac, field, m)?;
        if sp.len() > 1 && ap_sqfree(&sp, field, m)?.len() < sp.len() {
            push_degen(degens, Degeneracy::RootCollision);
        }
        specs.push(sp);
    }
    for i in 0..specs.len() {
        if specs[i].len() <= 1 {
            continue;
        }
        for j in (i + 1)..specs.len() {
            m.pay(1, 0)?;
            if specs[j].len() <= 1 {
                continue;
            }
            if ap_gcd(specs[i].clone(), specs[j].clone(), field, m)?.len() > 1 {
                push_degen(degens, Degeneracy::RootCollision);
                return Ok(());
            }
        }
    }
    Ok(())
}

fn push_degen(out: &mut Vec<Degeneracy>, d: Degeneracy) {
    if !out.contains(&d) {
        out.push(d);
    }
}
