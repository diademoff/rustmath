//! Exact real root isolation over a simple algebraic extension `Q(alpha)`
//! defined by a square-free polynomial `M(a)` with unique root `alpha in (lo, hi)`.
//!
//! Uses dynamic evaluation (splitting `M(a)` whenever a nonzero element shares a
//! nontrivial factor with `M`) and exact Sylvester-Tarski sign queries.
#![forbid(unsafe_code)]

use super::BiPoly;
use super::alg_field::AlgField;
use crate::{Budget, Error, Poly, Q, Result};
use math_kernel::Resource;

/// One root boundary of the specialized fiber polynomial `C(alpha, x)`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FiberBoundary {
    Exact(Q),
    Isolated { lower: Q, upper: Q },
}

/// Untrusted fiber isolation plan at an irrational algebraic parameter `alpha`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AlgebraicFiberPlan {
    /// Square-free monic fiber cover `C(a, x)` over `Q(alpha)[x]`.
    pub cover: BiPoly,
    pub roots: Vec<FiberBoundary>,
}

type AlgPoly = Vec<Poly>;

fn trim_ap(p: &mut AlgPoly, f: &AlgField, b: &mut Budget) -> Result<()> {
    while let Some(top) = p.last() {
        if f.sign(top, b)? == 0 {
            p.pop();
        } else {
            break;
        }
    }
    Ok(())
}

fn ap_monic(mut p: AlgPoly, f: &mut AlgField, b: &mut Budget) -> Result<AlgPoly> {
    trim_ap(&mut p, f, b)?;
    let Some(lc) = p.last().cloned() else {
        return Ok(Vec::new());
    };
    let inv = f.inv(&lc, b)?;
    for c in &mut p {
        *c = f.mul(c, &inv, b)?;
    }
    Ok(p)
}

fn ap_deriv(p: &AlgPoly, f: &AlgField, b: &mut Budget) -> Result<AlgPoly> {
    if p.len() <= 1 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(p.len() - 1);
    for (k, c) in p.iter().enumerate().skip(1) {
        let factor = Q::from(i64::try_from(k).map_err(|_| Resource::Memory)?);
        out.push(f.reduce(&c.scale(&factor, b)?, b)?);
    }
    trim_ap(&mut out, f, b)?;
    Ok(out)
}

fn ap_mul(a: &AlgPoly, c: &AlgPoly, f: &AlgField, b: &mut Budget) -> Result<AlgPoly> {
    if a.is_empty() || c.is_empty() {
        return Ok(Vec::new());
    }
    let n = a.len().checked_add(c.len() - 1).ok_or(Resource::Memory)?;
    b.work((a.len().saturating_mul(c.len())) as u64)?;
    let mut out = vec![Poly::zero(); n];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_zero() {
            continue;
        }
        for (j, cb) in c.iter().enumerate() {
            if cb.is_zero() {
                continue;
            }
            let prod = f.mul(ca, cb, b)?;
            out[i + j] = out[i + j].add(&prod, b)?;
        }
    }
    trim_ap(&mut out, f, b)?;
    Ok(out)
}

fn ap_div_rem(
    a: &AlgPoly,
    d: &AlgPoly,
    f: &mut AlgField,
    b: &mut Budget,
) -> Result<(AlgPoly, AlgPoly)> {
    let Some(dlc) = d.last().cloned() else {
        return Err(Error::DivisionByZero);
    };
    let mut r = a.clone();
    trim_ap(&mut r, f, b)?;
    if r.len() < d.len() {
        return Ok((Vec::new(), r));
    }
    let inv_lc = f.inv(&dlc, b)?;
    let q_len = r.len() - d.len() + 1;
    let mut q = vec![Poly::zero(); q_len];
    while r.len() >= d.len() {
        b.work(d.len() as u64)?;
        let shift = r.len() - d.len();
        let top = r.last().ok_or(Error::Invariant("empty alg rem"))?.clone();
        let k = f.mul(&top, &inv_lc, b)?;
        for (slot, dc) in r[shift..].iter_mut().zip(d) {
            let prod = f.mul(&k, dc, b)?;
            *slot = f.reduce(&slot.sub(&prod, b)?, b)?;
        }
        q[shift] = k;
        trim_ap(&mut r, f, b)?;
    }
    trim_ap(&mut q, f, b)?;
    Ok((q, r))
}

fn ap_gcd(mut a: AlgPoly, mut d: AlgPoly, f: &mut AlgField, b: &mut Budget) -> Result<AlgPoly> {
    trim_ap(&mut a, f, b)?;
    trim_ap(&mut d, f, b)?;
    while !d.is_empty() {
        b.work(1)?;
        let r = ap_div_rem(&a, &d, f, b)?.1;
        a = d;
        d = r;
    }
    ap_monic(a, f, b)
}

fn ap_sqfree(p: &AlgPoly, f: &mut AlgField, b: &mut Budget) -> Result<AlgPoly> {
    if p.len() <= 1 {
        return Ok(Vec::new());
    }
    let dp = ap_deriv(p, f, b)?;
    let g = ap_gcd(p.clone(), dp, f, b)?;
    let q = ap_div_rem(p, &g, f, b)?.0;
    ap_monic(q, f, b)
}

fn ap_eval_x_sign(p: &AlgPoly, x: &Q, f: &AlgField, b: &mut Budget) -> Result<i8> {
    let mut acc = Poly::zero();
    for c in p.iter().rev() {
        acc = acc.scale(x, b)?.add(c, b)?;
    }
    f.sign(&acc, b)
}

fn sturm_chain(p: &AlgPoly, f: &mut AlgField, b: &mut Budget) -> Result<Vec<AlgPoly>> {
    let mut chain = Vec::new();
    let mut a = p.clone();
    let mut d = ap_deriv(p, f, b)?;
    loop {
        chain.push(a.clone());
        if d.is_empty() {
            break;
        }
        b.work(1)?;
        let rem = ap_div_rem(&a, &d, f, b)?.1;
        let neg_rem = rem
            .into_iter()
            .map(|c| c.neg(b))
            .collect::<Result<Vec<_>>>()?;
        a = d;
        d = neg_rem;
    }
    Ok(chain)
}

fn variations(signs: impl IntoIterator<Item = i8>) -> usize {
    let mut prev = 0i8;
    let mut count = 0usize;
    for s in signs {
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

fn sturm_vars_at(chain: &[AlgPoly], x: &Q, f: &AlgField, b: &mut Budget) -> Result<usize> {
    let mut signs = Vec::with_capacity(chain.len());
    for p in chain {
        signs.push(ap_eval_x_sign(p, x, f, b)?);
    }
    Ok(variations(signs))
}

fn sturm_total_roots(chain: &[AlgPoly], f: &AlgField, b: &mut Budget) -> Result<usize> {
    let (mut neg_inf, mut pos_inf) = (
        Vec::with_capacity(chain.len()),
        Vec::with_capacity(chain.len()),
    );
    for p in chain {
        let Some(lc) = p.last() else { continue };
        let hi = f.sign(lc, b)?;
        let lo = if p.len().is_multiple_of(2) { -hi } else { hi };
        neg_inf.push(lo);
        pos_inf.push(hi);
    }
    Ok(variations(neg_inf).saturating_sub(variations(pos_inf)))
}

/// Isolate all real roots of the combined square-free fiber cover at `a = alpha`.
pub(super) fn isolate_algebraic_fiber(
    orig_polys: &[BiPoly],
    lo: &Q,
    hi: &Q,
    min_poly: &Poly,
    b: &mut Budget,
) -> Result<AlgebraicFiberPlan> {
    let mut field = AlgField::new(min_poly.monic(b)?, lo.clone(), hi.clone());
    let mut cover: AlgPoly = vec![Poly::one()];
    for orig in orig_polys {
        let mut ap: AlgPoly = orig
            .coeffs()
            .iter()
            .map(|c| field.reduce(c, b))
            .collect::<Result<Vec<_>>>()?;
        trim_ap(&mut ap, &field, b)?;
        if ap.len() <= 1 {
            continue;
        }
        let sf = ap_sqfree(&ap, &mut field, b)?;
        if sf.len() <= 1 {
            continue;
        }
        let g = ap_gcd(cover.clone(), sf.clone(), &mut field, b)?;
        let fresh = ap_div_rem(&sf, &g, &mut field, b)?.0;
        if fresh.len() > 1 {
            cover = ap_monic(ap_mul(&cover, &fresh, &field, b)?, &mut field, b)?;
        }
    }
    if cover.len() <= 1 {
        return Ok(AlgebraicFiberPlan {
            cover: BiPoly::one(),
            roots: Vec::new(),
        });
    }
    let chain = sturm_chain(&cover, &mut field, b)?;
    let total = sturm_total_roots(&chain, &field, b)?;
    let mut roots = Vec::with_capacity(total);
    if total > 0 {
        let bound = find_root_bound(&cover, &chain, total, &field, b)?;
        let neg_b = bound.neg();
        let v_lo = sturm_vars_at(&chain, &neg_b, &field, b)?;
        let v_hi = sturm_vars_at(&chain, &bound, &field, b)?;
        bisect_roots(
            &cover, &chain, &neg_b, v_lo, &bound, v_hi, &field, &mut roots, b,
        )?;
    }
    Ok(AlgebraicFiberPlan {
        cover: BiPoly::from_coeffs(cover),
        roots,
    })
}

fn find_root_bound(
    cover: &AlgPoly,
    chain: &[AlgPoly],
    total: usize,
    f: &AlgField,
    b: &mut Budget,
) -> Result<Q> {
    let mut r = Q::one();
    for _ in 0..128 {
        b.work(1)?;
        let neg_r = r.neg();
        if ap_eval_x_sign(cover, &neg_r, f, b)? != 0 && ap_eval_x_sign(cover, &r, f, b)? != 0 {
            let count =
                sturm_vars_at(chain, &neg_r, f, b)?.saturating_sub(sturm_vars_at(chain, &r, f, b)?);
            if count == total {
                return Ok(r);
            }
        }
        r = r.mul(&Q::from(2), b)?;
    }
    Err(Error::Resource(Resource::Operations))
}

enum BisectTask {
    Interval(Q, usize, Q, usize),
    Exact(Q),
}

#[allow(clippy::too_many_arguments)]
fn bisect_roots(
    cover: &AlgPoly,
    chain: &[AlgPoly],
    lo: &Q,
    v_lo: usize,
    hi: &Q,
    v_hi: usize,
    f: &AlgField,
    out: &mut Vec<FiberBoundary>,
    b: &mut Budget,
) -> Result<()> {
    let mut stack = vec![BisectTask::Interval(lo.clone(), v_lo, hi.clone(), v_hi)];
    while let Some(task) = stack.pop() {
        match task {
            BisectTask::Exact(q) => out.push(FiberBoundary::Exact(q)),
            BisectTask::Interval(lo, v_lo, hi, v_hi) => {
                let count = v_lo.saturating_sub(v_hi);
                if count == 0 {
                    continue;
                }
                if count == 1
                    && ap_eval_x_sign(cover, &lo, f, b)? * ap_eval_x_sign(cover, &hi, f, b)? == -1
                {
                    out.push(shrink_single(cover, lo, hi, f, b)?);
                    continue;
                }
                b.work(1)?;
                let mid = lo.add(&hi, b)?.div(&Q::from(2), b)?;
                if ap_eval_x_sign(cover, &mid, f, b)? == 0 {
                    let (left_hi, right_lo) =
                        shrink_around_root(cover, chain, &lo, &mid, &hi, f, b)?;
                    let v_l = sturm_vars_at(chain, &left_hi, f, b)?;
                    let v_r = sturm_vars_at(chain, &right_lo, f, b)?;
                    stack.push(BisectTask::Interval(right_lo, v_r, hi, v_hi));
                    stack.push(BisectTask::Exact(mid));
                    stack.push(BisectTask::Interval(lo, v_lo, left_hi, v_l));
                } else {
                    let v_mid = sturm_vars_at(chain, &mid, f, b)?;
                    stack.push(BisectTask::Interval(mid.clone(), v_mid, hi, v_hi));
                    stack.push(BisectTask::Interval(lo, v_lo, mid, v_mid));
                }
            }
        }
    }
    Ok(())
}

/// Strictly shrink a verified single-root bracket inwards on both sides so
/// adjacent isolated roots never share an endpoint.
fn shrink_single(
    cover: &AlgPoly,
    mut lo: Q,
    mut hi: Q,
    f: &AlgField,
    b: &mut Budget,
) -> Result<FiberBoundary> {
    let mut s_lo = ap_eval_x_sign(cover, &lo, f, b)?;
    let (mut moved_l, mut moved_r) = (false, false);
    while !(moved_l && moved_r) {
        b.work(1)?;
        let mid = lo.add(&hi, b)?.div(&Q::from(2), b)?;
        let s_mid = ap_eval_x_sign(cover, &mid, f, b)?;
        if s_mid == 0 {
            return Ok(FiberBoundary::Exact(mid));
        }
        if s_lo * s_mid == -1 {
            hi = mid;
            moved_r = true;
        } else {
            lo = mid;
            s_lo = s_mid;
            moved_l = true;
        }
    }
    Ok(FiberBoundary::Isolated {
        lower: lo,
        upper: hi,
    })
}

fn shrink_around_root(
    cover: &AlgPoly,
    chain: &[AlgPoly],
    lo: &Q,
    mid: &Q,
    hi: &Q,
    f: &AlgField,
    b: &mut Budget,
) -> Result<(Q, Q)> {
    // Halve until (l, r) isolates strictly the single root `mid` via Sturm count == 1.
    let mut eps = hi.sub(lo, b)?.div(&Q::from(4), b)?;
    for _ in 0..128 {
        b.work(1)?;
        let l = mid.sub(&eps, b)?;
        let r = mid.add(&eps, b)?;
        if l > *lo && r < *hi {
            let sl = ap_eval_x_sign(cover, &l, f, b)?;
            let sr = ap_eval_x_sign(cover, &r, f, b)?;
            if sl * sr == -1
                && sturm_vars_at(chain, &l, f, b)?.saturating_sub(sturm_vars_at(chain, &r, f, b)?)
                    == 1
            {
                return Ok((l, r));
            }
        }
        eps = eps.div(&Q::from(2), b)?;
    }
    Err(Error::Resource(Resource::Operations))
}
