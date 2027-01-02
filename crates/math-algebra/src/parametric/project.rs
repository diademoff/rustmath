//! Collins projection, square-free pairwise-coprime bivariate factor basis,
//! and explicit Bézout cofactor identities in `Q[a][x]`.
#![forbid(unsafe_code)]

use super::BiPoly;
use crate::{Budget, Error, Poly, Q, Result};
use math_kernel::Resource;

/// Exact factorization `P(a, x) = content(a) * prod factors[i]^exp_i` in `Q[a][x]`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PolyDecomposition {
    pub original: BiPoly,
    pub content: Poly,
    pub powers: Vec<(usize, u32)>,
}

/// Explicit Bézout identity `u(a, x) * F(a, x) + v(a, x) * G(a, x) = r(a)`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BezoutIdentity {
    pub u: BiPoly,
    pub v: BiPoly,
    pub r: Poly,
}

/// Pairwise Bézout identity for distinct basis factors `factors[left]` and `factors[right]`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PairBezout {
    pub left: usize,
    pub right: usize,
    pub identity: BezoutIdentity,
}

/// Untrusted projection evidence passed to `math-cert::real::parametric`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProjectionEvidence {
    pub factors: Vec<BiPoly>,
    pub decompositions: Vec<PolyDecomposition>,
    /// One self-Bézout identity `(factor_index, u*Q + v*dQ/dx = r(a))` per factor with `deg_x >= 2`.
    pub self_bezouts: Vec<(usize, BezoutIdentity)>,
    pub pair_bezouts: Vec<PairBezout>,
    pub projection_polys: Vec<Poly>,
}

#[derive(Clone, Debug)]
struct RatFn {
    num: Poly,
    den: Poly,
}

impl RatFn {
    fn zero() -> Self {
        Self {
            num: Poly::zero(),
            den: Poly::one(),
        }
    }

    fn one() -> Self {
        Self {
            num: Poly::one(),
            den: Poly::one(),
        }
    }

    fn from_poly(p: Poly) -> Self {
        Self {
            num: p,
            den: Poly::one(),
        }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn reduced(num: Poly, den: Poly, b: &mut Budget) -> Result<Self> {
        if den.is_zero() {
            return Err(Error::DivisionByZero);
        }
        if num.is_zero() {
            return Ok(Self::zero());
        }
        let g = num.gcd(&den, b)?;
        let n = num.exact_div(&g, b)?;
        let d = den.exact_div(&g, b)?;
        let scale = Q::one().div(d.leading().ok_or(Error::DivisionByZero)?, b)?;
        Ok(Self {
            num: n.scale(&scale, b)?,
            den: d.scale(&scale, b)?,
        })
    }

    fn add(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        if self.is_zero() {
            return Ok(other.clone());
        }
        if other.is_zero() {
            return Ok(self.clone());
        }
        let num = self
            .num
            .mul(&other.den, b)?
            .add(&other.num.mul(&self.den, b)?, b)?;
        let den = self.den.mul(&other.den, b)?;
        Self::reduced(num, den, b)
    }

    fn sub(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        if other.is_zero() {
            return Ok(self.clone());
        }
        let num = self
            .num
            .mul(&other.den, b)?
            .sub(&other.num.mul(&self.den, b)?, b)?;
        let den = self.den.mul(&other.den, b)?;
        Self::reduced(num, den, b)
    }

    fn mul(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        if self.is_zero() || other.is_zero() {
            return Ok(Self::zero());
        }
        Self::reduced(
            self.num.mul(&other.num, b)?,
            self.den.mul(&other.den, b)?,
            b,
        )
    }

    fn div(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        if other.is_zero() {
            return Err(Error::DivisionByZero);
        }
        if self.is_zero() {
            return Ok(Self::zero());
        }
        Self::reduced(
            self.num.mul(&other.den, b)?,
            self.den.mul(&other.num, b)?,
            b,
        )
    }
}

type RatPoly = Vec<RatFn>;

fn trim_rp(p: &mut RatPoly) {
    while p.last().is_some_and(RatFn::is_zero) {
        p.pop();
    }
}

fn bi_to_rp(p: &BiPoly) -> RatPoly {
    p.coeffs().iter().cloned().map(RatFn::from_poly).collect()
}

fn rp_sub_mul(a: &RatPoly, q: &RatPoly, d: &RatPoly, b: &mut Budget) -> Result<RatPoly> {
    let prod = rp_mul(q, d, b)?;
    let n = a.len().max(prod.len());
    b.work(n as u64)?;
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let l = a.get(i).cloned().unwrap_or_else(RatFn::zero);
        let r = prod.get(i).cloned().unwrap_or_else(RatFn::zero);
        out.push(l.sub(&r, b)?);
    }
    trim_rp(&mut out);
    Ok(out)
}

fn rp_mul(a: &RatPoly, c: &RatPoly, b: &mut Budget) -> Result<RatPoly> {
    if a.is_empty() || c.is_empty() {
        return Ok(Vec::new());
    }
    let n = a.len().checked_add(c.len() - 1).ok_or(Resource::Memory)?;
    b.work((a.len().saturating_mul(c.len())) as u64)?;
    let mut out = vec![RatFn::zero(); n];
    for (i, x) in a.iter().enumerate().filter(|(_, v)| !v.is_zero()) {
        for (j, y) in c.iter().enumerate().filter(|(_, v)| !v.is_zero()) {
            let p = x.mul(y, b)?;
            out[i + j] = out[i + j].add(&p, b)?;
        }
    }
    trim_rp(&mut out);
    Ok(out)
}

fn rp_div_rem(a: &RatPoly, d: &RatPoly, b: &mut Budget) -> Result<(RatPoly, RatPoly)> {
    let Some(dlc) = d.last() else {
        return Err(Error::DivisionByZero);
    };
    if a.len() < d.len() {
        return Ok((Vec::new(), a.clone()));
    }
    let mut r = a.clone();
    let q_len = a.len() - d.len() + 1;
    let mut q = vec![RatFn::zero(); q_len];
    while r.len() >= d.len() {
        b.work(d.len() as u64)?;
        let shift = r.len() - d.len();
        let top = r.last().ok_or(Error::Invariant("empty rp"))?.clone();
        let k = top.div(dlc, b)?;
        for (slot, dc) in r[shift..].iter_mut().zip(d) {
            let prod = k.mul(dc, b)?;
            *slot = slot.sub(&prod, b)?;
        }
        q[shift] = k;
        trim_rp(&mut r);
    }
    trim_rp(&mut q);
    Ok((q, r))
}

fn ext_gcd_rp(f: &BiPoly, g: &BiPoly, b: &mut Budget) -> Result<(RatPoly, RatPoly, RatPoly)> {
    let (mut r0, mut r1) = (bi_to_rp(f), bi_to_rp(g));
    let (mut u0, mut u1) = (vec![RatFn::one()], Vec::new());
    let (mut v0, mut v1) = (Vec::new(), vec![RatFn::one()]);
    while !r1.is_empty() {
        b.work(1)?;
        let (q, r2) = rp_div_rem(&r0, &r1, b)?;
        let u2 = rp_sub_mul(&u0, &q, &u1, b)?;
        let v2 = rp_sub_mul(&v0, &q, &v1, b)?;
        r0 = r1;
        r1 = r2;
        u0 = u1;
        u1 = u2;
        v0 = v1;
        v1 = v2;
    }
    Ok((r0, u0, v0))
}

fn lcm_poly(a: &Poly, c: &Poly, b: &mut Budget) -> Result<Poly> {
    let g = a.gcd(c, b)?;
    a.exact_div(&g, b)?.mul(c, b)?.monic(b)
}

fn clear_rp_to_bipoly(rp: &RatPoly, mult: &Poly, b: &mut Budget) -> Result<BiPoly> {
    let mut coeffs = Vec::with_capacity(rp.len());
    for rf in rp {
        if rf.is_zero() {
            coeffs.push(Poly::zero());
        } else {
            let scale = mult.exact_div(&rf.den, b)?;
            coeffs.push(rf.num.mul(&scale, b)?);
        }
    }
    Ok(BiPoly::from_coeffs(coeffs))
}

fn gcd_primitive_x(f: &BiPoly, g: &BiPoly, b: &mut Budget) -> Result<BiPoly> {
    let (r0, _, _) = ext_gcd_rp(f, g, b)?;
    if r0.len() <= 1 {
        return Ok(BiPoly::one());
    }
    let mut lcm = Poly::one();
    for rf in &r0 {
        if !rf.is_zero() {
            lcm = lcm_poly(&lcm, &rf.den, b)?;
        }
    }
    let cleared = clear_rp_to_bipoly(&r0, &lcm, b)?;
    Ok(cleared.primitive_x(b)?.1)
}

fn bezout_coprime(f: &BiPoly, g: &BiPoly, b: &mut Budget) -> Result<BezoutIdentity> {
    let (r0, u0, v0) = ext_gcd_rp(f, g, b)?;
    if r0.len() != 1 {
        return Err(Error::Invariant("expected coprime bivariate factors"));
    }
    let inv = RatFn::one().div(&r0[0], b)?;
    let u_norm = u0
        .iter()
        .map(|c| c.mul(&inv, b))
        .collect::<Result<Vec<_>>>()?;
    let v_norm = v0
        .iter()
        .map(|c| c.mul(&inv, b))
        .collect::<Result<Vec<_>>>()?;
    let mut lcm = Poly::one();
    for rf in u_norm.iter().chain(&v_norm) {
        if !rf.is_zero() {
            lcm = lcm_poly(&lcm, &rf.den, b)?;
        }
    }
    let u = clear_rp_to_bipoly(&u_norm, &lcm, b)?;
    let v = clear_rp_to_bipoly(&v_norm, &lcm, b)?;
    // Strip any shared Q[a] content across (u, v, lcm) to keep R(a) minimal.
    let mut shared = lcm.monic(b)?;
    for c in u.coeffs().iter().chain(v.coeffs()) {
        if !c.is_zero() {
            shared = shared.gcd(c, b)?;
            if shared.is_one() {
                break;
            }
        }
    }
    if shared.is_one() {
        return Ok(BezoutIdentity { u, v, r: lcm });
    }
    let div_all = |p: &BiPoly, b: &mut Budget| -> Result<BiPoly> {
        let cs = p
            .coeffs()
            .iter()
            .map(|c| {
                if c.is_zero() {
                    Ok(Poly::zero())
                } else {
                    c.exact_div(&shared, b)
                }
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(BiPoly::from_coeffs(cs))
    };
    Ok(BezoutIdentity {
        u: div_all(&u, b)?,
        v: div_all(&v, b)?,
        r: lcm.exact_div(&shared, b)?,
    })
}

fn sqfree_parts(mut p: BiPoly, b: &mut Budget) -> Result<Vec<BiPoly>> {
    let mut parts = Vec::new();
    while p.deg_x().unwrap_or(0) >= 1 {
        b.work(1)?;
        let dp = p.deriv_x(b)?;
        let g = gcd_primitive_x(&p, &dp, b)?;
        let sf = p
            .exact_div_x(&g, b)?
            .ok_or(Error::Invariant("sqfree exact division failed"))?
            .primitive_x(b)?
            .1;
        if sf.deg_x().unwrap_or(0) >= 1 {
            parts.push(sf);
        }
        p = g;
    }
    Ok(parts)
}

fn insert_coprime(basis: &mut Vec<BiPoly>, mut cand: BiPoly, b: &mut Budget) -> Result<()> {
    let mut i = 0;
    while i < basis.len() && cand.deg_x().unwrap_or(0) >= 1 {
        b.work(1)?;
        let g = gcd_primitive_x(&basis[i], &cand, b)?;
        if g.deg_x().unwrap_or(0) >= 1 {
            let left_rem = basis[i]
                .exact_div_x(&g, b)?
                .ok_or(Error::Invariant("coprime split left"))?
                .primitive_x(b)?
                .1;
            let right_rem = cand
                .exact_div_x(&g, b)?
                .ok_or(Error::Invariant("coprime split right"))?
                .primitive_x(b)?
                .1;
            if left_rem.deg_x().unwrap_or(0) >= 1 {
                basis[i] = left_rem;
                basis.push(g);
            } else {
                basis[i] = g;
            }
            cand = right_rem;
        }
        i += 1;
    }
    if cand.deg_x().unwrap_or(0) >= 1 {
        basis.push(cand);
    }
    Ok(())
}

/// Constructs a square-free pairwise-coprime bivariate factor basis, decompositions,
/// Bézout cofactor identities, and Collins projection polynomials in `Q[a]`.
pub(super) fn build_projection(
    orig_polys: &[BiPoly],
    b: &mut Budget,
) -> Result<ProjectionEvidence> {
    let mut factors = Vec::new();
    let mut proj_polys = Vec::new();
    for orig in orig_polys.iter().filter(|p| !p.is_zero()) {
        let (content, prim) = orig.primitive_x(b)?;
        push_nonconst(&mut proj_polys, &content);
        if prim.deg_x().unwrap_or(0) >= 1 {
            for sf in sqfree_parts(prim, b)? {
                insert_coprime(&mut factors, sf, b)?;
            }
        }
    }
    let decompositions = build_decompositions(orig_polys, &factors, &mut proj_polys, b)?;
    let (self_bezouts, pair_bezouts) = build_bezouts(&factors, &mut proj_polys, b)?;
    Ok(ProjectionEvidence {
        factors,
        decompositions,
        self_bezouts,
        pair_bezouts,
        projection_polys: proj_polys,
    })
}

fn push_nonconst(out: &mut Vec<Poly>, p: &Poly) {
    if !p.is_constant() {
        out.push(p.clone());
    }
}

fn build_decompositions(
    orig_polys: &[BiPoly],
    factors: &[BiPoly],
    proj_polys: &mut Vec<Poly>,
    b: &mut Budget,
) -> Result<Vec<PolyDecomposition>> {
    let mut decompositions = Vec::with_capacity(orig_polys.len());
    for orig in orig_polys.iter().filter(|p| !p.is_zero()) {
        let (mut content, mut rem) = orig.primitive_x(b)?;
        let mut powers = Vec::new();
        for (idx, fac) in factors.iter().enumerate() {
            let mut exp = 0u32;
            while let Some(q) = rem.exact_div_x(fac, b)? {
                b.work(1)?;
                exp = exp.checked_add(1).ok_or(Resource::Memory)?;
                rem = q;
            }
            if exp > 0 {
                powers.push((idx, exp));
            }
        }
        if rem.deg_x().unwrap_or(0) != 0 {
            return Err(Error::Invariant("residual after basis decomposition"));
        }
        if let Some(scale) = rem.lc_x() {
            content = content.mul(scale, b)?;
        }
        push_nonconst(proj_polys, &content);
        decompositions.push(PolyDecomposition {
            original: orig.clone(),
            content,
            powers,
        });
    }
    Ok(decompositions)
}

type BezoutBundle = (Vec<(usize, BezoutIdentity)>, Vec<PairBezout>);

fn build_bezouts(
    factors: &[BiPoly],
    proj_polys: &mut Vec<Poly>,
    b: &mut Budget,
) -> Result<BezoutBundle> {
    let mut self_bezouts = Vec::new();
    for (idx, fac) in factors.iter().enumerate() {
        if let Some(lc) = fac.lc_x() {
            push_nonconst(proj_polys, lc);
        }
        if fac.deg_x().unwrap_or(0) >= 2 {
            let df = fac.deriv_x(b)?;
            let id = bezout_coprime(fac, &df, b)?;
            push_nonconst(proj_polys, &id.r);
            self_bezouts.push((idx, id));
        }
    }
    let mut pair_bezouts = Vec::new();
    for i in 0..factors.len() {
        for j in (i + 1)..factors.len() {
            let id = bezout_coprime(&factors[i], &factors[j], b)?;
            push_nonconst(proj_polys, &id.r);
            pair_bezouts.push(PairBezout {
                left: i,
                right: j,
                identity: id,
            });
        }
    }
    Ok((self_bezouts, pair_bezouts))
}
