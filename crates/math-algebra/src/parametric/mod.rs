//! One-parameter real algebraic decomposition (untrusted evidence producer).
//!
//! Computes a square-free pairwise-coprime bivariate factor basis in `Q[a][x]`,
//! Collins projection polynomials with explicit Bézout cofactor identities
//! `U(a,x)*F(a,x) + V(a,x)*G(a,x) = R(a)`, parameter root isolation, and
//! per-cell fiber isolation over both rational and irrational algebraic
//! critical parameter values. Independent certification happens solely in
//! `math-cert::real::parametric`.
#![forbid(unsafe_code)]

mod alg_field;
mod extract;
mod fiber;
mod project;

use crate::{Boundary, Budget, Error, Partition, Poly, Q, Result};
use math_kernel::{Expr, Resource};

pub use extract::collect_bivariate_polys;
pub use fiber::{AlgebraicFiberPlan, FiberBoundary};
pub use project::{BezoutIdentity, PairBezout, PolyDecomposition, ProjectionEvidence};

/// Dense bivariate polynomial in `Q[a][x]`, stored in ascending powers of `x`
/// with no trailing zero `Poly` coefficients.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct BiPoly(Vec<Poly>);

impl BiPoly {
    pub fn zero() -> Self {
        Self(Vec::new())
    }

    pub fn one() -> Self {
        Self(vec![Poly::one()])
    }

    pub fn constant_a(p: Poly) -> Self {
        if p.is_zero() {
            Self::zero()
        } else {
            Self(vec![p])
        }
    }

    pub fn from_coeffs(mut ascending_x: Vec<Poly>) -> Self {
        while ascending_x.last().is_some_and(Poly::is_zero) {
            ascending_x.pop();
        }
        Self(ascending_x)
    }

    pub fn coeffs(&self) -> &[Poly] {
        &self.0
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    pub fn deg_x(&self) -> Option<usize> {
        self.0.len().checked_sub(1)
    }

    pub fn coeff_x(&self, k: usize) -> Poly {
        self.0.get(k).cloned().unwrap_or_else(Poly::zero)
    }

    pub fn lc_x(&self) -> Option<&Poly> {
        self.0.last()
    }

    pub fn add(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        self.combine(other, false, b)
    }

    pub fn sub(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        self.combine(other, true, b)
    }

    pub fn neg(&self, b: &mut Budget) -> Result<Self> {
        b.work(self.0.len() as u64)?;
        let out = self
            .0
            .iter()
            .map(|c| c.neg(b))
            .collect::<Result<Vec<_>>>()?;
        Ok(Self::from_coeffs(out))
    }

    fn combine(&self, other: &Self, sub: bool, b: &mut Budget) -> Result<Self> {
        let n = self.0.len().max(other.0.len());
        b.work(n as u64)?;
        b.reserve(n.saturating_mul(size_of::<Poly>()))?;
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let l = self.coeff_x(i);
            let r = other.coeff_x(i);
            out.push(if sub { l.sub(&r, b)? } else { l.add(&r, b)? });
        }
        Ok(Self::from_coeffs(out))
    }

    pub fn scale_a(&self, factor: &Poly, b: &mut Budget) -> Result<Self> {
        if factor.is_zero() || self.is_zero() {
            return Ok(Self::zero());
        }
        if factor.is_one() {
            return Ok(self.clone());
        }
        b.work(self.0.len() as u64)?;
        let out = self
            .0
            .iter()
            .map(|c| c.mul(factor, b))
            .collect::<Result<Vec<_>>>()?;
        Ok(Self::from_coeffs(out))
    }

    pub fn mul(&self, rhs: &Self, b: &mut Budget) -> Result<Self> {
        if self.is_zero() || rhs.is_zero() {
            return Ok(Self::zero());
        }
        if self.0.len() == 1 {
            return rhs.scale_a(&self.0[0], b);
        }
        if rhs.0.len() == 1 {
            return self.scale_a(&rhs.0[0], b);
        }
        let n = self
            .0
            .len()
            .checked_add(rhs.0.len() - 1)
            .ok_or(Resource::Memory)?;
        b.work((self.0.len().saturating_mul(rhs.0.len())) as u64)?;
        b.reserve(n.saturating_mul(size_of::<Poly>()))?;
        let mut out = vec![Poly::zero(); n];
        for (i, ca) in self.0.iter().enumerate().filter(|(_, p)| !p.is_zero()) {
            for (j, cb) in rhs.0.iter().enumerate().filter(|(_, p)| !p.is_zero()) {
                let prod = ca.mul(cb, b)?;
                out[i + j] = out[i + j].add(&prod, b)?;
            }
        }
        Ok(Self::from_coeffs(out))
    }

    pub fn pow(&self, mut n: u64, b: &mut Budget) -> Result<Self> {
        let mut acc = Self::one();
        let mut base = self.clone();
        while n > 0 {
            b.work(1)?;
            if n & 1 != 0 {
                acc = acc.mul(&base, b)?;
            }
            n >>= 1;
            if n > 0 {
                base = base.mul(&base, b)?;
            }
        }
        Ok(acc)
    }

    pub fn deriv_x(&self, b: &mut Budget) -> Result<Self> {
        if self.0.len() <= 1 {
            return Ok(Self::zero());
        }
        b.work(self.0.len() as u64)?;
        let mut out = Vec::with_capacity(self.0.len() - 1);
        for (k, c) in self.0.iter().enumerate().skip(1) {
            let factor = Q::from(i64::try_from(k).map_err(|_| Resource::Memory)?);
            out.push(c.scale(&factor, b)?);
        }
        Ok(Self::from_coeffs(out))
    }

    pub fn eval_a(&self, a_val: &Q, b: &mut Budget) -> Result<Poly> {
        b.work(self.0.len() as u64)?;
        let coeffs = self
            .0
            .iter()
            .map(|p| p.eval(a_val, b))
            .collect::<Result<Vec<_>>>()?;
        Ok(Poly::from_coefficients(coeffs))
    }

    pub fn eval_x(&self, x_val: &Q, b: &mut Budget) -> Result<Poly> {
        b.work(self.0.len() as u64)?;
        let mut acc = Poly::zero();
        for c in self.0.iter().rev() {
            acc = acc.scale(x_val, b)?.add(c, b)?;
        }
        Ok(acc)
    }

    /// Content in `Q[a]` (canonical sign matching the leading scalar of `lc_x`),
    /// together with the primitive part in `Q[a][x]`.
    pub fn primitive_x(&self, b: &mut Budget) -> Result<(Poly, Self)> {
        let Some(lc) = self.lc_x() else {
            return Ok((Poly::zero(), Self::zero()));
        };
        let mut g = Poly::zero();
        for c in &self.0 {
            if !c.is_zero() {
                g = if g.is_zero() {
                    c.monic(b)?
                } else {
                    g.gcd(c, b)?
                };
            }
        }
        let lc_lead = lc.leading().ok_or(Error::Invariant("zero lc"))?.clone();
        let content = g.scale(&lc_lead, b)?;
        let prim = self
            .0
            .iter()
            .map(|c| {
                if c.is_zero() {
                    Ok(Poly::zero())
                } else {
                    c.exact_div(&content, b)
                }
            })
            .collect::<Result<Vec<_>>>()?;
        Ok((content, Self::from_coeffs(prim)))
    }

    /// Exact division `self / divisor` in `Q[a][x]`, returning `None` if not divisible.
    pub fn exact_div_x(&self, divisor: &Self, b: &mut Budget) -> Result<Option<Self>> {
        let Some(d_lc) = divisor.lc_x() else {
            return Err(Error::DivisionByZero);
        };
        if self.is_zero() {
            return Ok(Some(Self::zero()));
        }
        let d_len = divisor.0.len();
        if self.0.len() < d_len {
            return Ok(None);
        }
        let q_len = self.0.len() - d_len + 1;
        b.reserve(q_len.saturating_mul(size_of::<Poly>()))?;
        let mut rem = self.0.clone();
        let mut q = vec![Poly::zero(); q_len];
        while rem.len() >= d_len {
            b.work(d_len as u64)?;
            let shift = rem.len() - d_len;
            let top = rem.last().ok_or(Error::Invariant("empty rem"))?;
            let (qc, r_top) = top.div_rem(d_lc, b)?;
            if !r_top.is_zero() {
                return Ok(None);
            }
            for (slot, dc) in rem[shift..].iter_mut().zip(&divisor.0) {
                let prod = qc.mul(dc, b)?;
                *slot = slot.sub(&prod, b)?;
            }
            q[shift] = qc;
            while rem.last().is_some_and(Poly::is_zero) {
                rem.pop();
            }
        }
        if rem.is_empty() {
            Ok(Some(Self::from_coeffs(q)))
        } else {
            Ok(None)
        }
    }
}

/// Fiber isolation plan for one cell of the parameter partition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FiberPlan {
    Rational(Partition),
    Algebraic(AlgebraicFiberPlan),
}

/// Complete untrusted CAD plan over parameter `a` and variable `x`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParametricPlan {
    pub parameter_line: Partition,
    pub projection: ProjectionEvidence,
    pub fibers: Vec<FiberPlan>,
}

/// Build an untrusted 1-parameter CAD plan for `exprs` over `(parameter, variable)`.
pub fn plan_parametric(
    exprs: &[&Expr],
    parameter: &str,
    variable: &str,
    b: &mut Budget,
) -> Result<ParametricPlan> {
    if parameter == variable || parameter.is_empty() || variable.is_empty() {
        return Err(Error::Unsupported(
            "parameter and variable must be distinct",
        ));
    }
    let mut orig_polys = Vec::new();
    for expr in exprs {
        collect_bivariate_polys(expr, parameter, variable, &mut orig_polys, b)?;
    }
    let projection = project::build_projection(&orig_polys, b)?;
    let parameter_line = Partition::isolate(projection.projection_polys.iter(), b)?;
    let samples = parameter_samples(&parameter_line, b)?;
    let mut fibers = Vec::with_capacity(samples.len());
    for sample in samples {
        match sample {
            ParamSample::Rational(q) => {
                let mut univ = Vec::with_capacity(orig_polys.len());
                for p in &orig_polys {
                    let sp = p.eval_a(&q, b)?;
                    if !sp.is_constant() {
                        univ.push(sp);
                    }
                }
                let part = Partition::isolate(univ.iter(), b)?;
                fibers.push(FiberPlan::Rational(part));
            }
            ParamSample::Algebraic {
                lower,
                upper,
                polynomial,
            } => {
                let alg =
                    fiber::isolate_algebraic_fiber(&orig_polys, &lower, &upper, &polynomial, b)?;
                fibers.push(FiberPlan::Algebraic(alg));
            }
        }
    }
    Ok(ParametricPlan {
        parameter_line,
        projection,
        fibers,
    })
}

enum ParamSample {
    Rational(Q),
    Algebraic {
        lower: Q,
        upper: Q,
        polynomial: Poly,
    },
}

fn parameter_samples(line: &Partition, b: &mut Budget) -> Result<Vec<ParamSample>> {
    let n = line.roots.len();
    let mut out = Vec::with_capacity(2 * n + 1);
    let mut prev: Option<Q> = None;
    for root in &line.roots {
        let (lo, hi, cell) = match root {
            Boundary::Exact(q) => (q.clone(), q.clone(), ParamSample::Rational(q.clone())),
            Boundary::Isolated {
                lower,
                upper,
                polynomial,
            } => (
                lower.clone(),
                upper.clone(),
                ParamSample::Algebraic {
                    lower: lower.clone(),
                    upper: upper.clone(),
                    polynomial: polynomial.clone(),
                },
            ),
        };
        out.push(ParamSample::Rational(interior_sample(
            prev.as_ref(),
            Some(&lo),
            b,
        )?));
        out.push(cell);
        prev = Some(hi);
    }
    out.push(ParamSample::Rational(interior_sample(
        prev.as_ref(),
        None,
        b,
    )?));
    Ok(out)
}

fn interior_sample(a: Option<&Q>, b_hi: Option<&Q>, budget: &mut Budget) -> Result<Q> {
    if a.is_none_or(|x| *x < Q::zero()) && b_hi.is_none_or(|x| *x > Q::zero()) {
        return Ok(Q::zero());
    }
    match (a, b_hi) {
        (Some(lo), Some(hi)) => lo.add(hi, budget)?.div(&Q::from(2), budget),
        (Some(lo), None) => lo.add(&Q::one(), budget),
        (None, Some(hi)) => hi.sub(&Q::one(), budget),
        (None, None) => Ok(Q::zero()),
    }
}
