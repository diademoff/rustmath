//! Exact symbolic-exponent Laurent polynomials over `Q` with `MultiPoly` exponents.
//!
//! Represents finite sums `sum_k c_k * prod_i b_i^{e_{k,i}}` where each base `b_i`
//! is a symbol or real mathematical constant (`e`, `pi`) and each exponent `e_{k,i}`
//! is an exact rational `MultiPoly`.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use super::multivar::MultiPoly;
use crate::ast::{Expr, MathConst, SymbolId, Unsupported};
use crate::canon::eval::{exact_nth_root_rat, rat_to_expr, to_unsupported};
use crate::num::Rat;

pub(super) const MAX_TERMS: usize = 256;
pub(super) const MAX_SMALL_POW: u32 = 12;
const MAX_DIV_STEPS: usize = 64;

/// A base atom raised to a `MultiPoly` exponent.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BaseAtom {
    Symbol(SymbolId),
    Const(MathConst),
}

impl BaseAtom {
    /// Converts this atom back to an [`Expr`].
    #[must_use]
    pub fn to_expr(&self) -> Expr {
        match self {
            Self::Symbol(s) => Expr::Symbol(s.clone()),
            Self::Const(c) => Expr::Const(*c),
        }
    }
}

/// Canonical monomial key mapping each base atom to a nonzero `MultiPoly` exponent.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SymMonomial(pub BTreeMap<BaseAtom, MultiPoly>);

impl Ord for SymMonomial {
    fn cmp(&self, other: &Self) -> Ordering {
        // Translation-invariant lexicographic order over the union of all bases,
        // treating absent bases as exponent 0 (`M1 > M2 <=> M1*T > M2*T`).
        let zero = MultiPoly::zero();
        let keys: BTreeSet<&BaseAtom> = self.0.keys().chain(other.0.keys()).collect();
        for key in keys {
            let ea = self.0.get(key).unwrap_or(&zero);
            let eb = other.0.get(key).unwrap_or(&zero);
            let ord = cmp_multipoly(ea, eb);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for SymMonomial {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn cmp_multipoly(a: &MultiPoly, b: &MultiPoly) -> Ordering {
    let Ok(diff) = a.checked_sub(b) else {
        return Ordering::Equal;
    };
    match diff.graded_leading_term() {
        None => Ordering::Equal,
        Some((_, coeff)) => coeff.cmp(&Rat::zero()),
    }
}

/// Sparse sum of symbolic-exponent monomials over `Rat`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SymExpPoly {
    pub(super) terms: BTreeMap<SymMonomial, Rat>,
}

impl SymExpPoly {
    #[must_use]
    pub fn zero() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn one() -> Self {
        Self::constant(Rat::one())
    }

    #[must_use]
    pub fn constant(r: Rat) -> Self {
        let mut terms = BTreeMap::new();
        if !r.is_zero() {
            terms.insert(SymMonomial::default(), r);
        }
        Self { terms }
    }

    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    #[must_use]
    pub fn terms(&self) -> &BTreeMap<SymMonomial, Rat> {
        &self.terms
    }

    /// Returns `(monomial, coeff)` if this polynomial has exactly one term.
    #[must_use]
    pub fn as_monomial(&self) -> Option<(&SymMonomial, &Rat)> {
        if self.terms.len() == 1 {
            self.terms.iter().next()
        } else {
            None
        }
    }

    pub(super) fn atom(atom: BaseAtom) -> Self {
        let mut map = BTreeMap::new();
        map.insert(atom, MultiPoly::one());
        let mut terms = BTreeMap::new();
        terms.insert(SymMonomial(map), Rat::one());
        Self { terms }
    }

    pub fn checked_add(&self, other: &Self) -> Result<Self, Unsupported> {
        let mut terms = self.terms.clone();
        for (m, c) in &other.terms {
            let next = match terms.get(m) {
                Some(prev) => prev.checked_add(c).map_err(to_unsupported)?,
                None => c.clone(),
            };
            if next.is_zero() {
                terms.remove(m);
            } else {
                terms.insert(m.clone(), next);
            }
            if terms.len() > MAX_TERMS {
                return Err(Unsupported::OutOfScope("sym_exp_term_budget"));
            }
        }
        Ok(Self { terms })
    }

    pub fn checked_sub(&self, other: &Self) -> Result<Self, Unsupported> {
        self.checked_add(&other.checked_neg())
    }

    #[must_use]
    pub fn checked_neg(&self) -> Self {
        Self {
            terms: self
                .terms
                .iter()
                .map(|(m, c)| (m.clone(), c.neg_val()))
                .collect(),
        }
    }

    pub fn checked_mul(&self, other: &Self) -> Result<Self, Unsupported> {
        let mut terms: BTreeMap<SymMonomial, Rat> = BTreeMap::new();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &other.terms {
                let m = mul_monomials(m1, m2)?;
                let prod = c1.checked_mul(c2).map_err(to_unsupported)?;
                let next = match terms.get(&m) {
                    Some(prev) => prev.checked_add(&prod).map_err(to_unsupported)?,
                    None => prod,
                };
                if next.is_zero() {
                    terms.remove(&m);
                } else {
                    terms.insert(m, next);
                }
                if terms.len() > MAX_TERMS {
                    return Err(Unsupported::OutOfScope("sym_exp_term_budget"));
                }
            }
        }
        Ok(Self { terms })
    }

    pub fn checked_pow_u32(&self, exp: u32) -> Result<Self, Unsupported> {
        if exp > MAX_SMALL_POW {
            return Err(Unsupported::OutOfScope("sym_exp_pow_budget"));
        }
        let mut acc = Self::one();
        let mut base = self.clone();
        let mut p = exp;
        while p > 0 {
            if p & 1 == 1 {
                acc = acc.checked_mul(&base)?;
            }
            p >>= 1;
            if p > 0 {
                base = base.checked_mul(&base)?;
            }
        }
        Ok(acc)
    }

    /// Exact division `self / divisor` via leading-term elimination.
    pub fn exact_div(&self, divisor: &Self) -> Result<Option<Self>, Unsupported> {
        if divisor.is_zero() {
            return Err(Unsupported::OutOfScope("division_by_zero"));
        }
        if self.is_zero() {
            return Ok(Some(Self::zero()));
        }
        if let Some((dm, dc)) = divisor.as_monomial() {
            let inv_c = Rat::one().checked_div(dc).map_err(to_unsupported)?;
            let mut terms = BTreeMap::new();
            for (m, c) in &self.terms {
                let m_div = sub_monomials(m, dm)?;
                let c_div = c.checked_mul(&inv_c).map_err(to_unsupported)?;
                terms.insert(m_div, c_div);
            }
            return Ok(Some(Self { terms }));
        }
        for descending in [true, false] {
            if let Some(q) = exact_div_ordered(self, divisor, descending)? {
                return Ok(Some(q));
            }
        }
        Ok(None)
    }

    /// Factors difference of squares `A^2 - B^2` with symbolic exponents.
    pub fn factor_diff_squares(&self) -> Result<Option<(Self, Self)>, Unsupported> {
        if self.terms.len() != 2 {
            return Ok(None);
        }
        let mut it = self.terms.iter();
        let (Some((m1, c1)), Some((m2, c2))) = (it.next(), it.next()) else {
            return Ok(None);
        };
        let ((pos_m, pos_c), (neg_m, neg_c)) = match (c1.is_negative(), c2.is_negative()) {
            (false, true) => ((m1, c1), (m2, c2)),
            (true, false) => ((m2, c2), (m1, c1)),
            _ => return Ok(None),
        };
        let (Some(a), Some(b)) = (
            monomial_sqrt(pos_m, pos_c)?,
            monomial_sqrt(neg_m, &neg_c.abs())?,
        ) else {
            return Ok(None);
        };
        let f1 = a.checked_sub(&b)?;
        let f2 = a.checked_add(&b)?;
        if f1.checked_mul(&f2)? == *self {
            Ok(Some((f1, f2)))
        } else {
            Ok(None)
        }
    }

    /// Converts this `SymExpPoly` to a clean textbook [`Expr`].
    #[must_use]
    pub fn to_expr(&self) -> Expr {
        if self.terms.is_empty() {
            return Expr::int(0);
        }
        let mut out = Vec::with_capacity(self.terms.len());
        for (mono, coeff) in self.terms.iter().rev() {
            out.push(term_to_expr(mono, coeff));
        }
        if out.len() == 1 {
            out.remove(0)
        } else {
            Expr::add(out)
        }
    }

    /// Collects all base symbols appearing with symbolic exponents.
    #[must_use]
    pub fn symbolic_exp_bases(&self) -> BTreeSet<BaseAtom> {
        let mut out = BTreeSet::new();
        for mono in self.terms.keys() {
            for (atom, exp) in &mono.0 {
                if exp.as_constant().is_none() {
                    out.insert(atom.clone());
                }
            }
        }
        out
    }
}

fn lead_term(p: &SymExpPoly, descending: bool) -> Option<(&SymMonomial, &Rat)> {
    if descending {
        p.terms.iter().next_back()
    } else {
        p.terms.iter().next()
    }
}

fn exact_div_ordered(
    num: &SymExpPoly,
    den: &SymExpPoly,
    descending: bool,
) -> Result<Option<SymExpPoly>, Unsupported> {
    let Some((dm, dc)) = lead_term(den, descending) else {
        return Ok(None);
    };
    let mut rem = num.clone();
    let mut quot = SymExpPoly::zero();
    for _ in 0..MAX_DIV_STEPS {
        if rem.is_zero() {
            return if quot.checked_mul(den)? == *num {
                Ok(Some(quot))
            } else {
                Ok(None)
            };
        }
        let Some((rm, rc)) = lead_term(&rem, descending) else {
            break;
        };
        let qm = sub_monomials(rm, dm)?;
        let qc = rc.checked_div(dc).map_err(to_unsupported)?;
        let q_step = SymExpPoly {
            terms: BTreeMap::from([(qm, qc)]),
        };
        quot = quot.checked_add(&q_step)?;
        rem = rem.checked_sub(&q_step.checked_mul(den)?)?;
    }
    Ok(None)
}

fn mul_monomials(a: &SymMonomial, b: &SymMonomial) -> Result<SymMonomial, Unsupported> {
    let mut out = a.0.clone();
    for (atom, exp) in &b.0 {
        let next = match out.get(atom) {
            Some(prev) => prev.checked_add(exp)?,
            None => exp.clone(),
        };
        if next.is_zero() {
            out.remove(atom);
        } else {
            out.insert(atom.clone(), next);
        }
    }
    Ok(SymMonomial(out))
}

fn sub_monomials(a: &SymMonomial, b: &SymMonomial) -> Result<SymMonomial, Unsupported> {
    let mut out = a.0.clone();
    for (atom, exp) in &b.0 {
        let next = match out.get(atom) {
            Some(prev) => prev.checked_sub(exp)?,
            None => exp.checked_neg()?,
        };
        if next.is_zero() {
            out.remove(atom);
        } else {
            out.insert(atom.clone(), next);
        }
    }
    Ok(SymMonomial(out))
}

fn monomial_sqrt(m: &SymMonomial, c: &Rat) -> Result<Option<SymExpPoly>, Unsupported> {
    let Some(root_c) = exact_nth_root_rat(c, 2)? else {
        return Ok(None);
    };
    let half = Rat::new(crate::num::Int::from_i64(1), crate::num::Int::from_i64(2))
        .map_err(to_unsupported)?;
    let mut out = BTreeMap::new();
    for (atom, exp) in &m.0 {
        let halved = exp.checked_scale(&half)?;
        if !halved.terms().values().all(Rat::is_integer) {
            return Ok(None);
        }
        if !halved.is_zero() {
            out.insert(atom.clone(), halved);
        }
    }
    Ok(Some(SymExpPoly {
        terms: BTreeMap::from([(SymMonomial(out), root_c)]),
    }))
}

fn term_to_expr(mono: &SymMonomial, coeff: &Rat) -> Expr {
    if mono.0.is_empty() {
        return rat_to_expr(coeff);
    }
    let mut num_factors = Vec::new();
    let mut den_factors = Vec::new();
    if *coeff != Rat::one() {
        num_factors.push(rat_to_expr(coeff));
    }
    for (atom, exp) in &mono.0 {
        let base = atom.to_expr();
        if let Some(c) = exp.as_constant()
            && c.is_negative()
        {
            let pos = c.neg_val();
            den_factors.push(if pos.is_one() {
                base
            } else {
                Expr::pow(base, rat_to_expr(&pos))
            });
        } else if *exp == MultiPoly::one() {
            num_factors.push(base);
        } else {
            num_factors.push(Expr::pow(base, exp.to_expr()));
        }
    }
    let num = match num_factors.len() {
        0 => Expr::int(1),
        1 => num_factors.remove(0),
        _ => Expr::mul(num_factors),
    };
    if den_factors.is_empty() {
        return num;
    }
    let den = if den_factors.len() == 1 {
        den_factors.remove(0)
    } else {
        Expr::mul(den_factors)
    };
    let inv_den = Expr::pow(den, Expr::int(-1));
    if num == Expr::int(1) {
        inv_den
    } else {
        Expr::mul(vec![num, inv_den])
    }
}

pub use super::sym_exp_parse::const_rat_eval;
