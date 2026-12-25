//! Expression parsing into [`SymExpPoly`] fractions and constant rational evaluation.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use super::multivar::MultiPoly;
use super::sym_exp::{BaseAtom, MAX_SMALL_POW, SymExpPoly, SymMonomial};
use crate::ast::{Expr, MathConst, Unsupported};
use crate::num::Rat;

const MAX_DEPTH: usize = 48;

impl SymExpPoly {
    /// Parses an expression into a normalized `SymExpPoly` (supporting exact
    /// polynomial/monomial quotients when divisible).
    pub fn from_expr(expr: &Expr) -> Result<Option<Self>, Unsupported> {
        let Some((num, den)) = Self::from_expr_fraction(expr, 0)? else {
            return Ok(None);
        };
        if den == Self::one() {
            return Ok(Some(num));
        }
        num.exact_div(&den)
    }

    /// Parses an expression into `(numerator, denominator)` as a `SymExpPoly` pair.
    pub fn from_expr_fraction(
        expr: &Expr,
        depth: usize,
    ) -> Result<Option<(Self, Self)>, Unsupported> {
        if depth > MAX_DEPTH {
            return Err(Unsupported::OutOfScope("expr_depth_exceeded"));
        }
        let next = depth + 1;
        match expr {
            Expr::Int(v) => Ok(Some((
                Self::constant(Rat::from_int(v.clone())),
                Self::one(),
            ))),
            Expr::Rat(v) => Ok(Some((Self::constant(v.clone()), Self::one()))),
            Expr::Const(c @ (MathConst::E | MathConst::Pi)) => {
                Ok(Some((Self::atom(BaseAtom::Const(*c)), Self::one())))
            }
            Expr::Symbol(s) => Ok(Some((Self::atom(BaseAtom::Symbol(s.clone())), Self::one()))),
            Expr::Add(items) => add_fractions(items, next),
            Expr::Mul(items) => mul_fractions(items, next),
            Expr::Pow(base, exp) => pow_fraction(base, exp, next),
            _ => Ok(None),
        }
    }
}

/// Evaluates a constant rational expression tree (including uncanonicalized `a * b^(-1)`).
pub fn const_rat_eval(expr: &Expr, depth: usize) -> Option<Rat> {
    if depth > 16 {
        return None;
    }
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(v) => Some(v.clone()),
        Expr::Add(xs) => xs.iter().try_fold(Rat::zero(), |a, x| {
            a.checked_add(&const_rat_eval(x, depth + 1)?).ok()
        }),
        Expr::Mul(xs) => xs.iter().try_fold(Rat::one(), |a, x| {
            a.checked_mul(&const_rat_eval(x, depth + 1)?).ok()
        }),
        Expr::Pow(b, e) => {
            let base = const_rat_eval(b, depth + 1)?;
            let er = const_rat_eval(e, depth + 1)?;
            if !er.is_integer() {
                return None;
            }
            let k = i32::try_from(er.numer().to_i64()?).ok()?;
            base.checked_pow(k).ok()
        }
        _ => None,
    }
}

fn add_fractions(
    items: &[Expr],
    depth: usize,
) -> Result<Option<(SymExpPoly, SymExpPoly)>, Unsupported> {
    let mut num = SymExpPoly::zero();
    let mut den = SymExpPoly::one();
    for item in items {
        let Some((n, d)) = SymExpPoly::from_expr_fraction(item, depth)? else {
            return Ok(None);
        };
        if den == d {
            num = num.checked_add(&n)?;
        } else {
            num = num.checked_mul(&d)?.checked_add(&n.checked_mul(&den)?)?;
            den = den.checked_mul(&d)?;
        }
    }
    Ok(Some((num, den)))
}

fn mul_fractions(
    items: &[Expr],
    depth: usize,
) -> Result<Option<(SymExpPoly, SymExpPoly)>, Unsupported> {
    let mut num = SymExpPoly::one();
    let mut den = SymExpPoly::one();
    for item in items {
        let Some((n, d)) = SymExpPoly::from_expr_fraction(item, depth)? else {
            return Ok(None);
        };
        num = num.checked_mul(&n)?;
        den = den.checked_mul(&d)?;
    }
    Ok(Some((num, den)))
}

fn pow_fraction(
    base: &Expr,
    exp: &Expr,
    depth: usize,
) -> Result<Option<(SymExpPoly, SymExpPoly)>, Unsupported> {
    let Some((bn, bd)) = SymExpPoly::from_expr_fraction(base, depth)? else {
        return Ok(None);
    };
    let exp_rat = const_rat_eval(exp, 0);
    if let Some(r) = &exp_rat
        && r.is_integer()
        && let Some(k) = r.numer().to_i64()
        && k.unsigned_abs() <= u64::from(MAX_SMALL_POW)
    {
        let p = u32::try_from(k.unsigned_abs()).unwrap_or(0);
        if k >= 0 {
            return Ok(Some((bn.checked_pow_u32(p)?, bd.checked_pow_u32(p)?)));
        }
        if bn.is_zero() {
            return Err(Unsupported::OutOfScope("division_by_zero"));
        }
        return Ok(Some((bd.checked_pow_u32(p)?, bn.checked_pow_u32(p)?)));
    }
    let exp_poly = if let Some(r) = exp_rat {
        MultiPoly::constant(r)
    } else {
        let Some(p) = MultiPoly::from_expr(exp)? else {
            return Ok(None);
        };
        p
    };
    let Some(base_mono_poly) = (if bd == SymExpPoly::one() {
        Some(bn)
    } else {
        bn.exact_div(&bd)?
    }) else {
        return Ok(None);
    };
    let Some((mono, coeff)) = base_mono_poly.as_monomial() else {
        return Ok(None);
    };
    if *coeff != Rat::one() {
        return Ok(None);
    }
    let mut scaled = BTreeMap::new();
    for (atom, e) in &mono.0 {
        let next = e.checked_mul(&exp_poly)?;
        if !next.is_zero() {
            scaled.insert(atom.clone(), next);
        }
    }
    let mut terms = BTreeMap::new();
    terms.insert(SymMonomial(scaled), Rat::one());
    Ok(Some((SymExpPoly { terms }, SymExpPoly::one())))
}
