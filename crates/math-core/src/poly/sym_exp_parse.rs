//! Expression parsing into [`SymExpPoly`] fractions and constant rational evaluation.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use super::multivar::MultiPoly;
use super::sym_exp::{BaseAtom, MAX_SMALL_POW, SymExpPoly, SymMonomial, normalize_prime_term};
use crate::ast::{Expr, FuncKind, MathConst, Unsupported};
use crate::num::Rat;

const MAX_DEPTH: usize = 48;
const MAX_PRIME_FACTOR_BASE: u64 = 10_000;

impl SymExpPoly {
    /// Parses an expression into a normalized `SymExpPoly` (without `Sqrt`/`Root`).
    pub fn from_expr(expr: &Expr) -> Result<Option<Self>, Unsupported> {
        Self::from_expr_mode(expr, false)
    }

    /// Parses an expression into a normalized `SymExpPoly`, allowing monomial
    /// `Sqrt`/`Root` expressions (caller must enforce positivity of radical bases).
    pub fn from_expr_radicals(expr: &Expr) -> Result<Option<Self>, Unsupported> {
        Self::from_expr_mode(expr, true)
    }

    fn from_expr_mode(expr: &Expr, allow_radicals: bool) -> Result<Option<Self>, Unsupported> {
        let Some((num, den)) = Self::from_expr_fraction_mode(expr, 0, allow_radicals)? else {
            return Ok(None);
        };
        if den == Self::one() {
            return Ok(Some(num));
        }
        num.exact_div(&den)
    }

    /// Parses an expression into `(numerator, denominator)` without `Sqrt`/`Root`.
    pub fn from_expr_fraction(
        expr: &Expr,
        depth: usize,
    ) -> Result<Option<(Self, Self)>, Unsupported> {
        Self::from_expr_fraction_mode(expr, depth, false)
    }

    /// Parses an expression into `(numerator, denominator)`, allowing `Sqrt`/`Root`.
    pub fn from_expr_fraction_radicals(
        expr: &Expr,
        depth: usize,
    ) -> Result<Option<(Self, Self)>, Unsupported> {
        Self::from_expr_fraction_mode(expr, depth, true)
    }

    fn from_expr_fraction_mode(
        expr: &Expr,
        depth: usize,
        allow_radicals: bool,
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
            Expr::Add(items) => add_fractions(items, next, allow_radicals),
            Expr::Mul(items) => mul_fractions(items, next, allow_radicals),
            Expr::Pow(base, exp) => pow_fraction(base, exp, next, allow_radicals),
            Expr::Func(FuncKind::Sqrt, args) if allow_radicals && args.len() == 1 => {
                pow_fraction(&args[0], &Expr::rat(1, 2), next, true)
            }
            Expr::Func(FuncKind::Root, args) if allow_radicals && args.len() == 2 => {
                let Some(deg) = const_rat_eval(&args[0], 0)
                    .filter(Rat::is_integer)
                    .and_then(|r| r.numer().to_i64())
                    .filter(|&n| (2..=12).contains(&n))
                else {
                    return Ok(None);
                };
                pow_fraction(&args[1], &Expr::rat(1, deg), next, true)
            }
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
    allow_radicals: bool,
) -> Result<Option<(SymExpPoly, SymExpPoly)>, Unsupported> {
    let mut num = SymExpPoly::zero();
    let mut den = SymExpPoly::one();
    for item in items {
        let Some((n, d)) = SymExpPoly::from_expr_fraction_mode(item, depth, allow_radicals)? else {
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
    allow_radicals: bool,
) -> Result<Option<(SymExpPoly, SymExpPoly)>, Unsupported> {
    let mut num = SymExpPoly::one();
    let mut den = SymExpPoly::one();
    for item in items {
        let Some((n, d)) = SymExpPoly::from_expr_fraction_mode(item, depth, allow_radicals)? else {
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
    allow_radicals: bool,
) -> Result<Option<(SymExpPoly, SymExpPoly)>, Unsupported> {
    let Some((bn, bd)) = SymExpPoly::from_expr_fraction_mode(base, depth, allow_radicals)? else {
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
    scale_monomial_pow(mono, coeff, &exp_poly, allow_radicals)
}

fn scale_monomial_pow(
    mono: &SymMonomial,
    coeff: &Rat,
    exp_poly: &MultiPoly,
    allow_radicals: bool,
) -> Result<Option<(SymExpPoly, SymExpPoly)>, Unsupported> {
    let mut scaled = BTreeMap::new();
    for (atom, e) in &mono.0 {
        let next = e.checked_mul(exp_poly)?;
        if !next.is_zero() {
            scaled.insert(atom.clone(), next);
        }
    }
    if *coeff != Rat::one() {
        if !allow_radicals || !coeff.is_positive() {
            return Ok(None);
        }
        let Some(factors) = factor_positive_rat(coeff) else {
            return Ok(None);
        };
        for (prime, mult) in factors {
            let delta = exp_poly.checked_scale(&Rat::from_i64(mult))?;
            let atom = BaseAtom::Prime(prime);
            let next = match scaled.get(&atom) {
                Some(prev) => prev.checked_add(&delta)?,
                None => delta,
            };
            if next.is_zero() {
                scaled.remove(&atom);
            } else {
                scaled.insert(atom, next);
            }
        }
    }
    let (norm_m, norm_c) = normalize_prime_term(SymMonomial(scaled), Rat::one())?;
    let mut terms = BTreeMap::new();
    if !norm_c.is_zero() {
        terms.insert(norm_m, norm_c);
    }
    Ok(Some((SymExpPoly { terms }, SymExpPoly::one())))
}

fn factor_positive_rat(r: &Rat) -> Option<BTreeMap<u64, i64>> {
    let n = u64::try_from(r.numer().to_i64()?).ok()?;
    let d = u64::try_from(r.denom().to_i64()?).ok()?;
    if n == 0 || d == 0 || n > 1_000_000_000_000 || d > 1_000_000_000_000 {
        return None;
    }
    let mut out = BTreeMap::new();
    factor_u64(n, 1, &mut out)?;
    factor_u64(d, -1, &mut out)?;
    Some(out)
}

fn factor_u64(mut val: u64, sign: i64, out: &mut BTreeMap<u64, i64>) -> Option<()> {
    let mut p = 2_u64;
    while p * p <= val && p <= MAX_PRIME_FACTOR_BASE {
        while val.is_multiple_of(p) {
            *out.entry(p).or_insert(0) += sign;
            val /= p;
        }
        p = if p == 2 { 3 } else { p + 2 };
    }
    if val > 1 {
        if val > MAX_PRIME_FACTOR_BASE {
            return None;
        }
        *out.entry(val).or_insert(0) += sign;
    }
    Some(())
}
