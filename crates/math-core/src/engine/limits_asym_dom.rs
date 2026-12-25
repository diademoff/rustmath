#![forbid(unsafe_code)]
//! Dominant-asymptotic extractor `coeff * exp_base^t * t^poly` for extended infinity limits.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::{Int, Rat};

const MAX_DEPTH: usize = 48;

#[derive(Clone, Debug)]
pub(super) struct AsymDom {
    pub(super) coeff: Expr,
    pub(super) sign: i8,
    pub(super) exp_base: Rat,
    pub(super) poly: Rat,
}

pub(super) fn eval_dom_limit(
    expr: &Expr,
    var: &SymbolId,
    positive: bool,
) -> Result<Option<super::limits_helpers::LimitValue>, Unsupported> {
    use super::limits_helpers::LimitValue;
    let Some(term) = asym_dom(expr, var, positive, 0) else {
        return Ok(None);
    };
    match (term.exp_base, term.poly).cmp(&(Rat::one(), Rat::zero())) {
        Ordering::Less => Ok(Some(LimitValue::Finite(Expr::int(0)))),
        Ordering::Equal => Ok(Some(LimitValue::Finite(canon(&term.coeff)?))),
        Ordering::Greater => Ok(match term.sign {
            1 => Some(LimitValue::PosInfinity),
            -1 => Some(LimitValue::NegInfinity),
            _ => None,
        }),
    }
}

pub(super) fn eval_dom_value(
    expr: &Expr,
    var: &SymbolId,
    positive: bool,
) -> Result<Option<Expr>, Unsupported> {
    match eval_dom_limit(expr, var, positive)? {
        Some(super::limits_helpers::LimitValue::Finite(v)) => Ok(Some(v)),
        _ => Ok(None),
    }
}

pub(super) fn asym_dom(
    expr: &Expr,
    var: &SymbolId,
    positive: bool,
    depth: usize,
) -> Option<AsymDom> {
    if depth > MAX_DEPTH {
        return None;
    }
    let next = depth + 1;
    if !expr.free_symbols().contains(var) {
        let folded = canon(expr).ok()?;
        let sign = match as_rat(&folded) {
            Some(r) if r.is_positive() => 1,
            Some(r) if r.is_negative() => -1,
            Some(_) => 0,
            None => 2,
        };
        return Some(AsymDom {
            coeff: folded,
            sign,
            exp_base: Rat::one(),
            poly: Rat::zero(),
        });
    }
    match expr {
        Expr::Symbol(s) if s == var => Some(AsymDom {
            coeff: Expr::int(if positive { 1 } else { -1 }),
            sign: if positive { 1 } else { -1 },
            exp_base: Rat::one(),
            poly: Rat::one(),
        }),
        Expr::Mul(items) => items.iter().try_fold(
            AsymDom {
                coeff: Expr::int(1),
                sign: 1,
                exp_base: Rat::one(),
                poly: Rat::zero(),
            },
            |acc, i| mul_dom(&acc, &asym_dom(i, var, positive, next)?),
        ),
        Expr::Add(items) => sum_dom(items, var, positive, next),
        Expr::Pow(b, e) => pow_dom(b, e, var, positive, next),
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            abs_dom(asym_dom(&args[0], var, positive, next)?)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            root_dom(&asym_dom(&args[0], var, positive, next)?, 2)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let k = as_rat(&args[0]).filter(Rat::is_integer)?.numer().to_i64()?;
            if !(2..=12).contains(&k) {
                return None;
            }
            root_dom(&asym_dom(&args[1], var, positive, next)?, k)
        }
        _ => None,
    }
}

fn abs_dom(inner: AsymDom) -> Option<AsymDom> {
    if inner.sign == 0 || inner.sign == 2 {
        return None;
    }
    let coeff = if inner.sign < 0 {
        canon(&Expr::mul(vec![Expr::int(-1), inner.coeff])).ok()?
    } else {
        inner.coeff
    };
    Some(AsymDom {
        coeff,
        sign: 1,
        exp_base: inner.exp_base,
        poly: inner.poly,
    })
}

fn mul_dom(a: &AsymDom, b: &AsymDom) -> Option<AsymDom> {
    if a.sign == 0 || b.sign == 0 {
        return Some(AsymDom {
            coeff: Expr::int(0),
            sign: 0,
            exp_base: Rat::one(),
            poly: Rat::zero(),
        });
    }
    let sign = if a.sign == 2 || b.sign == 2 {
        2
    } else {
        a.sign * b.sign
    };
    Some(AsymDom {
        coeff: canon(&Expr::mul(vec![a.coeff.clone(), b.coeff.clone()])).ok()?,
        sign,
        exp_base: a.exp_base.checked_mul(&b.exp_base).ok()?,
        poly: a.poly.checked_add(&b.poly).ok()?,
    })
}

fn sum_dom(items: &[Expr], var: &SymbolId, positive: bool, depth: usize) -> Option<AsymDom> {
    let mut grouped: BTreeMap<(Rat, Rat), Vec<AsymDom>> = BTreeMap::new();
    for item in items {
        let t = asym_dom(item, var, positive, depth)?;
        if t.sign == 0 {
            continue;
        }
        grouped
            .entry((t.exp_base.clone(), t.poly.clone()))
            .or_default()
            .push(t);
    }
    let (key, terms) = grouped.into_iter().next_back()?;
    let coeffs: Vec<Expr> = terms.iter().map(|t| t.coeff.clone()).collect();
    let coeff = canon(&if coeffs.len() == 1 {
        coeffs[0].clone()
    } else {
        Expr::add(coeffs)
    })
    .ok()?;
    let sign = if terms.iter().all(|t| t.sign == 1) {
        1
    } else if terms.iter().all(|t| t.sign == -1) {
        -1
    } else if terms.len() == 1 && terms[0].sign == 2 {
        2
    } else {
        let r = as_rat(&coeff)?;
        if r.is_zero() {
            return None;
        }
        if r.is_positive() { 1 } else { -1 }
    };
    Some(AsymDom {
        coeff,
        sign,
        exp_base: key.0,
        poly: key.1,
    })
}

fn pow_dom(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    positive: bool,
    depth: usize,
) -> Option<AsymDom> {
    if !base.free_symbols().contains(var) {
        return exp_base_dom(base, exp, var, positive);
    }
    let power = as_rat(exp)?;
    let inner = asym_dom(base, var, positive, depth)?;
    if inner.sign == 0 {
        return power.is_positive().then(|| AsymDom {
            coeff: Expr::int(0),
            sign: 0,
            exp_base: Rat::one(),
            poly: Rat::zero(),
        });
    }
    let den = power.denom().to_i64()?;
    let num = power.numer().to_i64()?;
    if inner.sign == 2 && (den > 1 || num < 0) {
        return None;
    }
    let rooted = if den == 1 {
        inner
    } else if (2..=12).contains(&den) {
        root_dom(&inner, den)?
    } else {
        return None;
    };
    let p = i32::try_from(num).ok()?;
    let sign = if rooted.sign == 2 {
        2
    } else if rooted.sign < 0 && num.rem_euclid(2) != 0 {
        -1
    } else {
        1
    };
    Some(AsymDom {
        coeff: canon(&Expr::pow(rooted.coeff, Expr::int(num))).ok()?,
        sign,
        exp_base: rooted.exp_base.checked_pow(p).ok()?,
        poly: rooted.poly.checked_mul(&Rat::from_i64(num)).ok()?,
    })
}

fn root_dom(inner: &AsymDom, k: i64) -> Option<AsymDom> {
    if !inner.exp_base.is_one()
        || inner.sign == 0
        || inner.sign == 2
        || (k % 2 == 0 && inner.sign < 0)
    {
        return None;
    }
    let inv = Rat::new(Int::one(), Int::from_i64(k)).ok()?;
    let poly = inner.poly.checked_mul(&inv).ok()?;
    let coeff = if k == 2 {
        canon(&Expr::func(FuncKind::Sqrt, vec![inner.coeff.clone()])).ok()?
    } else {
        canon(&Expr::func(
            FuncKind::Root,
            vec![Expr::int(k), inner.coeff.clone()],
        ))
        .ok()?
    };
    Some(AsymDom {
        coeff,
        sign: if inner.sign < 0 { -1 } else { 1 },
        exp_base: Rat::one(),
        poly,
    })
}

/// Parses `sqrt(A) - B` or `B - sqrt(A)` in a reciprocal denominator for conjugation.
pub(super) fn parse_recip_sqrt(
    den: &Expr,
) -> Result<Option<(Expr, Expr, Expr, bool)>, Unsupported> {
    let Expr::Add(items) = den else {
        return Ok(None);
    };
    let [first, second] = items.as_slice() else {
        return Ok(None);
    };
    let signed_sqrt = |e: &Expr| -> Option<(i8, Expr)> {
        if let Expr::Func(FuncKind::Sqrt, args) = e
            && args.len() == 1
        {
            return Some((1, args[0].clone()));
        }
        let Expr::Mul(xs) = e else {
            return None;
        };
        let [a, b] = xs.as_slice() else {
            return None;
        };
        let is_neg = |x: &Expr| as_rat(x) == Some(Rat::from_i64(-1));
        if is_neg(a)
            && let Expr::Func(FuncKind::Sqrt, args) = b
            && args.len() == 1
        {
            return Some((-1, args[0].clone()));
        }
        if is_neg(b)
            && let Expr::Func(FuncKind::Sqrt, args) = a
            && args.len() == 1
        {
            return Some((-1, args[0].clone()));
        }
        None
    };
    let mk_sq = |e: &Expr| canon(&Expr::pow(e.clone(), Expr::int(2)));
    let mk_neg = |e: &Expr| canon(&Expr::mul(vec![Expr::int(-1), e.clone()]));
    Ok(match (signed_sqrt(first), signed_sqrt(second)) {
        (Some((1, r)), None) => {
            let nb = mk_neg(second)?;
            Some((r, nb.clone(), mk_sq(&nb)?, false))
        }
        (None, Some((1, r))) => {
            let nb = mk_neg(first)?;
            Some((r, nb.clone(), mk_sq(&nb)?, false))
        }
        (Some((1, r1)), Some((-1, r2))) | (Some((-1, r2)), Some((1, r1))) => {
            Some((r1, Expr::func(FuncKind::Sqrt, vec![r2.clone()]), r2, false))
        }
        (Some((-1, r)), None) => Some((r, second.clone(), mk_sq(second)?, true)),
        (None, Some((-1, r))) => Some((r, first.clone(), mk_sq(first)?, true)),
        _ => None,
    })
}

fn exp_base_dom(base: &Expr, exp: &Expr, var: &SymbolId, positive: bool) -> Option<AsymDom> {
    let folded = canon(base).ok()?;
    let b = as_rat(&folded)?;
    if !b.is_positive() {
        return None;
    }
    let ep = crate::poly::unipoly::UniPoly::from_expr(exp, var).ok()??;
    if ep.degree() != Some(1) {
        return None;
    }
    let a = ep
        .coeff(1)
        .is_integer()
        .then(|| ep.coeff(1).numer().to_i64())??;
    let d = ep
        .coeff(0)
        .is_integer()
        .then(|| ep.coeff(0).numer().to_i64())??;
    let (k, d32) = (i32::try_from(a).ok()?, i32::try_from(d).ok()?);
    if k.unsigned_abs() > 8 || d32.unsigned_abs() > 16 {
        return None;
    }
    let signed_k = if positive { k } else { k.checked_neg()? };
    let exp_base = b.checked_pow(signed_k).ok()?;
    let scale = b.checked_pow(d32).ok()?;
    let coeff = if scale.is_integer() {
        Expr::Int(scale.numer())
    } else {
        Expr::Rat(scale)
    };
    Some(AsymDom {
        coeff,
        sign: 1,
        exp_base,
        poly: Rat::zero(),
    })
}
