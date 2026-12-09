//! Quotient-ring polynomial reduction over `Q[sin u, cos u] / (sin^2 + cos^2 - 1)`
//! for `engine::m3_trig_rat`.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

const MAX_POLY_TERMS: usize = 128;

pub(super) type PolyFrac = (MultiPoly, MultiPoly);

pub(super) fn to_rational(
    expr: &Expr,
    angle: &Expr,
    s_sym: &SymbolId,
    c_sym: &SymbolId,
) -> Result<Option<PolyFrac>, Unsupported> {
    match expr {
        Expr::Int(v) => Ok(Some((
            MultiPoly::constant(Rat::from_int(v.clone())),
            MultiPoly::one(),
        ))),
        Expr::Rat(v) => Ok(Some((MultiPoly::constant(v.clone()), MultiPoly::one()))),
        Expr::Func(FuncKind::Sin, args) if args.len() == 1 && &args[0] == angle => {
            Ok(Some((MultiPoly::var(s_sym.clone()), MultiPoly::one())))
        }
        Expr::Func(FuncKind::Cos, args) if args.len() == 1 && &args[0] == angle => {
            Ok(Some((MultiPoly::var(c_sym.clone()), MultiPoly::one())))
        }
        Expr::Add(items) => fold_add(items, angle, s_sym, c_sym),
        Expr::Mul(items) => fold_mul(items, angle, s_sym, c_sym),
        Expr::Pow(base, exp) => {
            let Some(p) = (match exp.as_ref() {
                Expr::Int(v) => v.to_i64(),
                _ => None,
            }) else {
                return Ok(None);
            };
            if p.abs() > 6 {
                return Ok(None);
            }
            let Some((num, den)) = to_rational(base, angle, s_sym, c_sym)? else {
                return Ok(None);
            };
            let (b_num, b_den) = if p < 0 { (den, num) } else { (num, den) };
            let exp_u = u32::try_from(p.unsigned_abs()).unwrap_or(0);
            let n = b_num.checked_pow(exp_u)?;
            let d = b_den.checked_pow(exp_u)?;
            Ok(bounded_frac(n, d))
        }
        _ => Ok(None),
    }
}

fn fold_add(
    items: &[Expr],
    angle: &Expr,
    s_sym: &SymbolId,
    c_sym: &SymbolId,
) -> Result<Option<PolyFrac>, Unsupported> {
    let mut acc = (MultiPoly::zero(), MultiPoly::one());
    for item in items {
        let Some((n, d)) = to_rational(item, angle, s_sym, c_sym)? else {
            return Ok(None);
        };
        let next_n = if acc.1 == d {
            acc.0.checked_add(&n)?
        } else {
            acc.0
                .checked_mul(&d)?
                .checked_add(&n.checked_mul(&acc.1)?)?
        };
        let next_d = if acc.1 == d {
            d
        } else {
            acc.1.checked_mul(&d)?
        };
        let Some(pair) = bounded_frac(next_n, next_d) else {
            return Ok(None);
        };
        acc = pair;
    }
    Ok(Some(acc))
}

fn fold_mul(
    items: &[Expr],
    angle: &Expr,
    s_sym: &SymbolId,
    c_sym: &SymbolId,
) -> Result<Option<PolyFrac>, Unsupported> {
    let mut acc = (MultiPoly::one(), MultiPoly::one());
    for item in items {
        let Some((n, d)) = to_rational(item, angle, s_sym, c_sym)? else {
            return Ok(None);
        };
        let Some(pair) = bounded_frac(acc.0.checked_mul(&n)?, acc.1.checked_mul(&d)?) else {
            return Ok(None);
        };
        acc = pair;
    }
    Ok(Some(acc))
}

fn bounded_frac(n: MultiPoly, d: MultiPoly) -> Option<PolyFrac> {
    if n.terms().len() > MAX_POLY_TERMS || d.terms().len() > MAX_POLY_TERMS {
        return None;
    }
    Some((n, d))
}

/// Reduces `num / den` modulo `elim^2 = 1 - keep^2` and cancels both linear `elim`
/// and univariate polynomial GCDs in `keep`.
pub(super) fn reduce_in_quotient(
    num: &MultiPoly,
    den: &MultiPoly,
    s_sym: &SymbolId,
    c_sym: &SymbolId,
    angle: &Expr,
    elim_cos: bool,
) -> Result<Option<(Expr, Option<Expr>)>, Unsupported> {
    let (keep, elim) = if elim_cos {
        (s_sym, c_sym)
    } else {
        (c_sym, s_sym)
    };
    let (mut n0, mut n1) = split_mod_pythag(num, keep, elim)?;
    let (mut d0, mut d1) = split_mod_pythag(den, keep, elim)?;
    if d0.is_zero() && d1.is_zero() {
        return Ok(None);
    }
    if n0.is_zero() && d0.is_zero() {
        n0 = n1;
        n1 = UniPoly::zero();
        d0 = d1;
        d1 = UniPoly::zero();
    }
    let g = gcd_four(&n0, &n1, &d0, &d1)?;
    if g.degree().is_some_and(|deg| deg > 0) {
        n0 = n0.checked_div_rem(&g)?.0;
        n1 = n1.checked_div_rem(&g)?.0;
        d0 = d0.checked_div_rem(&g)?.0;
        d1 = d1.checked_div_rem(&g)?.0;
    }
    let scale = leading_scale(&d0, &d1)?;
    if !scale.is_one() {
        n0 = n0.checked_scale(&scale)?;
        n1 = n1.checked_scale(&scale)?;
        d0 = d0.checked_scale(&scale)?;
        d1 = d1.checked_scale(&scale)?;
    }
    let keep_expr = trig_expr(!elim_cos, angle);
    let elim_expr = trig_expr(elim_cos, angle);
    let num_expr = rebuild_linear(&n0, &n1, &keep_expr, &elim_expr);
    let den_expr = rebuild_linear(&d0, &d1, &keep_expr, &elim_expr);
    let compact = compact_tan_cot(&n0, &n1, &d0, &d1, elim_cos, angle);
    let expr = if d1.is_zero() && d0 == UniPoly::one() {
        num_expr
    } else {
        Expr::mul(vec![num_expr, Expr::pow(den_expr, Expr::int(-1))])
    };
    Ok(Some((expr, compact)))
}

fn split_mod_pythag(
    poly: &MultiPoly,
    keep: &SymbolId,
    elim: &SymbolId,
) -> Result<(UniPoly, UniPoly), Unsupported> {
    let one_minus_k2 = UniPoly::from_coeffs(vec![Rat::one(), Rat::zero(), Rat::from_i64(-1)])?;
    let mut even_part = UniPoly::zero();
    let mut odd_part = UniPoly::zero();
    for (mon, coeff) in poly.terms() {
        let k_exp = usize::try_from(mon.get(keep).copied().unwrap_or(0)).unwrap_or(0);
        let e_exp = mon.get(elim).copied().unwrap_or(0);
        let mut coeffs = vec![Rat::zero(); k_exp + 1];
        coeffs[k_exp] = coeff.clone();
        let base = UniPoly::from_coeffs(coeffs)?;
        let factor = poly_pow(&one_minus_k2, e_exp / 2)?;
        let term = base.checked_mul(&factor)?;
        if e_exp % 2 == 0 {
            even_part = even_part.checked_add(&term)?;
        } else {
            odd_part = odd_part.checked_add(&term)?;
        }
    }
    Ok((even_part, odd_part))
}

fn poly_pow(base: &UniPoly, exp: u32) -> Result<UniPoly, Unsupported> {
    let mut acc = UniPoly::one();
    for _ in 0..exp {
        acc = acc.checked_mul(base)?;
    }
    Ok(acc)
}

fn gcd_four(a: &UniPoly, b: &UniPoly, c: &UniPoly, d: &UniPoly) -> Result<UniPoly, Unsupported> {
    let mut acc = UniPoly::zero();
    for p in [a, b, c, d] {
        if !p.is_zero() {
            acc = if acc.is_zero() {
                p.clone()
            } else {
                acc.checked_gcd(p)?
            };
        }
    }
    Ok(acc)
}

fn leading_scale(d0: &UniPoly, d1: &UniPoly) -> Result<Rat, Unsupported> {
    let lead = if !d1.is_zero() {
        d1.leading_coeff()
    } else {
        d0.leading_coeff()
    };
    let Some(coeff) = lead else {
        return Ok(Rat::one());
    };
    coeff
        .checked_recip()
        .map_err(|_| Unsupported::OutOfScope("division_by_zero"))
}

fn rebuild_linear(p0: &UniPoly, p1: &UniPoly, keep_expr: &Expr, elim_expr: &Expr) -> Expr {
    let dummy = SymbolId::new("\u{1}k");
    let mut parts = Vec::new();
    if !p0.is_zero() {
        parts.push(substitute_sym(&p0.to_expr(&dummy), &dummy, keep_expr));
    }
    if !p1.is_zero() {
        let e_part = if *p1 == UniPoly::one() {
            elim_expr.clone()
        } else {
            Expr::mul(vec![
                substitute_sym(&p1.to_expr(&dummy), &dummy, keep_expr),
                elim_expr.clone(),
            ])
        };
        parts.push(e_part);
    }
    match parts.len() {
        0 => Expr::int(0),
        1 => parts.remove(0),
        _ => Expr::add(parts),
    }
}

fn substitute_sym(expr: &Expr, sym: &SymbolId, replacement: &Expr) -> Expr {
    let mut map = BTreeMap::new();
    map.insert(sym.clone(), replacement.clone());
    replace_symbols(expr, &map)
}

fn replace_symbols(expr: &Expr, map: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(s) => map.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(items) => Expr::add(items.iter().map(|i| replace_symbols(i, map)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| replace_symbols(i, map)).collect()),
        Expr::Pow(b, e) => Expr::pow(replace_symbols(b, map), replace_symbols(e, map)),
        other => other.clone(),
    }
}

/// Detects clean `k * sin(u)/cos(u) -> k * tan(u)` and `k * cos(u)/sin(u) -> k * cot(u)`.
fn compact_tan_cot(
    n0: &UniPoly,
    n1: &UniPoly,
    d0: &UniPoly,
    d1: &UniPoly,
    elim_cos: bool,
    angle: &Expr,
) -> Option<Expr> {
    if !d1.is_zero() || d0.degree() != Some(1) || !d0.coeff(0).is_zero() || !d0.coeff(1).is_one() {
        return None;
    }
    if !n0.is_zero() || n1.degree() != Some(0) {
        return None;
    }
    let k = n1.coeff(0);
    let func = if elim_cos {
        FuncKind::Cot
    } else {
        FuncKind::Tan
    };
    let call = Expr::func(func, vec![angle.clone()]);
    Some(if k.is_one() {
        call
    } else {
        Expr::mul(vec![Expr::Rat(k), call])
    })
}

fn trig_expr(is_cos: bool, angle: &Expr) -> Expr {
    Expr::func(
        if is_cos { FuncKind::Cos } else { FuncKind::Sin },
        vec![angle.clone()],
    )
}
