//! Expression rewriting and linear-radical detection helpers for bijective
//! 2-atom nonlinear system substitutions.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::m2_sys_nonlinear_atoms::AtomMap;

pub(super) fn detect_radical_pair(problem: &Expr, vars: &[SymbolId; 2]) -> Option<AtomMap> {
    let mut rads: Vec<(u32, Expr)> = Vec::new();
    collect_linear_radicals(problem, vars, &mut rads);
    let mut grouped: Vec<(u32, Expr)> = Vec::new();
    for (deg, rad) in rads {
        let c = canon(&rad).ok()?;
        if let Some(existing) = grouped.iter_mut().find(|(_, r)| *r == c) {
            existing.0 = existing.0.max(deg);
        } else {
            grouped.push((deg, c));
        }
    }
    if grouped.len() != 2 {
        return None;
    }
    let (a1, b1, _) = affine_coeffs(&grouped[0].1, vars)?;
    let (a2, b2, _) = affine_coeffs(&grouped[1].1, vars)?;
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    Some(AtomMap::Radicals {
        k1: grouped[0].0,
        l1: grouped[0].1.clone(),
        k2: grouped[1].0,
        l2: grouped[1].1.clone(),
    })
}

fn collect_linear_radicals(e: &Expr, vars: &[SymbolId; 2], out: &mut Vec<(u32, Expr)>) {
    if let Some((deg, rad)) = as_root(e)
        && !rad.free_symbols().is_empty()
        && affine_coeffs(&rad, vars).is_some()
    {
        out.push((deg, rad));
    }
    let _ = e.any_child(|c| {
        collect_linear_radicals(c, vars, out);
        false
    });
}

pub(crate) fn affine_coeffs(e: &Expr, vars: &[SymbolId; 2]) -> Option<(Rat, Rat, Rat)> {
    let p = MultiPoly::from_expr(e).ok()??;
    let (mut a, mut b, mut c) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (m, coeff) in p.terms() {
        if m.is_empty() {
            c = c.checked_add(coeff).ok()?;
        } else if m.len() == 1 {
            let (sym, deg) = m.first_key_value()?;
            if *deg != 1 {
                return None;
            }
            if sym == &vars[0] {
                a = a.checked_add(coeff).ok()?;
            } else if sym == &vars[1] {
                b = b.checked_add(coeff).ok()?;
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    Some((a, b, c))
}

pub(super) fn rewrite_system_with_map(
    rows: &[Expr],
    vars: &[SymbolId; 2],
    map: &AtomMap,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Vec<Expr>> {
    rows.iter()
        .map(|row| rewrite_expr(row, vars, map, u, v).and_then(|e| canon(&e).ok()))
        .collect()
}

fn rewrite_expr(
    e: &Expr,
    vars: &[SymbolId; 2],
    map: &AtomMap,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    match map {
        AtomMap::Recip => rewrite_recip(e, vars, u, v),
        AtomMap::Power(k, m) => rewrite_power(e, vars, *k, *m, u, v),
        AtomMap::Radicals { k1, l1, k2, l2 } => rewrite_radicals(e, *k1, l1, *k2, l2, u, v),
    }
}

fn rewrite_recip(e: &Expr, vars: &[SymbolId; 2], u: &SymbolId, v: &SymbolId) -> Option<Expr> {
    match e {
        Expr::Symbol(s) if s == &vars[0] => Some(Expr::pow(Expr::Symbol(u.clone()), Expr::int(-1))),
        Expr::Symbol(s) if s == &vars[1] => Some(Expr::pow(Expr::Symbol(v.clone()), Expr::int(-1))),
        Expr::Pow(b, exp) => {
            if let (Expr::Symbol(s), Expr::Int(n)) = (b.as_ref(), exp.as_ref()) {
                if s == &vars[0] {
                    return Some(Expr::pow(Expr::Symbol(u.clone()), Expr::Int(n.neg_val())));
                }
                if s == &vars[1] {
                    return Some(Expr::pow(Expr::Symbol(v.clone()), Expr::Int(n.neg_val())));
                }
            }
            Some(Expr::pow(
                rewrite_recip(b, vars, u, v)?,
                rewrite_recip(exp, vars, u, v)?,
            ))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_recip(x, vars, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_recip(x, vars, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Rel(op, l, r) => Some(Expr::rel(
            *op,
            rewrite_recip(l, vars, u, v)?,
            rewrite_recip(r, vars, u, v)?,
        )),
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        _ => None,
    }
}

fn rewrite_power(
    e: &Expr,
    vars: &[SymbolId; 2],
    k: u32,
    m: u32,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    match e {
        Expr::Symbol(s) if s == &vars[0] => (k == 1).then(|| Expr::Symbol(u.clone())),
        Expr::Symbol(s) if s == &vars[1] => (m == 1).then(|| Expr::Symbol(v.clone())),
        Expr::Pow(b, exp) => {
            if let (Expr::Symbol(s), Expr::Int(n)) = (b.as_ref(), exp.as_ref())
                && let Some(nv) = n.to_i64()
            {
                if s == &vars[0] && nv % i64::from(k) == 0 {
                    return Some(sym_pow(u, nv / i64::from(k)));
                }
                if s == &vars[1] && nv % i64::from(m) == 0 {
                    return Some(sym_pow(v, nv / i64::from(m)));
                }
                return None;
            }
            Some(Expr::pow(
                rewrite_power(b, vars, k, m, u, v)?,
                rewrite_power(exp, vars, k, m, u, v)?,
            ))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_power(x, vars, k, m, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_power(x, vars, k, m, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Rel(op, l, r) => Some(Expr::rel(
            *op,
            rewrite_power(l, vars, k, m, u, v)?,
            rewrite_power(r, vars, k, m, u, v)?,
        )),
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        _ => None,
    }
}

fn rewrite_radicals(
    e: &Expr,
    k1: u32,
    l1: &Expr,
    k2: u32,
    l2: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    if let Some((deg, rad)) = as_root(e) {
        return rewrite_root_atom(deg, &rad, k1, l1, k2, l2, u, v);
    }
    if let Expr::Symbol(s) = e {
        if *l1 == Expr::Symbol(s.clone()) {
            return Some(sym_pow(u, i64::from(k1)));
        }
        if *l2 == Expr::Symbol(s.clone()) {
            return Some(sym_pow(v, i64::from(k2)));
        }
        return None;
    }
    match e {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_radicals(x, k1, l1, k2, l2, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_radicals(x, k1, l1, k2, l2, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, exp) => Some(Expr::pow(
            rewrite_radicals(b, k1, l1, k2, l2, u, v)?,
            rewrite_radicals(exp, k1, l1, k2, l2, u, v)?,
        )),
        Expr::Rel(op, l, r) => Some(Expr::rel(
            *op,
            rewrite_radicals(l, k1, l1, k2, l2, u, v)?,
            rewrite_radicals(r, k1, l1, k2, l2, u, v)?,
        )),
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn rewrite_root_atom(
    deg: u32,
    rad: &Expr,
    k1: u32,
    l1: &Expr,
    k2: u32,
    l2: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    let cr = canon(rad).ok()?;
    if cr == *l1 && k1.is_multiple_of(deg) {
        return Some(sym_pow(u, i64::from(k1 / deg)));
    }
    if cr == *l2 && k2.is_multiple_of(deg) {
        return Some(sym_pow(v, i64::from(k2 / deg)));
    }
    if deg == 2
        && k1.is_multiple_of(2)
        && k2.is_multiple_of(2)
        && let Ok(prod) = canon(&Expr::mul(vec![l1.clone(), l2.clone()]))
        && cr == prod
    {
        return Some(Expr::mul(vec![
            sym_pow(u, i64::from(k1 / 2)),
            sym_pow(v, i64::from(k2 / 2)),
        ]));
    }
    None
}

fn sym_pow(sym: &SymbolId, exp: i64) -> Expr {
    if exp == 1 {
        Expr::Symbol(sym.clone())
    } else {
        Expr::pow(Expr::Symbol(sym.clone()), Expr::int(exp))
    }
}

fn as_root(e: &Expr) -> Option<(u32, Expr)> {
    match e {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some((2, args[0].clone())),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Expr::Int(d) = &args[0] else { return None };
            let k = u32::try_from(d.to_i64()?).ok()?;
            (2..=6).contains(&k).then(|| (k, args[1].clone()))
        }
        _ => None,
    }
}
