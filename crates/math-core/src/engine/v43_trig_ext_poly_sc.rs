//! Bivariate `(sin u, cos u)` homogeneous `tan(u)` and linear-factor
//! `(sin u - k*cos u)` polynomial solvers.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;

use super::common::{
    AngleLin, Family, flatten_add, flatten_mul, map_expr, neg_expr, prod_expr, sum_expr,
};
use super::ms::{Ms, ms_add, ms_from_expr, ms_i64, ms_mul, ms_to_expr};
use super::ms_poly::{MsPoly, lift_trig_value, poly_add, poly_mul, poly_pow, solve_ms_poly};
use super::poly::{build_angle_expr, find_base_angle, solve_periodic_eq};
use super::poly_sub::expand_pi_shifts;
use super::poly_tan::clear_neg_pow_in;

/// Solves `(sin u, cos u)` polynomials homogeneous in `tan(u)` or divisible by `sin u - k*cos u`.
pub(super) fn try_bivariate_sc_factor(diff: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let shifted = expand_pi_shifts(diff, var);
    let base = find_base_angle(&shifted, var)?;
    let u = build_angle_expr(&base, var);
    let (su, cu) = (
        Expr::func(FuncKind::Sin, vec![u.clone()]),
        Expr::func(FuncKind::Cos, vec![u.clone()]),
    );
    let rw = rewrite_trig_to_sc(&shifted, &u, &su, &cu)?;
    let (s_sym, c_sym) = (SymbolId::new("__s_sc"), SymbolId::new("__c_sc"));
    let in_sc = map_expr(&rw, &mut |e| {
        if e == &su {
            Some(Expr::Symbol(s_sym.clone()))
        } else if e == &cu {
            Some(Expr::Symbol(c_sym.clone()))
        } else {
            None
        }
    });
    if in_sc.free_symbols().contains(var) {
        return None;
    }
    let cleared = clear_neg_pow_in(&clear_neg_pow_in(&in_sc, &s_sym)?, &c_sym)?;
    try_common_sc_factor(&cleared, &s_sym, &c_sym, &base, var)
        .or_else(|| try_homog_tan_poly(&cleared, &s_sym, &c_sym, &base))
        .or_else(|| try_lin_homog_factor(&cleared, &s_sym, &c_sym, &base, var))
}

fn try_common_sc_factor(
    poly_sc: &Expr,
    s_sym: &SymbolId,
    c_sym: &SymbolId,
    base: &AngleLin,
    var: &SymbolId,
) -> Option<Vec<Family>> {
    let mut terms = Vec::new();
    flatten_add(poly_sc, &mut terms);
    let parsed: Vec<(Ms, u32, u32)> = terms
        .iter()
        .map(|t| parse_sc_monomial(t, s_sym, c_sym))
        .collect::<Option<_>>()?;
    let min_s = parsed.iter().map(|(_, ds, _)| *ds).min()?;
    let min_c = parsed.iter().map(|(_, _, dc)| *dc).min()?;
    if min_s == 0 && min_c == 0 {
        return None;
    }
    let (fk, drop_s, drop_c) = if min_s > 0 {
        (FuncKind::Sin, 1u32, 0u32)
    } else {
        (FuncKind::Cos, 0u32, 1u32)
    };
    let u = build_angle_expr(base, var);
    let (su, cu) = (
        Expr::func(FuncKind::Sin, vec![u.clone()]),
        Expr::func(FuncKind::Cos, vec![u]),
    );
    let mut q_terms = Vec::new();
    for (c, ds, dc) in parsed {
        let mut facs = vec![ms_to_expr(&c)];
        let (ns, nc) = (ds - drop_s, dc - drop_c);
        if ns == 1 {
            facs.push(su.clone());
        } else if ns > 1 {
            facs.push(Expr::pow(su.clone(), Expr::int(i64::from(ns))));
        }
        if nc == 1 {
            facs.push(cu.clone());
        } else if nc > 1 {
            facs.push(Expr::pow(cu.clone(), Expr::int(i64::from(nc))));
        }
        q_terms.push(prod_expr(facs));
    }
    let mut fams = lift_trig_value(fk, &Expr::int(0), base)?;
    let q_eq = Expr::rel(RelOp::Eq, sum_expr(q_terms), Expr::int(0));
    fams.extend(solve_periodic_eq(&q_eq, var)?);
    Some(fams)
}

pub(super) fn rewrite_trig_to_sc(expr: &Expr, u: &Expr, su: &Expr, cu: &Expr) -> Option<Expr> {
    let two_u = canon(&Expr::mul(vec![Expr::int(2), u.clone()])).ok()?;
    let three_u = canon(&Expr::mul(vec![Expr::int(3), u.clone()])).ok()?;
    Some(map_expr(expr, &mut |e| match e {
        Expr::Func(FuncKind::Tan, a) if a.len() == 1 && a[0] == *u => Some(Expr::mul(vec![
            su.clone(),
            Expr::pow(cu.clone(), Expr::int(-1)),
        ])),
        Expr::Func(FuncKind::Cot, a) if a.len() == 1 && a[0] == *u => Some(Expr::mul(vec![
            cu.clone(),
            Expr::pow(su.clone(), Expr::int(-1)),
        ])),
        Expr::Func(FuncKind::Sin, a) if a.len() == 1 && a[0] == two_u => {
            Some(Expr::mul(vec![Expr::int(2), su.clone(), cu.clone()]))
        }
        Expr::Func(FuncKind::Cos, a) if a.len() == 1 && a[0] == two_u => Some(Expr::add(vec![
            Expr::pow(cu.clone(), Expr::int(2)),
            neg_expr(Expr::pow(su.clone(), Expr::int(2))),
        ])),
        Expr::Func(FuncKind::Sin, a) if a.len() == 1 && a[0] == three_u => Some(Expr::add(vec![
            Expr::mul(vec![
                Expr::int(3),
                su.clone(),
                Expr::pow(cu.clone(), Expr::int(2)),
            ]),
            neg_expr(Expr::pow(su.clone(), Expr::int(3))),
        ])),
        Expr::Func(FuncKind::Cos, a) if a.len() == 1 && a[0] == three_u => Some(Expr::add(vec![
            Expr::pow(cu.clone(), Expr::int(3)),
            Expr::mul(vec![
                Expr::int(-3),
                Expr::pow(su.clone(), Expr::int(2)),
                cu.clone(),
            ]),
        ])),
        _ => None,
    }))
}

fn try_homog_tan_poly(
    poly_sc: &Expr,
    s_sym: &SymbolId,
    c_sym: &SymbolId,
    base: &AngleLin,
) -> Option<Vec<Family>> {
    let mut terms = Vec::new();
    flatten_add(poly_sc, &mut terms);
    let mut pairs = Vec::new();
    let mut max_tot = 0u32;
    for t in terms {
        let (c, ds, dc) = parse_sc_monomial(&t, s_sym, c_sym)?;
        max_tot = max_tot.max(ds + dc);
        pairs.push((c, ds, dc));
    }
    if !(1..=4).contains(&max_tot)
        || !pairs
            .iter()
            .all(|(_, ds, dc)| (max_tot - (ds + dc)).is_multiple_of(2))
    {
        return None;
    }
    let t_base = BTreeMap::from([(1u32, ms_i64(1))]);
    let one_p_t2 = BTreeMap::from([(0u32, ms_i64(1)), (2u32, ms_i64(1))]);
    let mut acc: MsPoly = BTreeMap::new();
    for (c, ds, dc) in pairs {
        let tp = poly_pow(&t_base, ds, 4)?;
        let lift = poly_pow(&one_p_t2, (max_tot - (ds + dc)) / 2, 4)?;
        let prod = poly_mul(&BTreeMap::from([(0, c)]), &poly_mul(&tp, &lift, 4)?, 4)?;
        acc = poly_add(&acc, &prod)?;
    }
    let mut fams = Vec::new();
    for r in solve_ms_poly(&acc)? {
        fams.extend(lift_trig_value(FuncKind::Tan, &r, base)?);
    }
    if !acc.contains_key(&max_tot) {
        fams.extend(lift_trig_value(FuncKind::Cos, &Expr::int(0), base)?);
    }
    Some(fams)
}

fn parse_sc_monomial(term: &Expr, s: &SymbolId, c: &SymbolId) -> Option<(Ms, u32, u32)> {
    let mut facs = Vec::new();
    flatten_mul(term, &mut facs);
    let (mut coeff, mut ds, mut dc) = (ms_i64(1), 0u32, 0u32);
    for f in facs {
        if !f.free_symbols().contains(s) && !f.free_symbols().contains(c) {
            coeff = ms_mul(&coeff, &ms_from_expr(&f, 0)?)?;
        } else if f == Expr::Symbol(s.clone()) {
            ds += 1;
        } else if f == Expr::Symbol(c.clone()) {
            dc += 1;
        } else if let Expr::Pow(b, e) = f
            && let Expr::Int(n) = e.as_ref()
            && let Some(p) = n.to_i64().filter(|&v| (0..=6).contains(&v))
        {
            if *b == Expr::Symbol(s.clone()) {
                ds += p as u32;
            } else if *b == Expr::Symbol(c.clone()) {
                dc += p as u32;
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    Some((coeff, ds, dc))
}

fn vanishes_on_s_eq_kc(parsed: &[(Ms, u32, u32)], km: &Ms) -> bool {
    let mut by_deg: BTreeMap<u32, Ms> = BTreeMap::new();
    for (coeff, ds, dc) in parsed {
        let mut kp = ms_i64(1);
        for _ in 0..*ds {
            let Some(next) = ms_mul(&kp, km) else {
                return false;
            };
            kp = next;
        }
        let Some(contrib) = ms_mul(coeff, &kp) else {
            return false;
        };
        let tot = ds + dc;
        let cur = by_deg.get(&tot).cloned().unwrap_or_default();
        let Some(next) = ms_add(&cur, &contrib) else {
            return false;
        };
        if next.is_empty() {
            by_deg.remove(&tot);
        } else {
            by_deg.insert(tot, next);
        }
    }
    by_deg.is_empty()
}

fn try_lin_homog_factor(
    poly_sc: &Expr,
    s_sym: &SymbolId,
    c_sym: &SymbolId,
    base: &AngleLin,
    var: &SymbolId,
) -> Option<Vec<Family>> {
    let mut terms = Vec::new();
    flatten_add(poly_sc, &mut terms);
    let parsed: Vec<(Ms, u32, u32)> = terms
        .iter()
        .map(|t| parse_sc_monomial(t, s_sym, c_sym))
        .collect::<Option<_>>()?;
    for k in [-5i64, -4, -3, -2, -1, 1, 2, 3, 4, 5] {
        let km = ms_i64(k);
        if !vanishes_on_s_eq_kc(&parsed, &km) {
            continue;
        }
        let quot = div_sc_by_lin(&parsed, &km, s_sym, c_sym)?;
        let u = build_angle_expr(base, var);
        let q_trig = map_expr(&quot, &mut |e| {
            if e == &Expr::Symbol(s_sym.clone()) {
                Some(Expr::func(FuncKind::Sin, vec![u.clone()]))
            } else if e == &Expr::Symbol(c_sym.clone()) {
                Some(Expr::func(FuncKind::Cos, vec![u.clone()]))
            } else {
                None
            }
        });
        let mut fams = lift_trig_value(FuncKind::Tan, &Expr::int(k), base)?;
        fams.extend(solve_periodic_eq(
            &Expr::rel(RelOp::Eq, q_trig, Expr::int(0)),
            var,
        )?);
        return Some(fams);
    }
    None
}

fn div_sc_by_lin(
    terms: &[(Ms, u32, u32)],
    k: &Ms,
    s_sym: &SymbolId,
    c_sym: &SymbolId,
) -> Option<Expr> {
    let mut by_tot: BTreeMap<u32, BTreeMap<u32, Ms>> = BTreeMap::new();
    for (coeff, ds, dc) in terms {
        let entry = by_tot.entry(ds + dc).or_default();
        let cur = entry.get(ds).cloned().unwrap_or_default();
        entry.insert(*ds, ms_add(&cur, coeff)?);
    }
    let mut out_terms = Vec::new();
    for (tot, mut rem) in by_tot {
        if tot == 0 {
            return None;
        }
        for ds in (1..=tot).rev() {
            let Some(c_hi) = rem.remove(&ds) else {
                continue;
            };
            if c_hi.is_empty() {
                continue;
            }
            let mut facs = vec![ms_to_expr(&c_hi)];
            if ds > 1 {
                facs.push(Expr::pow(
                    Expr::Symbol(s_sym.clone()),
                    Expr::int(i64::from(ds - 1)),
                ));
            }
            if tot > ds {
                facs.push(Expr::pow(
                    Expr::Symbol(c_sym.clone()),
                    Expr::int(i64::from(tot - ds)),
                ));
            }
            out_terms.push(prod_expr(facs));
            let prev = rem.get(&(ds - 1)).cloned().unwrap_or_default();
            let next = ms_add(&prev, &ms_mul(&c_hi, k)?)?;
            if next.is_empty() {
                rem.remove(&(ds - 1));
            } else {
                rem.insert(ds - 1, next);
            }
        }
        if !rem.is_empty() {
            return None;
        }
    }
    Some(sum_expr(out_terms))
}
