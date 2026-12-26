//! Homogeneous multi-base inequality verification for `ineq_exp_v43_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use super::super::exp_subst_eval::{eval_const_exp_rat, flatten_scaled, vec_ratio};
use super::super::ineq_exp_subst_parse::{PrimeVec, parse_term};
use super::super::ineq_varbase_verify::assemble_intervals;
use super::super::ineq_verify::holds;
use super::super::interval_scan::{cell_samples, roots_of, sorted_critical};
use super::super::rational_eval;
use super::{FactoredModel, ReqGuards, cert_roots, factored, int_exp, rat, root_mult};
use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

struct Subst {
    deg: u32,
    nonneg_y: bool,
    is_sqrt: bool,
    u_num: UniPoly,
    u_den: UniPoly,
    guards: ReqGuards,
}

fn parse_rad6(expr: &Expr, var: &SymbolId) -> Option<(Rat, usize)> {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        return Some((r, 0));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some((Rat::one(), 6)),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0] == Expr::Symbol(var.clone()) => {
            Some((Rat::one(), 3))
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 && a[1] == Expr::Symbol(var.clone()) => {
            match int_exp(&a[0])? {
                2 => Some((Rat::one(), 3)),
                3 => Some((Rat::one(), 2)),
                6 => Some((Rat::one(), 1)),
                _ => None,
            }
        }
        Expr::Pow(b, e) if **b == Expr::Symbol(var.clone()) => eval_const_exp_rat(e, 0)?
            .checked_mul(&Rat::from_i64(6))
            .ok()
            .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
            .and_then(|d| usize::try_from(d).ok().filter(|&k| k <= 6))
            .map(|k| (Rat::one(), k)),
        Expr::Mul(xs) => xs.iter().try_fold((Rat::one(), 0usize), |(c, d), x| {
            let (xc, xd) = parse_rad6(x, var)?;
            if d + xd <= 6 {
                Some((c.checked_mul(&xc).ok()?, d + xd))
            } else {
                None
            }
        }),
        _ => None,
    }
}

fn extract_rad6_subst(u: &Expr, var: &SymbolId) -> Option<Subst> {
    let (mut raw, mut c6): (_, [Rat; 7]) = (Vec::new(), core::array::from_fn(|_| Rat::zero()));
    flatten_scaled(u, &Rat::one(), &mut raw)?;
    for (s, t) in raw {
        let (c, d) = parse_rad6(&t, var)?;
        c6[d] = c6[d].checked_add(&c.checked_mul(&s).ok()?).ok()?;
    }
    if !c6[1..].iter().any(|c| !c.is_zero()) {
        return None;
    }
    let step = [6, 3, 2, 1]
        .into_iter()
        .find(|&st| {
            c6.iter()
                .enumerate()
                .all(|(i, c)| c.is_zero() || i % st == 0)
        })
        .unwrap_or(1);
    let (deg, nonneg_y) = ((6 / step) as u32, (6 / step) % 2 == 0);
    let nonneg = if nonneg_y {
        vec![Expr::Symbol(var.clone())]
    } else {
        Vec::new()
    };
    Some(Subst {
        deg,
        nonneg_y,
        is_sqrt: false,
        u_num: UniPoly::from_coeffs((0..=6 / step).map(|i| c6[i * step].clone()).collect()).ok()?,
        u_den: UniPoly::one(),
        guards: ReqGuards {
            neq: Vec::new(),
            nonneg,
        },
    })
}

fn extract_subst(u: &Expr, var: &SymbolId) -> Option<Subst> {
    if let Expr::Func(FuncKind::Sqrt, a) = u
        && a.len() == 1
        && a[0] != Expr::Symbol(var.clone())
        && let Some((n, d)) = rational_eval::univariate_fraction(&a[0], &Expr::int(0), var)
        && d.degree().unwrap_or(0) == 0
    {
        let neg = Rat::from_i64(-1);
        let (u_num, u_den) = if d.leading_coeff()?.is_negative() {
            (n.checked_scale(&neg).ok()?, d.checked_scale(&neg).ok()?)
        } else {
            (n, d)
        };
        return Some(Subst {
            deg: 1,
            nonneg_y: false,
            is_sqrt: true,
            u_num,
            u_den,
            guards: ReqGuards {
                neq: Vec::new(),
                nonneg: vec![a[0].clone()],
            },
        });
    }
    if let Some((u_num, u_den)) = rational_eval::univariate_fraction(u, &Expr::int(0), var) {
        let neq = if u_den.degree().unwrap_or(0) >= 1 {
            vec![u_den.to_expr(var)]
        } else {
            Vec::new()
        };
        return Some(Subst {
            deg: 1,
            nonneg_y: false,
            is_sqrt: false,
            u_num,
            u_den,
            guards: ReqGuards {
                neq,
                nonneg: Vec::new(),
            },
        });
    }
    extract_rad6_subst(u, var)
}

fn certified_min_nonneg(poly: &UniPoly) -> Option<Rat> {
    if poly.leading_coeff().is_none_or(|c| !c.is_positive()) || poly.degree().unwrap_or(0) > 3 {
        return None;
    }
    let mut min_v = poly.eval_rat(&Rat::zero()).ok()?;
    for c in roots_of(&poly.derivative().ok()?)? {
        if c.sign_real().ok() == Some(Ordering::Greater) && c.b().is_zero() {
            min_v = min_v.min(poly.eval_rat(c.a()).ok()?);
        }
    }
    let shifted = poly.checked_sub(&UniPoly::constant(min_v.clone())).ok()?;
    let mut crit = cert_roots(&shifted, 2)?;
    crit.push(QuadSurd::from_rat(&Rat::zero()));
    cell_samples(&sorted_critical(crit)?)?
        .iter()
        .filter(|s| s.sign_real().ok() != Some(Ordering::Less))
        .all(|s| shifted.eval_surd(s).ok().and_then(|v| v.sign_real().ok()) != Some(Ordering::Less))
        .then_some(min_v)
}

fn collect_homog_factors(
    poly_t: &UniPoly,
    unit: &PrimeVec,
    sub: &Subst,
    base_rat: &Rat,
    q: i32,
) -> Option<Vec<(UniPoly, usize)>> {
    let min_u = if sub.nonneg_y && sub.u_den.degree().unwrap_or(0) == 0 {
        certified_min_nonneg(&sub.u_num)
    } else if sub.is_sqrt {
        Some(Rat::zero())
    } else {
        None
    };
    let (mut factors, mut odd_den) = (Vec::new(), 0usize);
    for r in cert_roots(poly_t, 1)? {
        let m = root_mult(poly_t, &r)?;
        if let Some(k) = rat::surd_pv(&r).and_then(|pv| vec_ratio(&pv, unit)) {
            let v = if sub.is_sqrt {
                if k.is_negative() {
                    continue;
                } else {
                    k.checked_mul(&k).ok()?
                }
            } else {
                k
            };
            factors.push((
                sub.u_num
                    .checked_sub(&sub.u_den.checked_scale(&v).ok()?)
                    .ok()?,
                m,
            ));
            if !sub.is_sqrt && sub.u_den.degree().unwrap_or(0) >= 1 && m % 2 == 1 {
                odd_den += 1;
            }
        } else if let Some(ref mu) = min_u
            && r.b().is_zero()
            && let Ok(rq) = r.a().checked_pow(q)
            && rat::cmp_log_rat(&rq, base_rat, mu) == Some(Ordering::Less)
        {
            continue;
        } else {
            return None;
        }
    }
    if odd_den % 2 == 1 {
        factors.push((sub.u_den.clone(), 1));
    }
    Some(factors)
}

fn eval_homog_y(
    op: RelOp,
    lead_neg: bool,
    sub: &Subst,
    factors: &[(UniPoly, usize)],
) -> Option<Vec<Interval>> {
    let mut crit = if sub.nonneg_y {
        vec![QuadSurd::from_rat(&Rat::zero())]
    } else {
        Vec::new()
    };
    for (f, _) in factors {
        crit.extend(cert_roots(f, if sub.nonneg_y { 2 } else { 0 })?);
    }
    if sub.is_sqrt {
        crit.extend(cert_roots(&sub.u_num, 0)?);
    }
    if sub.u_den.degree().unwrap_or(0) >= 1 {
        crit.extend(cert_roots(&sub.u_den, 0)?);
    }
    let crit = sorted_critical(crit)?;
    let check = |y: &QuadSurd| -> Option<bool> {
        if (sub.nonneg_y && y.sign_real().ok()? == Ordering::Less)
            || (sub.is_sqrt && sub.u_num.eval_surd(y).ok()?.sign_real().ok()? == Ordering::Less)
            || sub.u_den.eval_surd(y).ok()?.is_zero()
        {
            return Some(false);
        }
        let mut s = if lead_neg {
            Ordering::Less
        } else {
            Ordering::Greater
        };
        for (f, m) in factors {
            match f.eval_surd(y).ok()?.sign_real().ok()? {
                Ordering::Equal => return Some(holds(op, Ordering::Equal)),
                Ordering::Less if m % 2 == 1 => s = s.reverse(),
                _ => {}
            }
        }
        Some(holds(op, s))
    };
    let (cell_ok, pt_ok) = (
        cell_samples(&crit)?
            .iter()
            .map(check)
            .collect::<Option<Vec<_>>>()?,
        crit.iter().map(check).collect::<Option<Vec<_>>>()?,
    );
    let crit_x: Vec<QuadSurd> = crit
        .iter()
        .map(|y| y.checked_pow(sub.deg).ok())
        .collect::<Option<_>>()?;
    assemble_intervals(&crit_x, &cell_ok, &pt_ok)
}

pub(super) fn expected_homog(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Vec<Interval>, ReqGuards)> {
    let (mut raw, mut shared_u, mut map): (_, Option<Expr>, BTreeMap<PrimeVec, Rat>) =
        (Vec::new(), None, BTreeMap::new());
    flatten_scaled(left, &Rat::one(), &mut raw)?;
    flatten_scaled(right, &Rat::from_i64(-1), &mut raw)?;
    for (s, t) in raw {
        if matches!(t, Expr::Int(ref v) if v.is_zero()) {
            continue;
        }
        let (c, pv) = parse_term(&t, &s, var, &mut shared_u)?;
        let e = map.entry(pv).or_insert_with(Rat::zero);
        *e = e.checked_add(&c).ok()?;
    }
    map.retain(|_, v| !v.is_zero());
    let u = shared_u.filter(|_| map.len() >= 2)?;
    let (unit, poly_t) = rat::prime_terms_to_poly(map.into_iter().collect(), 4)?;
    if matches!(&u, Expr::Symbol(s) if s == var) {
        return factored::expected_factored_ivs(FactoredModel {
            op,
            p_num: UniPoly::one(),
            p_den: UniPoly::one(),
            p_poles: Vec::new(),
            e_num: poly_t,
            e_den: UniPoly::one(),
            e_poles: Vec::new(),
            unit,
            shift: Rat::zero(),
            guards: ReqGuards {
                neq: Vec::new(),
                nonneg: Vec::new(),
            },
        });
    }
    let ((base_rat, q), sub) = (rat::unit_base_scale(&unit)?, extract_subst(&u, var)?);
    let factors = collect_homog_factors(&poly_t, &unit, &sub, &base_rat, q)?;
    let lead_neg = poly_t.leading_coeff().is_some_and(Rat::is_negative);
    Some((eval_homog_y(op, lead_neg, &sub, &factors)?, sub.guards))
}
