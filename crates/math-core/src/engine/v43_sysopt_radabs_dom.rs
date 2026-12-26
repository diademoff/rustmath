//! Domain-sign cube-root and zero-product radical 2-var systems (RA1c, RA2).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, RuleId, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::common::{
    clean, const_rat, dedup_tuples, diff_expr, exact_cmp, exact_eq, poly_coeff_1, poly_coeff_2,
    poly_const, poly_total_degree, rat_expr, solve_quad_rat, sub_one, tuple_ok,
};
use super::radabs::RadSysAns;

/// RA1c: `{|-x| - root(3, y+c) = k, (-x*sqrt(-x))^2 - y = m}` (domain forces `-x >= 0`).
pub(super) fn try_domain_sign_cbrt(items: &[Expr], syms: &[SymbolId]) -> Option<RadSysAns> {
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&syms[xi], &syms[yi]);
        for sign in [-1i64, 1] {
            if let Some(ans) = solve_dom_sign_cbrt(items, syms, x, y, sign) {
                return Some(ans);
            }
        }
    }
    None
}

fn solve_dom_sign_cbrt(
    items: &[Expr],
    syms: &[SymbolId],
    x: &SymbolId,
    y: &SymbolId,
    sign: i64,
) -> Option<RadSysAns> {
    if !items.iter().any(|e| has_sqrt_signed(e, x, sign)) {
        return None;
    }
    let t = SymbolId::new("__rt");
    let (y_of_t, (c_arg, c_rest)) = extract_dom_sign_pair(items, x, y, sign, &t)?;
    let lhs = sub_one(&c_arg, y, &y_of_t);
    let rhs = Expr::pow(sub_one(&c_rest, y, &y_of_t), Expr::int(3));
    let up = UniPoly::from_expr(&diff_expr(&lhs, &rhs), &t).ok()??;
    if up.is_zero() || up.degree()? > 4 {
        return None;
    }
    let ext = real_roots(&up).ok()?;
    if ext.unresolved_real {
        return None;
    }
    let mut tuples = Vec::new();
    for (tv, _) in ext.roots {
        if exact_cmp(&tv, &Expr::int(0)) == Some(Ordering::Less) {
            continue;
        }
        let xv = clean(&Expr::mul(vec![Expr::int(sign), tv.clone()]));
        let yv = clean(&sub_one(&y_of_t, &t, &tv));
        let env = BTreeMap::from([(x.clone(), xv), (y.clone(), yv)]);
        if tuple_ok(items, &env) {
            tuples.push(env);
        }
    }
    Some(RadSysAns {
        vars: syms.to_vec(),
        tuples: dedup_tuples(syms, tuples),
        rule: RuleId::new("sys_v43_rad_iso"),
    })
}

fn extract_dom_sign_pair(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    sign: i64,
    t: &SymbolId,
) -> Option<(Expr, (Expr, Expr))> {
    let (mut y_expr, mut cbrt_eq) = (None, None);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let d = rw_dom_sign(&diff_expr(l, r), x, sign, t);
        if let Some((arg, rest)) = isolate_cbrt(&d) {
            cbrt_eq = Some((arg, rest));
        } else if let Ok(Some(mp)) = MultiPoly::from_expr(&d) {
            let cy = poly_coeff_1(&mp, y, 1);
            if !cy.is_zero() && mp.degree_in(y) == 1 {
                let no_y = sub_one(&mp.to_expr(), y, &Expr::int(0));
                let inv = rat_expr(&Rat::one().checked_div(&cy.neg_val()).ok()?);
                y_expr = Some(Expr::mul(vec![inv, no_y]));
            }
        }
    }
    Some((y_expr?, cbrt_eq?))
}

fn has_sqrt_signed(e: &Expr, x: &SymbolId, sign: i64) -> bool {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => UniPoly::from_expr(&a[0], x)
            .ok()
            .flatten()
            .is_some_and(|p| {
                p.degree() == Some(1) && p.coeff(0).is_zero() && p.coeff(1) == Rat::from_i64(sign)
            }),
        _ => e.any_child(|c| has_sqrt_signed(c, x, sign)),
    }
}

fn rw_dom_sign(e: &Expr, x: &SymbolId, sign: i64, t: &SymbolId) -> Expr {
    match e {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            if UniPoly::from_expr(&a[0], x)
                .ok()
                .flatten()
                .is_some_and(|p| {
                    p.degree() == Some(1) && p.coeff(0).is_zero() && p.coeff(1).abs() == Rat::one()
                })
            {
                return Expr::Symbol(t.clone());
            }
            e.clone()
        }
        Expr::Pow(b, ex) if const_rat(ex) == Some(Rat::from_i64(2)) => {
            if is_t_sqrt_t(b, x, sign) {
                return Expr::pow(Expr::Symbol(t.clone()), Expr::int(3));
            }
            Expr::pow(rw_dom_sign(b, x, sign, t), ex.as_ref().clone())
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| rw_dom_sign(c, x, sign, t)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| rw_dom_sign(c, x, sign, t)).collect()),
        Expr::Func(k, xs) => {
            Expr::func(*k, xs.iter().map(|c| rw_dom_sign(c, x, sign, t)).collect())
        }
        _ => e.clone(),
    }
}

fn is_t_sqrt_t(e: &Expr, x: &SymbolId, sign: i64) -> bool {
    let Expr::Mul(xs) = e else {
        return false;
    };
    let (mut sq, mut lin) = (false, Vec::new());
    for item in xs {
        if has_sqrt_signed(item, x, sign) && matches!(item, Expr::Func(FuncKind::Sqrt, _)) {
            sq = true;
        } else {
            lin.push(item.clone());
        }
    }
    sq && !lin.is_empty()
        && UniPoly::from_expr(&Expr::mul(lin), x)
            .ok()
            .flatten()
            .is_some_and(|p| {
                p.degree() == Some(1) && p.coeff(0).is_zero() && p.coeff(1).abs() == Rat::one()
            })
}

fn isolate_cbrt(diff: &Expr) -> Option<(Expr, Expr)> {
    let terms = match diff {
        Expr::Add(xs) => xs.as_slice(),
        _ => std::slice::from_ref(diff),
    };
    let (mut found, mut rest) = (None, Vec::new());
    for term in terms {
        if let Some((coeff, arg)) = match_cbrt_term(term) {
            if found.is_some() {
                return None;
            }
            found = Some((coeff, arg));
        } else {
            rest.push(term.clone());
        }
    }
    let (coeff, arg) = found?;
    let inv = rat_expr(&Rat::one().checked_div(&coeff.neg_val()).ok()?);
    Some((arg, Expr::mul(vec![inv, Expr::add(rest)])))
}

fn match_cbrt_term(e: &Expr) -> Option<(Rat, Expr)> {
    match e {
        Expr::Func(FuncKind::Root, a)
            if a.len() == 2 && const_rat(&a[0]) == Some(Rat::from_i64(3)) =>
        {
            Some((Rat::one(), a[1].clone()))
        }
        Expr::Mul(xs) => {
            let (mut c, mut arg) = (Rat::one(), None);
            for item in xs {
                if let Some(r) = const_rat(item) {
                    c = c.checked_mul(&r).ok()?;
                } else if arg.is_none()
                    && let Expr::Func(FuncKind::Root, a) = item
                    && a.len() == 2
                    && const_rat(&a[0]) == Some(Rat::from_i64(3))
                {
                    arg = Some(a[1].clone());
                } else {
                    return None;
                }
            }
            Some((c, arg?))
        }
        _ => None,
    }
}

/// RA2: `{L(x,y) + c*sqrt(Q(x,y)) = K, F_1 * ... * sqrt(Q(x,y)) = 0}`.
pub(super) fn try_zero_prod_rad(items: &[Expr], syms: &[SymbolId]) -> Option<RadSysAns> {
    let (x, y) = (&syms[0], &syms[1]);
    for (zi, oi) in [(0, 1), (1, 0)] {
        let Some((q_expr, lin_branches)) = parse_zero_prod_factors(&items[zi]) else {
            continue;
        };
        let q_mp = MultiPoly::from_expr(&q_expr).ok()??;
        let mut tuples = Vec::new();
        collect_zero_branch_origin(items, x, y, &q_expr, &lin_branches, &mut tuples);
        collect_zero_rad_ratios(items, oi, x, y, &q_expr, &q_mp, &mut tuples)?;
        return Some(RadSysAns {
            vars: syms.to_vec(),
            tuples: dedup_tuples(syms, tuples),
            rule: RuleId::new("sys_v43_rad_iso"),
        });
    }
    None
}

fn parse_zero_prod_factors(eq: &Expr) -> Option<(Expr, Vec<SymbolId>)> {
    let Expr::Rel(RelOp::Eq, zl, zr) = eq else {
        return None;
    };
    let prod = if exact_eq(zr, &Expr::int(0)) {
        zl.as_ref()
    } else if exact_eq(zl, &Expr::int(0)) {
        zr.as_ref()
    } else {
        return None;
    };
    let Expr::Mul(facs) = prod else {
        return None;
    };
    let (mut rad_q, mut lin_branches) = (None, Vec::new());
    for f in facs {
        match f {
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => rad_q = Some(a[0].clone()),
            Expr::Symbol(s) => lin_branches.push(s.clone()),
            Expr::Pow(b, _) => {
                let Expr::Symbol(s) = b.as_ref() else {
                    return None;
                };
                lin_branches.push(s.clone());
            }
            _ => return None,
        }
    }
    Some((rad_q?, lin_branches))
}

fn collect_zero_branch_origin(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    q_expr: &Expr,
    lin_branches: &[SymbolId],
    tuples: &mut Vec<BTreeMap<SymbolId, Expr>>,
) {
    for zv in lin_branches {
        let oth = if zv == x { y } else { x };
        let sub_q = sub_one(q_expr, zv, &Expr::int(0));
        if let Ok(Some(qp)) = UniPoly::from_expr(&sub_q, oth)
            && qp.degree() == Some(2)
            && qp.coeff(1).is_zero()
            && qp.coeff(0).is_zero()
            && qp.coeff(2).is_negative()
        {
            let env = BTreeMap::from([(zv.clone(), Expr::int(0)), (oth.clone(), Expr::int(0))]);
            if tuple_ok(items, &env) {
                tuples.push(env);
            }
        }
    }
}

fn collect_zero_rad_ratios(
    items: &[Expr],
    oi: usize,
    x: &SymbolId,
    y: &SymbolId,
    q_expr: &Expr,
    q_mp: &MultiPoly,
    tuples: &mut Vec<BTreeMap<SymbolId, Expr>>,
) -> Option<()> {
    let (qa, qb, qc) = (
        poly_coeff_1(q_mp, x, 2),
        poly_coeff_2(q_mp, x, y),
        poly_coeff_1(q_mp, y, 2),
    );
    if poly_total_degree(q_mp) != 2 || !poly_const(q_mp).is_zero() || qa.is_zero() {
        return Some(());
    }
    let ratios = solve_quad_rat(&qa, &qb, &qc)?;
    let Expr::Rel(RelOp::Eq, ol, or) = &items[oi] else {
        return Some(());
    };
    let o_zero_rad = replace_exact_sqrt(&diff_expr(ol, or), q_expr, &Expr::int(0));
    for r in ratios {
        let x_sub = Expr::mul(vec![r.clone(), Expr::Symbol(y.clone())]);
        let eq_y = sub_one(&o_zero_rad, x, &x_sub);
        if let Ok(Some(up)) = UniPoly::from_expr(&eq_y, y)
            && !up.is_zero()
            && up.degree().unwrap_or(9) <= 2
        {
            for yv in solve_quad_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))? {
                let xv = clean(&Expr::mul(vec![r.clone(), yv.clone()]));
                let env = BTreeMap::from([(x.clone(), xv), (y.clone(), yv)]);
                if tuple_ok(items, &env) {
                    tuples.push(env);
                }
            }
        }
    }
    Some(())
}

fn replace_exact_sqrt(e: &Expr, target_rad: &Expr, repl: &Expr) -> Expr {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && &a[0] == target_rad => repl.clone(),
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|c| replace_exact_sqrt(c, target_rad, repl))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|c| replace_exact_sqrt(c, target_rad, repl))
                .collect(),
        ),
        _ => e.clone(),
    }
}
