//! Independent TCB verifier for variable-base log systems (LE2d: `[82]`, `[99]`, `[170]`, `[225]`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    VTuple, v_cmp, v_const_rat, v_diff, v_poly_c1, v_poly_c2, v_poly_const, v_quad_roots_rat,
    v_rat_expr, v_sub_one, v_tuple_satisfies, v_tuples_match,
};
use super::logexp_comp_v::v_push;
use super::logexp_v::v_prime_pow;

pub(super) fn check_varbase_log_complete(
    items: &[Expr],
    vars: &[SymbolId],
    tuples: &[VTuple],
) -> bool {
    check_sqrt_vbase_v(items, vars, tuples)
        || check_recip_sq_vbase_v(items, vars, tuples)
        || check_prod_vbase_v(items, vars, tuples)
        || super::logexp_comp2_v::check_pow_div_log_v(items, vars, tuples)
}

/// `[82]`: `{sqrt(k + log_x(1-y)) = log_x(x*(1-y)), x*y = c}`.
fn check_sqrt_vbase_v(items: &[Expr], vars: &[SymbolId], tuples: &[VTuple]) -> bool {
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&vars[xi], &vars[yi]);
        for (si, pi) in [(0, 1), (1, 0)] {
            let (Expr::Rel(RelOp::Eq, sl, sr), Expr::Rel(RelOp::Eq, pl, pr)) =
                (&items[si], &items[pi])
            else {
                continue;
            };
            let Ok(Some(pmp)) = MultiPoly::from_expr(&v_diff(pl, pr)) else {
                continue;
            };
            if v_poly_c2(&pmp, x, y).is_zero() || pmp.terms().len() != 2 {
                continue;
            }
            let Ok(c_prod) = v_poly_const(&pmp)
                .neg_val()
                .checked_div(&v_poly_c2(&pmp, x, y))
            else {
                continue;
            };
            let Some((k_c, arg_y)) = v_parse_sqrt_log_eq(sl, sr, x) else {
                continue;
            };
            let Some(ts) = v_quad_roots_rat(
                &Rat::one(),
                &Rat::one(),
                &Rat::one().checked_sub(&k_c).unwrap_or_else(|_| Rat::zero()),
            ) else {
                continue;
            };
            let expected = v_expand_sqrt_vbase_ts(items, x, y, &arg_y, &c_prod, ts);
            return v_tuples_match(vars, tuples, &expected);
        }
    }
    false
}

fn v_expand_sqrt_vbase_ts(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    arg_y: &Expr,
    c_prod: &Rat,
    ts: Vec<Expr>,
) -> Vec<VTuple> {
    let mut expected = Vec::new();
    for tv in ts {
        if v_cmp(&tv, &Expr::int(-1)) == Some(Ordering::Less) {
            continue;
        }
        let Some(ti) = v_const_rat(&tv)
            .filter(Rat::is_integer)
            .and_then(|r| r.numer().to_i64())
            .filter(|t| (0..=2).contains(t))
        else {
            continue;
        };
        let eq_y = v_diff(arg_y, &Expr::pow(Expr::Symbol(x.clone()), Expr::int(ti)));
        let Some(y_of_x) = MultiPoly::from_expr(&eq_y)
            .ok()
            .flatten()
            .and_then(|ymp| v_solve_y_from_lin(&ymp, y))
        else {
            continue;
        };
        let eq_x = v_diff(
            &Expr::mul(vec![Expr::Symbol(x.clone()), y_of_x.clone()]),
            &v_rat_expr(c_prod),
        );
        let Ok(Some(up)) = UniPoly::from_expr(&eq_x, x) else {
            continue;
        };
        if up.is_zero() || up.degree().unwrap_or(9) > 2 {
            continue;
        }
        for xv in v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0)).unwrap_or_default() {
            let env = BTreeMap::from([
                (x.clone(), xv.clone()),
                (y.clone(), v_sub_one(&y_of_x, x, &xv)),
            ]);
            if v_tuple_satisfies(items, &env) {
                v_push(&mut expected, env);
            }
        }
    }
    expected
}

fn v_solve_y_from_lin(mp: &MultiPoly, y: &SymbolId) -> Option<Expr> {
    let cy = v_poly_c1(mp, y, 1);
    if cy.is_zero() {
        return None;
    }
    let inv = cy.neg_val().checked_recip().ok()?;
    Some(Expr::mul(vec![
        v_rat_expr(&inv),
        v_sub_one(&mp.to_expr(), y, &Expr::int(0)),
    ]))
}

fn v_parse_sqrt_log_eq(l: &Expr, r: &Expr, x: &SymbolId) -> Option<(Rat, Expr)> {
    for (sq_e, lg_e) in [(l, r), (r, l)] {
        let Expr::Func(FuncKind::Sqrt, sa) = sq_e else {
            continue;
        };
        if sa.len() != 1 {
            continue;
        };
        let Expr::Add(ts) = &sa[0] else { continue };
        if ts.len() != 2 {
            continue;
        };
        let (mut k_c, mut arg_y) = (None, None);
        for t in ts {
            if let Some(rv) = v_const_rat(t) {
                k_c = Some(rv);
            } else if let Expr::Func(FuncKind::Log, la) = t
                && la.len() == 2
                && matches!(&la[1], Expr::Symbol(s) if s == x)
            {
                arg_y = Some(la[0].clone());
            }
        }
        let (k, ay) = (k_c?, arg_y?);
        let Expr::Func(FuncKind::Log, ra) = lg_e else {
            continue;
        };
        if ra.len() == 2 && matches!(&ra[1], Expr::Symbol(s) if s == x) {
            let want = Expr::mul(vec![Expr::Symbol(x.clone()), ay.clone()]);
            if MultiPoly::from_expr(&v_diff(&ra[0], &want))
                .ok()
                .flatten()
                .is_some_and(|p| p.is_zero())
            {
                return Some((k, ay));
            }
        }
    }
    None
}

/// `[99]`: `{log_{b1}(b2^2) + log_{b2}(b1^2) = 4, log_{b1}(A1) + log_{b2}(A2) = c}`.
fn check_recip_sq_vbase_v(items: &[Expr], vars: &[SymbolId], tuples: &[VTuple]) -> bool {
    let (vx, vy) = (&vars[0], &vars[1]);
    for (ei, oi) in [(0, 1), (1, 0)] {
        let (Expr::Rel(RelOp::Eq, el, er), Expr::Rel(RelOp::Eq, ol, or)) = (&items[ei], &items[oi])
        else {
            continue;
        };
        let Some((b1, b2)) = v_match_recip_sq_log(el, er) else {
            continue;
        };
        let Ok(Some(lmp)) = MultiPoly::from_expr(&v_diff(&b1, &b2)) else {
            continue;
        };
        if super::common::v_poly_total_deg(&lmp) != 1 {
            continue;
        }
        let Some(y_of_x) = v_solve_y_from_lin(&lmp, vy) else {
            continue;
        };
        let Some((a1, a2, rhs_c)) = v_match_sum_two_logs(ol, or, &b1, &b2) else {
            continue;
        };
        let Some(k_int) = rhs_c
            .is_integer()
            .then(|| rhs_c.numer().to_i64())
            .flatten()
            .filter(|k| (1..=3).contains(k))
        else {
            continue;
        };
        let prod_eq = v_diff(
            &v_sub_one(&Expr::mul(vec![a1, a2]), vy, &y_of_x),
            &Expr::pow(v_sub_one(&b1, vy, &y_of_x), Expr::int(k_int)),
        );
        let Ok(Some(up)) = UniPoly::from_expr(&prod_eq, vx) else {
            continue;
        };
        if up.is_zero() || up.degree().unwrap_or(9) > 2 {
            continue;
        }
        let mut expected = Vec::new();
        for xv in v_quad_roots_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0)).unwrap_or_default() {
            let env = BTreeMap::from([
                (vx.clone(), xv.clone()),
                (vy.clone(), v_sub_one(&y_of_x, vx, &xv)),
            ]);
            if v_tuple_satisfies(items, &env) {
                v_push(&mut expected, env);
            }
        }
        return v_tuples_match(vars, tuples, &expected);
    }
    false
}

fn v_match_recip_sq_log(l: &Expr, r: &Expr) -> Option<(Expr, Expr)> {
    for (se, ce) in [(l, r), (r, l)] {
        if v_const_rat(ce) != Some(Rat::from_i64(4)) {
            continue;
        }
        let Expr::Add(ts) = se else { continue };
        if ts.len() != 2 {
            continue;
        }
        let (Expr::Func(FuncKind::Log, a1), Expr::Func(FuncKind::Log, a2)) = (&ts[0], &ts[1])
        else {
            continue;
        };
        if a1.len() != 2 || a2.len() != 2 {
            continue;
        }
        let sq1 = Expr::pow(a1[1].clone(), Expr::int(2));
        let sq2 = Expr::pow(a2[1].clone(), Expr::int(2));
        let ok1 = MultiPoly::from_expr(&v_diff(&a1[0], &sq2))
            .ok()
            .flatten()
            .is_some_and(|p| p.is_zero());
        let ok2 = MultiPoly::from_expr(&v_diff(&a2[0], &sq1))
            .ok()
            .flatten()
            .is_some_and(|p| p.is_zero());
        if ok1 && ok2 {
            return Some((a1[1].clone(), a2[1].clone()));
        }
    }
    None
}

fn v_match_sum_two_logs(l: &Expr, r: &Expr, b1: &Expr, b2: &Expr) -> Option<(Expr, Expr, Rat)> {
    for (se, ce) in [(l, r), (r, l)] {
        let Some(cv) = v_const_rat(ce) else { continue };
        let Expr::Add(ts) = se else { continue };
        if ts.len() != 2 {
            continue;
        }
        let (Expr::Func(FuncKind::Log, a1), Expr::Func(FuncKind::Log, a2)) = (&ts[0], &ts[1])
        else {
            continue;
        };
        if a1.len() != 2 || a2.len() != 2 {
            continue;
        }
        if (&a1[1] == b1 && &a2[1] == b2) || (&a1[1] == b2 && &a2[1] == b1) {
            return Some((a1[0].clone(), a2[0].clone(), cv));
        }
    }
    None
}

/// `[170]`: `{log_b(x*y) * log_{c*x}(y) = K, lin(x, y) = 0}` via `(L_y - K)*(L_y + L_x + m) = 0`.
fn check_prod_vbase_v(items: &[Expr], vars: &[SymbolId], tuples: &[VTuple]) -> bool {
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&vars[xi], &vars[yi]);
        for (li, qi) in [(0, 1), (1, 0)] {
            let (Expr::Rel(RelOp::Eq, ll, lr), Expr::Rel(RelOp::Eq, ql, qr)) =
                (&items[li], &items[qi])
            else {
                continue;
            };
            let Ok(Some(lmp)) = MultiPoly::from_expr(&v_diff(ll, lr)) else {
                continue;
            };
            if super::common::v_poly_total_deg(&lmp) != 1 {
                continue;
            }
            let Some((base, log_c, k_val)) = v_match_prod_vbase(ql, qr, x, y) else {
                continue;
            };
            if k_val != log_c {
                continue;
            }
            let expected = v_expand_prod_vbase_branches(items, x, y, &lmp, &base, k_val);
            return v_tuples_match(vars, tuples, &expected);
        }
    }
    false
}

fn v_expand_prod_vbase_branches(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    lmp: &MultiPoly,
    base: &Rat,
    k_val: i64,
) -> Vec<VTuple> {
    let mut expected = Vec::new();
    let y_b1 = Expr::pow(v_rat_expr(base), Expr::int(k_val));
    if let Ok(Some(u1)) = UniPoly::from_expr(&v_sub_one(&lmp.to_expr(), y, &y_b1), x)
        && u1.degree() == Some(1)
    {
        for xv in v_quad_roots_rat(&Rat::zero(), &u1.coeff(1), &u1.coeff(0)).unwrap_or_default() {
            let env = BTreeMap::from([(x.clone(), xv), (y.clone(), y_b1.clone())]);
            if v_tuple_satisfies(items, &env) {
                v_push(&mut expected, env);
            }
        }
    }
    if let Some(y_of_x) = v_solve_y_from_lin(lmp, y) {
        let eq_x2 = v_diff(
            &Expr::mul(vec![Expr::Symbol(x.clone()), y_of_x.clone()]),
            &Expr::pow(v_rat_expr(base), Expr::int(-k_val)),
        );
        if let Ok(Some(u2)) = UniPoly::from_expr(&eq_x2, x)
            && !u2.is_zero()
            && u2.degree().unwrap_or(9) <= 2
        {
            for xv in v_quad_roots_rat(&u2.coeff(2), &u2.coeff(1), &u2.coeff(0)).unwrap_or_default()
            {
                let env = BTreeMap::from([
                    (x.clone(), xv.clone()),
                    (y.clone(), v_sub_one(&y_of_x, x, &xv)),
                ]);
                if v_tuple_satisfies(items, &env) {
                    v_push(&mut expected, env);
                }
            }
        }
    }
    expected
}

fn v_match_prod_vbase(l: &Expr, r: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, i64, i64)> {
    for (pe, ke) in [(l, r), (r, l)] {
        let k_val = v_const_rat(ke).filter(Rat::is_integer)?.numer().to_i64()?;
        let Expr::Mul(fs) = pe else { continue };
        if fs.len() != 2 {
            continue;
        }
        for (i, j) in [(0, 1), (1, 0)] {
            let (Expr::Func(FuncKind::Log, a1), Expr::Func(FuncKind::Log, a2)) = (&fs[i], &fs[j])
            else {
                continue;
            };
            if a1.len() != 2 || a2.len() != 2 {
                continue;
            }
            let Some(base) = v_const_rat(&a1[1]) else {
                continue;
            };
            let xy = Expr::mul(vec![Expr::Symbol(x.clone()), Expr::Symbol(y.clone())]);
            if !MultiPoly::from_expr(&v_diff(&a1[0], &xy))
                .ok()
                .flatten()
                .is_some_and(|p| p.is_zero())
            {
                continue;
            }
            if !matches!(&a2[0], Expr::Symbol(s) if s == y) {
                continue;
            }
            let Ok(Some(bx)) = UniPoly::from_expr(&a2[1], x) else {
                continue;
            };
            if bx.degree() != Some(1) || !bx.coeff(0).is_zero() {
                continue;
            }
            let (pb, pk) = v_prime_pow(&bx.coeff(1))?;
            if pb == base {
                return Some((base, pk, k_val));
            }
        }
    }
    None
}
