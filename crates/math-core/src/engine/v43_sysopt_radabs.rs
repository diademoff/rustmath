//! Radical 2-var nonlinear systems (RA1–RA4): power-rad 2-atom, 3-radical linear
//! dependency, domain-sign radical, zero-product radical, symmetric `Q(sqrt(d))`
//! quadratic, and triangle-inequality segment-circle intersection.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, RuleId, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    Tuple, clean, const_rat, dedup_tuples, diff_expr, exact_cmp, exact_eq, flatten_items, neg_expr,
    poly_coeff_1, poly_const, poly_total_degree, rat_expr, solve_quad_rat, sub_one, tuple_ok,
};

pub(super) struct RadSysAns {
    pub(super) vars: Vec<SymbolId>,
    pub(super) tuples: Vec<Tuple>,
    pub(super) rule: RuleId,
}

pub(super) fn try_solve_rad(input: &Expr) -> Option<RadSysAns> {
    let Expr::System(raw) = input else {
        return None;
    };
    let items = flatten_items(raw);
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return None;
    }
    let syms: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    if syms.len() != 2 {
        return None;
    }
    try_pow_sqrt_2atom(&items, &syms)
        .or_else(|| super::radabs_3sqrt::try_three_sqrt_dep(&items, &syms))
        .or_else(|| super::radabs_dom::try_domain_sign_cbrt(&items, &syms))
        .or_else(|| super::radabs_dom::try_zero_prod_rad(&items, &syms))
        .or_else(|| super::radabs_geom::try_sym_quad_surd(&items, &syms))
        .or_else(|| super::radabs_geom::try_segment_circle(&items, &syms))
}

/// RA1a: `{P1(x^k, sqrt(y)) = 0, P2(x^k, sqrt(y)) = 0}` with total degree <= 2.
fn try_pow_sqrt_2atom(items: &[Expr], syms: &[SymbolId]) -> Option<RadSysAns> {
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&syms[xi], &syms[yi]);
        for k in 1i64..=4 {
            if let Some(ans) = solve_pow_sqrt_pair(items, syms, x, y, k) {
                return Some(ans);
            }
        }
    }
    None
}

fn solve_pow_sqrt_pair(
    items: &[Expr],
    syms: &[SymbolId],
    x: &SymbolId,
    y: &SymbolId,
    k: i64,
) -> Option<RadSysAns> {
    let (u, v) = (SymbolId::new("__ru"), SymbolId::new("__rv"));
    let mut polys = Vec::with_capacity(2);
    for eq in items {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let rw = rw_pow_sqrt(&diff_expr(l, r), x, y, k, &u, &v)?;
        let mp = MultiPoly::from_expr(&rw).ok()??;
        if mp.is_zero() || poly_total_degree(&mp) > 2 {
            return None;
        }
        polys.push(mp);
    }
    if polys.iter().all(|p| poly_total_degree(p) <= 1) && k == 1 {
        return None;
    }
    let uv_sols = solve_2var_deg2_poly(&polys[0], &polys[1], &u, &v)?;
    let mut tuples = Vec::new();
    for (u_val, v_val) in uv_sols {
        if exact_cmp(&v_val, &Expr::int(0)) == Some(Ordering::Less) {
            continue;
        }
        let y_val = clean(&Expr::pow(v_val, Expr::int(2)));
        for x_val in invert_real_pow(&u_val, k) {
            let env = BTreeMap::from([(x.clone(), x_val), (y.clone(), y_val.clone())]);
            if tuple_ok(items, &env) {
                tuples.push(env);
            }
        }
    }
    Some(RadSysAns {
        vars: syms.to_vec(),
        tuples: dedup_tuples(syms, tuples),
        rule: RuleId::new("sys_v43_rad_iso"),
    })
}

fn rw_pow_sqrt(
    e: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    k: i64,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    match e {
        Expr::Symbol(s) if s == y => Some(Expr::pow(Expr::Symbol(v.clone()), Expr::int(2))),
        Expr::Symbol(s) if s == x => (k == 1).then(|| Expr::Symbol(u.clone())),
        Expr::Func(FuncKind::Sqrt, a)
            if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == y) =>
        {
            Some(Expr::Symbol(v.clone()))
        }
        Expr::Pow(b, ex) if matches!(b.as_ref(), Expr::Symbol(s) if s == x) => {
            let p = const_rat(ex).filter(Rat::is_integer)?.numer().to_i64()?;
            if p <= 0 || p % k != 0 {
                return None;
            }
            Some(Expr::pow(Expr::Symbol(u.clone()), Expr::int(p / k)))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| rw_pow_sqrt(c, x, y, k, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| rw_pow_sqrt(c, x, y, k, u, v))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ if e.free_symbols().is_empty() => Some(e.clone()),
        _ => None,
    }
}

fn invert_real_pow(u_val: &Expr, k: i64) -> Vec<Expr> {
    if k == 1 {
        return vec![clean(u_val)];
    }
    if exact_eq(u_val, &Expr::int(0)) {
        return vec![Expr::int(0)];
    }
    let Some(ord) = exact_cmp(u_val, &Expr::int(0)) else {
        return Vec::new();
    };
    if k % 2 == 0 {
        if ord == Ordering::Less {
            return Vec::new();
        }
        let pos = clean(&Expr::func(
            FuncKind::Root,
            vec![Expr::int(k), u_val.clone()],
        ));
        return vec![clean(&neg_expr(pos.clone())), pos];
    }
    if ord == Ordering::Less {
        let pos = clean(&Expr::func(
            FuncKind::Root,
            vec![Expr::int(k), clean(&neg_expr(u_val.clone()))],
        ));
        vec![clean(&neg_expr(pos))]
    } else {
        vec![clean(&Expr::func(
            FuncKind::Root,
            vec![Expr::int(k), u_val.clone()],
        ))]
    }
}

fn solve_2var_deg2_poly(
    p1: &MultiPoly,
    p2: &MultiPoly,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Vec<(Expr, Expr)>> {
    for (lin, quad) in [(p1, p2), (p2, p1)] {
        if poly_total_degree(lin) != 1 {
            continue;
        }
        let (cu, cv, c0) = (
            poly_coeff_1(lin, u, 1),
            poly_coeff_1(lin, v, 1),
            poly_const(lin),
        );
        let (piv, oth, cp, co) = if !cv.is_zero() {
            (v, u, cv, cu)
        } else if !cu.is_zero() {
            (u, v, cu, cv)
        } else {
            return None;
        };
        let a_lin = co.neg_val().checked_div(&cp).ok()?;
        let b_lin = c0.neg_val().checked_div(&cp).ok()?;
        let sub_expr = Expr::add(vec![
            Expr::mul(vec![rat_expr(&a_lin), Expr::Symbol(oth.clone())]),
            rat_expr(&b_lin),
        ]);
        let elim = sub_one(&quad.to_expr(), piv, &sub_expr);
        let up = UniPoly::from_expr(&elim, oth).ok()??;
        if up.is_zero() || up.degree()? > 2 {
            return None;
        }
        let roots = solve_quad_rat(&up.coeff(2), &up.coeff(1), &up.coeff(0))?;
        let mut out = Vec::new();
        for r in roots {
            let p_val = clean(&sub_one(&sub_expr, oth, &r));
            out.push(if piv == v { (r, p_val) } else { (p_val, r) });
        }
        return Some(out);
    }
    None
}
