//! Independent TCB verifier for LE4a (abs-exp squeeze `[16, 111]`) and
//! LE4b (perfect-square exp+ineq bound `[72, 151]`, zero hardcoding).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::sturm;
use super::common::{
    VTuple, v_const_eq, v_const_rat, v_diff, v_eval_rel, v_poly_c1, v_rat_expr, v_tuple_satisfies,
    v_tuples_match, v_verify_unipoly_roots,
};
use super::logexp_v::v_prime_pow;

/// Rigorous LE4a (`[16, 111]`): `a^(|P(x)| - log_a(b)) = b^(L(y))` + convex ineq forcing `y = y0`.
pub(super) fn check_exp_abs_squeeze_complete(
    items: &[Expr],
    vars: &[SymbolId],
    tuples: &[VTuple],
) -> bool {
    if items.len() != 2 {
        return false;
    }
    let (eq, ineq) = match (&items[0], &items[1]) {
        (Expr::Rel(RelOp::Eq, _, _), Expr::Rel(RelOp::Le | RelOp::Ge, _, _)) => {
            (&items[0], &items[1])
        }
        (Expr::Rel(RelOp::Le | RelOp::Ge, _, _), Expr::Rel(RelOp::Eq, _, _)) => {
            (&items[1], &items[0])
        }
        _ => return false,
    };
    let isyms = ineq.free_symbols();
    let (1, Some(vy)) = (isyms.len(), isyms.into_iter().next()) else {
        return false;
    };
    let Some(vx) = vars.iter().find(|v| *v != &vy) else {
        return false;
    };
    let Some((pp, y0, dir)) = parse_squeeze_eq_v(eq, vx, &vy) else {
        return false;
    };
    if !tuples
        .iter()
        .all(|t| t.get(&vy).is_some_and(|v| v_const_eq(v, &v_rat_expr(&y0))))
    {
        return false;
    }
    let Ok(delta) = Rat::new(Int::from_i64(dir), Int::from_i64(10)) else {
        return false;
    };
    let Ok(yp) = y0.checked_add(&delta) else {
        return false;
    };
    if v_eval_rel(ineq, &BTreeMap::from([(vy, v_rat_expr(&yp))])) != Some(false) {
        return false;
    }
    let xs: Vec<Expr> = tuples.iter().filter_map(|t| t.get(vx).cloned()).collect();
    v_verify_unipoly_roots(&pp, vx, &xs)
}

fn parse_squeeze_eq_v(eq: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<(UniPoly, Rat, i64)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (Expr::Pow(ba, ea), Expr::Pow(bb, eb)) = (l.as_ref(), r.as_ref()) else {
        return None;
    };
    let (a, b) = (v_const_rat(ba)?, v_const_rat(bb)?);
    if a <= Rat::one() || b <= Rat::one() {
        return None;
    }
    let yl = UniPoly::from_expr(eb, vy).ok()??;
    if yl.degree() != Some(1) {
        return None;
    }
    let yp1 = yl.checked_add(&UniPoly::one()).ok()?;
    let y0 = yp1.coeff(0).neg_val().checked_div(&yp1.coeff(1)).ok()?;
    let dir = if yp1.coeff(1).is_positive() { 1 } else { -1 };
    let Expr::Add(ts) = ea.as_ref() else {
        return None;
    };
    let inner_p = ts.iter().find_map(|t| match t {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => Some(&a[0]),
        _ => None,
    })?;
    Some((UniPoly::from_expr(inner_p, vx).ok()??, y0, dir))
}

/// Rigorous LE4b (`[72, 151]`): algebraic perfect-square bound on `u = b^x > 0` and `y`.
pub(super) fn check_exp_sq_bound_complete(
    items: &[Expr],
    vars: &[SymbolId],
    tuples: &[VTuple],
) -> bool {
    if items.len() != 2 {
        return false;
    }
    let (eq, ineq) = match (&items[0], &items[1]) {
        (Expr::Rel(RelOp::Eq, _, _), Expr::Rel(RelOp::Le | RelOp::Ge, _, _)) => {
            (&items[0], &items[1])
        }
        (Expr::Rel(RelOp::Le | RelOp::Ge, _, _), Expr::Rel(RelOp::Eq, _, _)) => {
            (&items[1], &items[0])
        }
        _ => return false,
    };
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&vars[xi], &vars[yi]);
        for base_i in [2i64, 3, 5, 7, 10] {
            let base = Rat::from_i64(base_i);
            if check_sq_elim_u(items, eq, ineq, vars, x, y, &base, tuples)
                || check_sq_quad_u(items, eq, ineq, vars, x, y, &base, tuples)
            {
                return true;
            }
        }
    }
    false
}

/// Case A (`[72]`): Eq is `c1*u = P(y)`, Ineq is `c2*u <= Q(y)` => `c2*P(y) - c1*Q(y) <= 0`
/// is a positive-leading quadratic with discriminant 0 -> unique `(x0, y0)`.
#[allow(clippy::too_many_arguments)]
fn check_sq_elim_u(
    items: &[Expr],
    eq: &Expr,
    ineq: &Expr,
    vars: &[SymbolId],
    x: &SymbolId,
    y: &SymbolId,
    base: &Rat,
    tuples: &[VTuple],
) -> bool {
    let Some((qy, u_of_y)) = v_elim_u_to_quad_y(eq, ineq, x, y, base) else {
        return false;
    };
    if qy.degree() != Some(2) || !qy.coeff(2).is_positive() {
        return false;
    }
    let Ok(disc) = qy.coeff(1).checked_mul(&qy.coeff(1)).and_then(|b2| {
        Rat::from_i64(4)
            .checked_mul(&qy.coeff(2))
            .and_then(|fa| fa.checked_mul(&qy.coeff(0)))
            .and_then(|f| b2.checked_sub(&f))
    }) else {
        return false;
    };
    if !disc.is_zero() {
        return false;
    }
    let Ok(y0) = qy.coeff(1).neg_val().checked_div(
        &qy.coeff(2)
            .checked_mul(&Rat::from_i64(2))
            .unwrap_or_else(|_| Rat::one()),
    ) else {
        return false;
    };
    let Ok(Some(uy_p)) = UniPoly::from_expr(&u_of_y.to_expr(), y) else {
        return false;
    };
    let Some(x0) = uy_p.eval_rat(&y0).ok().and_then(|u0| v_rat_log(&u0, base)) else {
        return false;
    };
    let env = BTreeMap::from([(x.clone(), v_rat_expr(&x0)), (y.clone(), v_rat_expr(&y0))]);
    let exp = if v_tuple_satisfies(items, &env) {
        vec![env]
    } else {
        Vec::new()
    };
    v_tuples_match(vars, tuples, &exp)
}

fn v_elim_u_to_quad_y(
    eq: &Expr,
    ineq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    base: &Rat,
) -> Option<(UniPoly, MultiPoly)> {
    let (Expr::Rel(RelOp::Eq, el, er), Expr::Rel(iop, il, ir)) = (eq, ineq) else {
        return None;
    };
    let u = SymbolId::new("__vu");
    let emp = MultiPoly::from_expr(&v_rw_exp_u(&v_diff(el, er), x, base, &u)?).ok()??;
    let imp = MultiPoly::from_expr(&v_rw_exp_u(&v_diff(il, ir), x, base, &u)?).ok()??;
    if emp.degree_in(&u) != 1 || imp.degree_in(&u) != 1 {
        return None;
    }
    let (cu_e, cu_i) = (v_poly_c1(&emp, &u, 1), v_poly_c1(&imp, &u, 1));
    if cu_e.is_zero() || cu_i.is_zero() {
        return None;
    }
    let u_of_y = emp
        .coeffs_in(&u)
        .get(&0)?
        .checked_scale(&cu_e.neg_val().checked_recip().ok()?)
        .ok()?;
    let sub_in = imp.substitute_var(&u, &u_of_y).ok()?;
    let mut qy = UniPoly::from_expr(&sub_in.to_expr(), y).ok()??;
    if *iop == RelOp::Ge {
        qy = qy.checked_neg().ok()?;
    } else if *iop != RelOp::Le {
        return None;
    }
    Some((qy, u_of_y))
}

/// Case B (`[151]`): `u * ineq <= 0` is `(y^2 - u)^2 <= 0` => `y^2 = u`, plug into Eq => unique `u`.
#[allow(clippy::too_many_arguments)]
fn check_sq_quad_u(
    items: &[Expr],
    eq: &Expr,
    ineq: &Expr,
    vars: &[SymbolId],
    x: &SymbolId,
    y: &SymbolId,
    base: &Rat,
    tuples: &[VTuple],
) -> bool {
    let (Expr::Rel(RelOp::Eq, el, er), Expr::Rel(iop, il, ir)) = (eq, ineq) else {
        return false;
    };
    let u = SymbolId::new("__vu");
    let (Some(eq_rw), Some(in_rw)) = (
        v_rw_exp_u(&v_diff(el, er), x, base, &u),
        v_rw_exp_u(&v_diff(il, ir), x, base, &u),
    ) else {
        return false;
    };
    let Ok(Some(mut imp)) = MultiPoly::from_expr(&Expr::mul(vec![Expr::Symbol(u.clone()), in_rw]))
    else {
        return false;
    };
    if *iop == RelOp::Ge {
        let Ok(neg) = imp.checked_neg() else {
            return false;
        };
        imp = neg;
    } else if *iop != RelOp::Le {
        return false;
    }
    let sq_target = MultiPoly::var(y.clone())
        .checked_pow(2)
        .ok()
        .and_then(|y2| y2.checked_sub(&MultiPoly::var(u.clone())).ok())
        .and_then(|d| d.checked_pow(2).ok());
    if sq_target.as_ref() != Some(&imp) {
        return false;
    }
    let Ok(Some(emp)) = MultiPoly::from_expr(&eq_rw) else {
        return false;
    };
    let Ok(sub_y2) = v_replace_y_even(&emp, y, &u) else {
        return false;
    };
    let Ok(Some(up)) = UniPoly::from_expr(&sub_y2.to_expr(), &u) else {
        return false;
    };
    if up.is_zero() || sturm::real_root_count_above(&up, &Rat::zero()).ok() != Some(1) {
        return false;
    }
    v_verify_sq_quad_tuples(items, vars, x, y, base, &up, tuples)
}

fn v_verify_sq_quad_tuples(
    items: &[Expr],
    vars: &[SymbolId],
    x: &SymbolId,
    y: &SymbolId,
    base: &Rat,
    up: &UniPoly,
    tuples: &[VTuple],
) -> bool {
    let Some(xv) = tuples.first().and_then(|t| t.get(x)) else {
        return false;
    };
    let Some(k) = v_const_rat(xv)
        .filter(Rat::is_integer)
        .and_then(|r| r.numer().to_i64())
        .and_then(|n| i32::try_from(n).ok())
    else {
        return false;
    };
    let Ok(u0) = base.checked_pow(k) else {
        return false;
    };
    if !up.eval_rat(&u0).is_ok_and(|v| v.is_zero()) {
        return false;
    }
    let sq = Expr::func(FuncKind::Sqrt, vec![v_rat_expr(&u0)]);
    let mut exp = Vec::new();
    for yv in [Expr::mul(vec![Expr::int(-1), sq.clone()]), sq] {
        let env = BTreeMap::from([(x.clone(), xv.clone()), (y.clone(), yv)]);
        if v_tuple_satisfies(items, &env)
            && !exp.iter().any(|p: &VTuple| {
                p.get(y)
                    .is_some_and(|w| v_const_eq(w, env.get(y).unwrap_or(&Expr::int(0))))
            })
        {
            exp.push(env);
        }
    }
    !exp.is_empty() && v_tuples_match(vars, tuples, &exp)
}

fn v_replace_y_even(mp: &MultiPoly, y: &SymbolId, u: &SymbolId) -> Result<MultiPoly, ()> {
    let mut terms = BTreeMap::new();
    for (mono, coeff) in mp.terms() {
        let mut nm = mono.clone();
        if let Some(ey) = nm.remove(y) {
            if ey % 2 != 0 {
                return Err(());
            }
            *nm.entry(u.clone()).or_insert(0) += ey / 2;
        }
        let slot = terms.entry(nm).or_insert_with(Rat::zero);
        *slot = slot.checked_add(coeff).map_err(|_| ())?;
    }
    MultiPoly::from_terms(terms).map_err(|_| ())
}

fn v_rw_exp_u(e: &Expr, x: &SymbolId, base: &Rat, u: &SymbolId) -> Option<Expr> {
    match e {
        Expr::Pow(b, ex) if b.free_symbols().is_empty() && ex.free_symbols().contains(x) => {
            let br = v_const_rat(b)?;
            let (pb, pk) = v_prime_pow(&br)?;
            if &pb != base {
                return None;
            }
            let lp = UniPoly::from_expr(ex, x).ok()??;
            if lp.degree() != Some(1) || !lp.coeff(0).is_integer() || !lp.coeff(1).is_integer() {
                return None;
            }
            let c0 = i32::try_from(lp.coeff(0).numer().to_i64()?).ok()?;
            let c1 = lp.coeff(1).numer().to_i64()?.checked_mul(pk)?;
            let fac = br.checked_pow(c0).ok()?;
            Some(Expr::mul(vec![
                v_rat_expr(&fac),
                Expr::pow(Expr::Symbol(u.clone()), Expr::int(c1)),
            ]))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| v_rw_exp_u(c, x, base, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| v_rw_exp_u(c, x, base, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, ex) => Some(Expr::pow(
            v_rw_exp_u(b, x, base, u)?,
            v_rw_exp_u(ex, x, base, u)?,
        )),
        Expr::Symbol(s) if s == x => None,
        _ => Some(e.clone()),
    }
}

fn v_rat_log(val: &Rat, base: &Rat) -> Option<Rat> {
    if !val.is_positive() {
        return None;
    }
    for k in -12i32..=12 {
        if base.checked_pow(k).ok().as_ref() == Some(val) {
            return Some(Rat::from_i64(i64::from(k)));
        }
    }
    None
}
