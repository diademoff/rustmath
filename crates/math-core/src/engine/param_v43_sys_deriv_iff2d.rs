//! Part B3 helper: 2D parametric system equivalences (`iff_rel` over `(x, y)`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Bound, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::num::{clean_expr, const_rat};
use super::parse::collect_math_symbols;
use super::roots::{certified_roots, outer_samples, push_crit_poly};
use super::subst::solve_2x2_rat;

/// Solves `{sin(x+y) = 0, x^2+y^2 = a} <=> {x+y = 0, x^2+y^2 = a}` -> `(-inf, pi^2/2)`.
pub(super) fn try_iff_2d_circle_sin(
    lhs: &Expr,
    rhs: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (Expr::System(l_eqs), Expr::System(r_eqs)) = (lhs, rhs) else {
        return None;
    };
    if l_eqs.len() != 2 || r_eqs.len() != 2 {
        return None;
    }
    let (x, y) = (SymbolId::new("x"), SymbolId::new("y"));
    let param = detect_2d_param(lhs, rhs, &x, &y, opt_target)?;
    let has_circle = |eqs: &[Expr]| eqs.iter().any(|e| is_circle_eq(e, &x, &y, &param));
    let has_sin_sum = |eqs: &[Expr]| eqs.iter().any(|e| is_sin_sum_zero(e, &x, &y));
    let has_lin_sum = |eqs: &[Expr]| eqs.iter().any(|e| is_sum_zero(e, &x, &y));
    if !(has_circle(l_eqs) && has_circle(r_eqs)) {
        return None;
    }
    if !((has_sin_sum(l_eqs) && has_lin_sum(r_eqs)) || (has_lin_sum(l_eqs) && has_sin_sum(r_eqs))) {
        return None;
    }
    let pi_sq_half = Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::pow(Expr::Const(MathConst::Pi), Expr::int(2)),
    ]);
    Some((
        param,
        vec![Interval::new(Bound::neg_inf(), Bound::open(pi_sq_half)).ok()?],
    ))
}

fn is_circle_eq(expr: &Expr, x: &SymbolId, y: &SymbolId, param: &SymbolId) -> bool {
    let Some(mp) = eq_multipoly(expr) else {
        return false;
    };
    let expected = MultiPoly::var(x.clone())
        .checked_pow(2)
        .and_then(|x2| {
            MultiPoly::var(y.clone())
                .checked_pow(2)
                .and_then(|y2| x2.checked_add(&y2))
        })
        .and_then(|s| s.checked_sub(&MultiPoly::var(param.clone())));
    expected
        .ok()
        .is_some_and(|e| mp == e || mp.checked_neg().ok() == Some(e))
}

fn is_sum_zero(expr: &Expr, x: &SymbolId, y: &SymbolId) -> bool {
    let Some(mp) = eq_multipoly(expr) else {
        return false;
    };
    MultiPoly::var(x.clone())
        .checked_add(&MultiPoly::var(y.clone()))
        .ok()
        .is_some_and(|e| mp == e || mp.checked_neg().ok() == Some(e))
}

fn is_sin_sum_zero(expr: &Expr, x: &SymbolId, y: &SymbolId) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return false;
    };
    let sin_side = if const_rat(r) == Some(Rat::zero()) {
        l.as_ref()
    } else if const_rat(l) == Some(Rat::zero()) {
        r.as_ref()
    } else {
        return false;
    };
    let Expr::Func(FuncKind::Sin, args) = sin_side else {
        return false;
    };
    if args.len() != 1 {
        return false;
    }
    let Ok(Some(mp)) = MultiPoly::from_expr(&args[0]) else {
        return false;
    };
    MultiPoly::var(x.clone())
        .checked_add(&MultiPoly::var(y.clone()))
        .ok()
        .is_some_and(|e| mp == e || mp.checked_neg().ok() == Some(e))
}

fn detect_2d_param(
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    opt_target: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = BTreeSet::new();
    collect_math_symbols(lhs, &mut syms);
    collect_math_symbols(rhs, &mut syms);
    syms.remove(x);
    syms.remove(y);
    if syms.len() != 1 {
        return None;
    }
    let p = syms.into_iter().next()?;
    opt_target.is_none_or(|t| t == &p).then_some(p)
}

/// Solves 2D `iff_rel(2x2 linear system, 2D even-in-y polynomial system)`.
pub(super) fn try_iff_2d_linear_vs_poly(
    lhs: &Expr,
    rhs: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (Expr::System(l_eqs), Expr::System(r_eqs)) = (lhs, rhs) else {
        return None;
    };
    if l_eqs.len() != 2 || r_eqs.len() != 2 {
        return None;
    }
    let (x, y) = (SymbolId::new("x"), SymbolId::new("y"));
    let param = detect_2d_param(lhs, rhs, &x, &y, opt_target)?;
    let (lin_eqs, poly_eqs) = if is_2x2_linear_sys(l_eqs, &x, &y) {
        (l_eqs, r_eqs)
    } else if is_2x2_linear_sys(r_eqs, &x, &y) {
        (r_eqs, l_eqs)
    } else {
        return None;
    };
    let (lin_m, lin_b) = extract_2x2_lin_polys(lin_eqs, &x, &y, &param)?;
    let (p1, p2) = (eq_multipoly(&poly_eqs[0])?, eq_multipoly(&poly_eqs[1])?);
    let cands = collect_lin_poly_candidates(&lin_m, &lin_b, &p1, &p2, &x, &y, &param)?;
    let mut pts = Vec::new();
    for a_val in &cands {
        if a_val.b().is_zero()
            && check_2d_lin_poly_equiv(&lin_m, &lin_b, &p1, &p2, &x, &y, &param, a_val.a())?
        {
            pts.push(Interval::point(clean_expr(a_val.to_expr())));
        }
    }
    for s in outer_samples(&cands)? {
        if s.b().is_zero()
            && check_2d_lin_poly_equiv(&lin_m, &lin_b, &p1, &p2, &x, &y, &param, s.a())?
        {
            return None;
        }
    }
    Some((param, pts))
}

fn collect_lin_poly_candidates(
    lin_m: &[[UniPoly; 2]; 2],
    lin_b: &[UniPoly; 2],
    p1: &MultiPoly,
    p2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<crate::canon::surd::QuadSurd>> {
    let det = lin_m[0][0]
        .checked_mul(&lin_m[1][1])
        .ok()?
        .checked_sub(&lin_m[0][1].checked_mul(&lin_m[1][0]).ok()?)
        .ok()?;
    let dx = lin_b[0]
        .checked_mul(&lin_m[1][1])
        .ok()?
        .checked_sub(&lin_m[0][1].checked_mul(&lin_b[1]).ok()?)
        .ok()?;
    let dy = lin_m[0][0]
        .checked_mul(&lin_b[1])
        .ok()?
        .checked_sub(&lin_b[0].checked_mul(&lin_m[1][0]).ok()?)
        .ok()?;
    let mut crit_polys = Vec::new();
    push_crit_poly(&mut crit_polys, det.clone());
    for poly in [p1, p2] {
        let deg_tot = poly.degree_in(x) + poly.degree_in(y);
        if let Some(res_u) = eval_multipoly_rat(poly, x, y, &dx, &dy, &det, deg_tot, param) {
            push_crit_poly(&mut crit_polys, res_u);
        }
    }
    let mut cands = Vec::new();
    for cp in &crit_polys {
        cands.extend(certified_roots(cp)?);
    }
    super::super::ineq_extra::sorted_roots(cands).ok()
}

fn is_2x2_linear_sys(eqs: &[Expr], x: &SymbolId, y: &SymbolId) -> bool {
    eqs.iter().all(|e| {
        eq_multipoly(e).is_some_and(|mp| {
            mp.terms()
                .keys()
                .all(|m| m.get(x).copied().unwrap_or(0) + m.get(y).copied().unwrap_or(0) <= 1)
        })
    })
}

pub(super) fn eq_multipoly(expr: &Expr) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    MultiPoly::from_expr(&diff).ok()?
}

fn extract_2x2_lin_polys(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<([[UniPoly; 2]; 2], [UniPoly; 2])> {
    let mut rows = Vec::with_capacity(2);
    let mut rhs = Vec::with_capacity(2);
    for e in eqs {
        let mp = eq_multipoly(e)?;
        let cx = mp
            .coeffs_in(x)
            .get(&1)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let cy = mp
            .coeffs_in(y)
            .get(&1)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let c0 = mp
            .coeffs_in(x)
            .get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .coeffs_in(y)
            .get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .checked_neg()
            .ok()?;
        rows.push([
            UniPoly::from_expr(&cx.to_expr(), param).ok()??,
            UniPoly::from_expr(&cy.to_expr(), param).ok()??,
        ]);
        rhs.push(UniPoly::from_expr(&c0.to_expr(), param).ok()??);
    }
    Some((
        [rows.remove(0), rows.remove(0)],
        [rhs.remove(0), rhs.remove(0)],
    ))
}

#[allow(clippy::too_many_arguments)]
fn eval_multipoly_rat(
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    dx: &UniPoly,
    dy: &UniPoly,
    det: &UniPoly,
    scale_pow: u32,
    param: &SymbolId,
) -> Option<UniPoly> {
    if scale_pow > 6 {
        return None;
    }
    let var_a = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
    let mut acc = UniPoly::zero();
    for (mon, c) in poly.terms() {
        let (ex, ey, ea) = (
            mon.get(x).copied().unwrap_or(0),
            mon.get(y).copied().unwrap_or(0),
            mon.get(param).copied().unwrap_or(0),
        );
        if mon.keys().any(|k| k != x && k != y && k != param) {
            return None;
        }
        let mut term = UniPoly::constant(c.clone());
        for _ in 0..ea {
            term = term.checked_mul(&var_a).ok()?;
        }
        for _ in 0..ex {
            term = term.checked_mul(dx).ok()?;
        }
        for _ in 0..ey {
            term = term.checked_mul(dy).ok()?;
        }
        for _ in 0..scale_pow.checked_sub(ex + ey)? {
            term = term.checked_mul(det).ok()?;
        }
        acc = acc.checked_add(&term).ok()?;
    }
    Some(acc)
}

#[allow(clippy::too_many_arguments)]
fn check_2d_lin_poly_equiv(
    lin_m: &[[UniPoly; 2]; 2],
    lin_b: &[UniPoly; 2],
    p1: &MultiPoly,
    p2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    a: &Rat,
) -> Option<bool> {
    let m = [
        [lin_m[0][0].eval_rat(a).ok()?, lin_m[0][1].eval_rat(a).ok()?],
        [lin_m[1][0].eval_rat(a).ok()?, lin_m[1][1].eval_rat(a).ok()?],
    ];
    let b = [lin_b[0].eval_rat(a).ok()?, lin_b[1].eval_rat(a).ok()?];
    let Some([xv, yv]) = solve_2x2_rat(m.clone(), b.clone()) else {
        if is_singular_consistent(&m, &b)? {
            return Some(false);
        }
        return Some(count_y_even_poly_sys_sols(p1, p2, x, y, param, a)? == 0);
    };
    let env = BTreeMap::from([(x.clone(), xv), (y.clone(), yv), (param.clone(), a.clone())]);
    if !p1.eval(&env).ok()?.is_zero() || !p2.eval(&env).ok()?.is_zero() {
        return Some(false);
    }
    Some(count_y_even_poly_sys_sols(p1, p2, x, y, param, a)? == 1)
}

fn is_singular_consistent(m: &[[Rat; 2]; 2], b: &[Rat; 2]) -> Option<bool> {
    if m[0][0].is_zero() && m[0][1].is_zero() {
        return Some(b[0].is_zero() && b[1].is_zero());
    }
    let k = if !m[0][0].is_zero() {
        m[1][0].checked_div(&m[0][0]).ok()?
    } else {
        m[1][1].checked_div(&m[0][1]).ok()?
    };
    Some(b[0].checked_mul(&k).ok()? == b[1])
}

fn count_y_even_poly_sys_sols(
    p1: &MultiPoly,
    p2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    a: &Rat,
) -> Option<usize> {
    let c_a = MultiPoly::constant(a.clone());
    let (q1, q2) = (
        p1.substitute_var(param, &c_a).ok()?,
        p2.substitute_var(param, &c_a).ok()?,
    );
    if !all_even_deg(&q1, y) || !all_even_deg(&q2, y) {
        return None;
    }
    let (lin_y2, other) = match (q2.degree_in(y), q1.degree_in(y)) {
        (2, _) => (&q2, &q1),
        (_, 2) => (&q1, &q2),
        _ => return None,
    };
    let c_y2 = lin_y2.coeffs_in(y).get(&2)?.as_constant()?.clone();
    let g_x = lin_y2
        .coeffs_in(y)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero);
    let y2_of_x = g_x
        .checked_neg()
        .ok()?
        .checked_scale(&c_y2.checked_recip().ok()?)
        .ok()?;
    let mut elim = MultiPoly::zero();
    for (ey, cx) in other.coeffs_in(y) {
        elim = elim
            .checked_add(&cx.checked_mul(&y2_of_x.checked_pow(ey / 2).ok()?).ok()?)
            .ok()?;
    }
    let u_elim = UniPoly::from_expr(&elim.to_expr(), x).ok()??;
    let u_y2 = UniPoly::from_expr(&y2_of_x.to_expr(), x).ok()??;
    let mut count = 0usize;
    for xr in certified_roots(&u_elim)? {
        count += match u_y2.eval_surd(&xr).ok()?.sign_real().ok()? {
            core::cmp::Ordering::Greater => 2,
            core::cmp::Ordering::Equal => 1,
            core::cmp::Ordering::Less => 0,
        };
    }
    Some(count)
}

fn all_even_deg(poly: &MultiPoly, y: &SymbolId) -> bool {
    poly.terms()
        .keys()
        .all(|m| m.get(y).copied().unwrap_or(0) % 2 == 0)
}
