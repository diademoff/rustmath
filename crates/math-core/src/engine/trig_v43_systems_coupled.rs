//! Coupled 2-variable trigonometric system routes: sum-to-product,
//! product-to-sum, and tangent/cotangent ratio systems.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::super::m3_trig_eq_forms::{flatten_add, split_coefficient, within_unit};
use super::super::m3_trig_eq_values::{self, ValueFamilies};
use super::ext::{TrigOutcome, atan2_exact, fresh_params, pi_expr, sqrt_surd};

/// Dispatches sum-to-product and product-to-sum / tan-cot ratio routes.
pub(super) fn solve_coupled(eqs: &[Expr], vars: &[SymbolId], prob: &Expr) -> Option<TrigOutcome> {
    if eqs.len() != 2 || vars.len() != 2 {
        return None;
    }
    let (x, y) = (&vars[0], &vars[1]);
    try_sum_to_product(eqs, x, y, prob).or_else(|| try_product_to_sum_or_tan_cot(eqs, x, y, prob))
}

// ---- Sum-to-product systems --------------------------------------------

fn try_sum_to_product(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    prob: &Expr,
) -> Option<TrigOutcome> {
    let (p0, p1) = (
        parse_sum_trig(&eqs[0], x, y)?,
        parse_sum_trig(&eqs[1], x, y)?,
    );
    let ((s1, a), (s2, b)) = match (p0, p1) {
        ((FuncKind::Sin, s1, a), (FuncKind::Cos, s2, b)) => ((s1, a), (s2, b)),
        ((FuncKind::Cos, s2, b), (FuncKind::Sin, s1, a)) => ((s1, a), (s2, b)),
        _ => return None,
    };
    let r_sq = a
        .checked_mul(&a)
        .ok()?
        .checked_add(&b.checked_mul(&b).ok()?)
        .ok()?;
    if r_sq.is_zero() {
        return None;
    }
    if r_sq.cmp_real(&QuadSurd::from_rat(&Rat::from_i64(4))).ok()? == Ordering::Greater {
        return Some(TrigOutcome::NoSolution("trig_sys_no_solution"));
    }
    let pairs = sum_to_prod_pairs(s1, s2, &a, &b, &sqrt_surd(&r_sq)?)?;
    let params = fresh_params(prob, 2);
    let (pk, pm) = (params.first()?.clone(), params.get(1)?.clone());
    let two_pi = pi_expr(&Rat::from_i64(2));
    let mut out = Vec::new();
    for (sv, dv) in pairs {
        let xv = canon(&Expr::add(vec![
            sv.clone(),
            dv.clone(),
            Expr::mul(vec![two_pi.clone(), Expr::Symbol(pk.clone())]),
        ]))
        .ok()?;
        let yv = canon(&Expr::add(vec![
            sv,
            Expr::mul(vec![Expr::int(-1), dv]),
            Expr::mul(vec![two_pi.clone(), Expr::Symbol(pm.clone())]),
        ]))
        .ok()?;
        let mut t = BTreeMap::new();
        t.insert(x.clone(), xv);
        t.insert(y.clone(), yv);
        if !out.contains(&t) {
            out.push(t);
        }
    }
    Some(TrigOutcome::Tuples(out, "trig_sys_sum_to_product"))
}

fn sum_to_prod_pairs(
    s1: i8,
    s2: i8,
    a: &QuadSurd,
    b: &QuadSurd,
    r: &QuadSurd,
) -> Option<Vec<(Expr, Expr)>> {
    let half_r = r.checked_div(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
    let (ar, br) = (a.checked_div(r).ok()?, b.checked_div(r).ok()?);
    let neg_br = QuadSurd::from_rat(&Rat::zero()).checked_sub(&br).ok()?;
    let pi = Expr::constant(MathConst::Pi);
    let neg = |e: Expr| Expr::mul(vec![Expr::int(-1), e]);
    Some(match (s1, s2) {
        (1, 1) => {
            let s0 = atan2_exact(&ar, &br)?;
            let d0 = m3_trig_eq_values::principal_angle(FuncKind::Cos, &half_r);
            vec![(s0.clone(), d0.clone()), (s0, neg(d0))]
        }
        (-1, -1) => {
            let s0 = atan2_exact(&neg_br, &ar)?;
            let d0 = m3_trig_eq_values::principal_angle(FuncKind::Sin, &half_r);
            vec![(s0.clone(), d0.clone()), (s0, Expr::add(vec![pi, neg(d0)]))]
        }
        (1, -1) => {
            let d0 = atan2_exact(&neg_br, &ar)?;
            let s0 = m3_trig_eq_values::principal_angle(FuncKind::Sin, &half_r);
            vec![(s0.clone(), d0.clone()), (Expr::add(vec![pi, neg(s0)]), d0)]
        }
        _ => {
            let d0 = atan2_exact(&ar, &br)?;
            let s0 = m3_trig_eq_values::principal_angle(FuncKind::Cos, &half_r);
            vec![(s0.clone(), d0.clone()), (neg(s0), d0)]
        }
    })
}

fn parse_sum_trig(eq: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(FuncKind, i8, QuadSurd)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (lhs, rhs) = if r.free_symbols().is_empty() {
        (l.as_ref(), r.as_ref())
    } else if l.free_symbols().is_empty() {
        (r.as_ref(), l.as_ref())
    } else {
        return None;
    };
    let rhs_s = QuadSurd::try_from_expr(&canon(rhs).ok()?).ok()??;
    let terms = flatten_add(&canon_expand(lhs).ok()?);
    if terms.len() != 2 {
        return None;
    }
    let (mut cx, mut cy, mut kind) = (None, None, None);
    for term in terms {
        let (c, core) = split_coefficient(&term);
        let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = core else {
            return None;
        };
        let [Expr::Symbol(s)] = a.as_slice() else {
            return None;
        };
        if kind.is_some_and(|prev| prev != k) {
            return None;
        }
        kind = Some(k);
        if s == x && cx.is_none() {
            cx = Some(c);
        } else if s == y && cy.is_none() {
            cy = Some(c);
        } else {
            return None;
        }
    }
    let (cx, cy) = (cx?, cy?);
    let ratio = cy.checked_div(&cx).ok()?;
    let sign = if ratio == QuadSurd::from_rat(&Rat::one()) {
        1i8
    } else if ratio == QuadSurd::from_rat(&Rat::from_i64(-1)) {
        -1i8
    } else {
        return None;
    };
    Some((kind?, sign, rhs_s.checked_div(&cx).ok()?))
}

// ---- Product-to-sum & tan/cot ratio systems ----------------------------

fn try_product_to_sum_or_tan_cot(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    prob: &Expr,
) -> Option<TrigOutcome> {
    let (k1, v1, k2, v2) = extract_prod_pair(&eqs[0], &eqs[1], x, y)
        .or_else(|| extract_prod_pair(&eqs[1], &eqs[0], x, y))?;
    if !within_unit(&v1) || !within_unit(&v2) {
        return Some(TrigOutcome::NoSolution("trig_sys_no_solution"));
    }
    let ValueFamilies::Families(f1) = m3_trig_eq_values::solve_value(k1, &v1) else {
        return Some(TrigOutcome::NoSolution("trig_sys_no_solution"));
    };
    let ValueFamilies::Families(f2) = m3_trig_eq_values::solve_value(k2, &v2) else {
        return Some(TrigOutcome::NoSolution("trig_sys_no_solution"));
    };
    let params = fresh_params(prob, 2);
    let (pk, pm) = (params.first()?.clone(), params.get(1)?.clone());
    let mut out = Vec::new();
    for (b1, p1) in &f1 {
        let u = Expr::add(vec![
            b1.clone(),
            Expr::mul(vec![p1.clone(), Expr::Symbol(pk.clone())]),
        ]);
        for (b2, p2) in &f2 {
            let v = Expr::add(vec![
                b2.clone(),
                Expr::mul(vec![p2.clone(), Expr::Symbol(pm.clone())]),
            ]);
            let xv = canon(&Expr::mul(vec![
                Expr::rat(1, 2),
                Expr::add(vec![u.clone(), v.clone()]),
            ]))
            .ok()?;
            let yv = canon(&Expr::mul(vec![
                Expr::rat(1, 2),
                Expr::add(vec![u.clone(), Expr::mul(vec![Expr::int(-1), v])]),
            ]))
            .ok()?;
            let mut t = BTreeMap::new();
            t.insert(x.clone(), xv);
            t.insert(y.clone(), yv);
            if !out.contains(&t) {
                out.push(t);
            }
        }
    }
    Some(TrigOutcome::Tuples(out, "trig_sys_product_to_sum"))
}

fn extract_prod_pair(
    e0: &Expr,
    e1: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(FuncKind, QuadSurd, FuncKind, QuadSurd)> {
    let (k0a, k0b, a) = parse_trig_prod_eq(e0, x, y)?;
    if let Some((k1a, k1b, b)) = parse_trig_prod_eq(e1, x, y) {
        return combine_two_prods(k0a, k0b, &a, k1a, k1b, &b);
    }
    let (same_pair, r) = parse_tan_cot_ratio(e1, x, y)?;
    combine_prod_and_ratio(k0a, k0b, &a, same_pair, &r)
}

fn combine_two_prods(
    k0a: FuncKind,
    k0b: FuncKind,
    a: &QuadSurd,
    k1a: FuncKind,
    k1b: FuncKind,
    b: &QuadSurd,
) -> Option<(FuncKind, QuadSurd, FuncKind, QuadSurd)> {
    if k0a == FuncKind::Sin && k0b == FuncKind::Sin && k1a == FuncKind::Cos && k1b == FuncKind::Cos
    {
        return Some((
            FuncKind::Cos,
            b.checked_sub(a).ok()?,
            FuncKind::Cos,
            b.checked_add(a).ok()?,
        ));
    }
    if k0a == FuncKind::Sin && k0b == FuncKind::Cos && k1a == FuncKind::Cos && k1b == FuncKind::Sin
    {
        return Some((
            FuncKind::Sin,
            a.checked_add(b).ok()?,
            FuncKind::Sin,
            a.checked_sub(b).ok()?,
        ));
    }
    None
}

fn combine_prod_and_ratio(
    k0a: FuncKind,
    k0b: FuncKind,
    a: &QuadSurd,
    same_pair: bool,
    r: &QuadSurd,
) -> Option<(FuncKind, QuadSurd, FuncKind, QuadSurd)> {
    match (k0a, k0b, same_pair) {
        (FuncKind::Sin, FuncKind::Sin, true) => {
            let cc = a.checked_mul(r).ok()?;
            Some((
                FuncKind::Cos,
                cc.checked_sub(a).ok()?,
                FuncKind::Cos,
                cc.checked_add(a).ok()?,
            ))
        }
        (FuncKind::Cos, FuncKind::Cos, true) if !r.is_zero() => {
            let ss = a.checked_div(r).ok()?;
            Some((
                FuncKind::Cos,
                a.checked_sub(&ss).ok()?,
                FuncKind::Cos,
                a.checked_add(&ss).ok()?,
            ))
        }
        (FuncKind::Sin, FuncKind::Cos, false) => {
            let cs = a.checked_mul(r).ok()?;
            Some((
                FuncKind::Sin,
                a.checked_add(&cs).ok()?,
                FuncKind::Sin,
                a.checked_sub(&cs).ok()?,
            ))
        }
        (FuncKind::Cos, FuncKind::Sin, false) if !r.is_zero() => {
            let sc = a.checked_div(r).ok()?;
            Some((
                FuncKind::Sin,
                sc.checked_add(a).ok()?,
                FuncKind::Sin,
                sc.checked_sub(a).ok()?,
            ))
        }
        _ => None,
    }
}

fn parse_trig_prod_eq(
    eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(FuncKind, FuncKind, QuadSurd)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (lhs, rhs) = if r.free_symbols().is_empty() {
        (l.as_ref(), r.as_ref())
    } else if l.free_symbols().is_empty() {
        (r.as_ref(), l.as_ref())
    } else {
        return None;
    };
    let val = QuadSurd::try_from_expr(&canon(rhs).ok()?).ok()??;
    let (coeff, core) = split_coefficient(&canon_expand(lhs).ok()?);
    let Expr::Mul(xs) = core else { return None };
    let (mut kx, mut ky) = (None, None);
    for item in xs {
        let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = item else {
            return None;
        };
        let [Expr::Symbol(s)] = a.as_slice() else {
            return None;
        };
        if s == x && kx.is_none() {
            kx = Some(k);
        } else if s == y && ky.is_none() {
            ky = Some(k);
        } else {
            return None;
        }
    }
    Some((kx?, ky?, val.checked_div(&coeff).ok()?))
}

fn parse_tan_cot_ratio(eq: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(bool, QuadSurd)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Some((ka, kb, v)) =
        parse_tan_cot_prod(l, r, x, y).or_else(|| parse_tan_cot_prod(r, l, x, y))
    {
        if v.is_zero() {
            return None;
        }
        let inv = QuadSurd::from_rat(&Rat::one()).checked_div(&v).ok()?;
        return match (ka, kb) {
            (FuncKind::Tan, FuncKind::Tan) => Some((true, inv)),
            (FuncKind::Cot, FuncKind::Cot) => Some((true, v)),
            (FuncKind::Tan, FuncKind::Cot) => Some((false, inv)),
            (FuncKind::Cot, FuncKind::Tan) => Some((false, v)),
            _ => None,
        };
    }
    let ((c1, k1, v1), (c2, k2, v2)) = (parse_scaled_tan_cot(l)?, parse_scaled_tan_cot(r)?);
    let ((cx, kx), (cy, ky)) = if v1 == *x && v2 == *y {
        ((c1, k1), (c2, k2))
    } else if v1 == *y && v2 == *x {
        ((c2, k2), (c1, k1))
    } else {
        return None;
    };
    let (ratio, inv) = (cx.checked_div(&cy).ok()?, cy.checked_div(&cx).ok()?);
    match (kx, ky) {
        (FuncKind::Tan, FuncKind::Cot) => Some((true, ratio)),
        (FuncKind::Cot, FuncKind::Tan) => Some((true, inv)),
        (FuncKind::Tan, FuncKind::Tan) => Some((false, ratio)),
        (FuncKind::Cot, FuncKind::Cot) => Some((false, inv)),
        _ => None,
    }
}

fn parse_tan_cot_prod(
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(FuncKind, FuncKind, QuadSurd)> {
    if !rhs.free_symbols().is_empty() {
        return None;
    }
    let val = QuadSurd::try_from_expr(&canon(rhs).ok()?).ok()??;
    let (c, core) = split_coefficient(&canon_expand(lhs).ok()?);
    let Expr::Mul(xs) = core else { return None };
    let (mut kx, mut ky) = (None, None);
    for item in xs {
        let Expr::Func(k @ (FuncKind::Tan | FuncKind::Cot), a) = item else {
            return None;
        };
        let [Expr::Symbol(s)] = a.as_slice() else {
            return None;
        };
        if s == x && kx.is_none() {
            kx = Some(k);
        } else if s == y && ky.is_none() {
            ky = Some(k);
        } else {
            return None;
        }
    }
    Some((kx?, ky?, val.checked_div(&c).ok()?))
}

fn parse_scaled_tan_cot(expr: &Expr) -> Option<(QuadSurd, FuncKind, SymbolId)> {
    let (c, core) = split_coefficient(&canon_expand(expr).ok()?);
    let Expr::Func(k @ (FuncKind::Tan | FuncKind::Cot), a) = core else {
        return None;
    };
    let [Expr::Symbol(s)] = a.as_slice() else {
        return None;
    };
    (!c.is_zero()).then_some((c, k, s.clone()))
}
