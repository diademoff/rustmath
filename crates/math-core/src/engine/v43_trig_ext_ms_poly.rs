//! Polynomial arithmetic and exact root solving over `Ms` (up to degree 4 plus
//! cubic `t*(t^2-1)` degree-6 reduction) and trigonometric value lifting.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::super::m3_trig_eq_values::{self, ValueFamilies};
use super::super::poly_extract::rat_expr;
use super::common::{AngleLin, Family, PeriodUnit, neg_expr, pi_expr, pi_multiple};
use super::eval::eval_f64_const;
use super::ms::{
    Ms, ms_add, ms_from_expr, ms_i64, ms_mul, ms_neg, ms_rat, ms_sqrt_quad, ms_to_expr, ms_to_quad,
    ms_zero, solve_ms_quad_expr,
};

/// Exact `Ms` polynomial `sum c_d * t^d` (degree <= 6).
pub(super) type MsPoly = BTreeMap<u32, Ms>;

pub(super) fn poly_add(a: &MsPoly, b: &MsPoly) -> Option<MsPoly> {
    let mut out = a.clone();
    for (&d, c) in b {
        let v = match out.get(&d) {
            Some(prev) => ms_add(prev, c)?,
            None => c.clone(),
        };
        if v.is_empty() {
            out.remove(&d);
        } else {
            out.insert(d, v);
        }
    }
    Some(out)
}

pub(super) fn poly_mul(a: &MsPoly, b: &MsPoly, max_deg: u32) -> Option<MsPoly> {
    let mut out: MsPoly = BTreeMap::new();
    for (&da, ca) in a {
        for (&db, cb) in b {
            let d = da.checked_add(db).filter(|&v| v <= max_deg)?;
            let p = ms_mul(ca, cb)?;
            let v = match out.get(&d) {
                Some(prev) => ms_add(prev, &p)?,
                None => p,
            };
            if v.is_empty() {
                out.remove(&d);
            } else {
                out.insert(d, v);
            }
        }
    }
    Some(out)
}

pub(super) fn poly_pow(base: &MsPoly, exp: u32, max_deg: u32) -> Option<MsPoly> {
    let mut acc = BTreeMap::from([(0u32, ms_i64(1))]);
    for _ in 0..exp {
        acc = poly_mul(&acc, base, max_deg)?;
    }
    Some(acc)
}

/// Solves a polynomial over `Ms` up to degree 4 (plus `t*(t^2-1)` deg-6 reduction).
pub(super) fn solve_ms_poly(poly: &MsPoly) -> Option<Vec<Expr>> {
    if poly.is_empty() {
        return None;
    }
    let min_d = *poly.keys().next()?;
    let max_d = *poly.keys().next_back()?;
    let mut roots = Vec::new();
    if min_d > 0 {
        roots.push(Expr::int(0));
    }
    let shifted: MsPoly = poly.iter().map(|(&d, c)| (d - min_d, c.clone())).collect();
    let get = |i: u32| shifted.get(&i).cloned().unwrap_or_default();
    let extra = match max_d - min_d {
        0 => Vec::new(),
        1 | 2 => solve_ms_quad_expr(&get(2), &get(1), &get(0))?,
        3 => solve_ms_cubic(&get(3), &get(2), &get(1), &get(0))?,
        4 => solve_ms_quartic(&get(4), &get(3), &get(2), &get(1), &get(0))?,
        6 => solve_deg6_w_cubic(&shifted)?,
        _ => return None,
    };
    for r in extra {
        if !roots.contains(&r) {
            roots.push(r);
        }
    }
    Some(roots)
}

fn eval_poly_ms(p: &[Ms], x: &Ms) -> Option<Ms> {
    let mut acc = ms_zero();
    for c in p.iter().rev() {
        acc = ms_add(&ms_mul(&acc, x)?, c)?;
    }
    Some(acc)
}

fn synthetic_div(p: &[Ms], r: &Ms) -> Option<Vec<Ms>> {
    let n = p.len();
    if n < 2 {
        return None;
    }
    let mut q = vec![ms_zero(); n - 1];
    q[n - 2] = p[n - 1].clone();
    for i in (0..n - 2).rev() {
        q[i] = ms_add(&p[i + 1], &ms_mul(&q[i + 1], r)?)?;
    }
    ms_add(&p[0], &ms_mul(&q[0], r)?)?.is_empty().then_some(q)
}

fn candidate_small_roots() -> Vec<Ms> {
    let mut out = Vec::new();
    for num in [-4i64, -3, -2, -1, 1, 2, 3, 4] {
        for den in [1i64, 2, 3, 4] {
            if let Ok(r) = Rat::new(Int::from_i64(num), Int::from_i64(den)) {
                let m = ms_rat(r);
                if !out.contains(&m) {
                    out.push(m);
                }
            }
        }
    }
    for d in [2i64, 3, 5] {
        for (n, den) in [(1, 1), (-1, 1), (1, 2), (-1, 2), (1, 3), (-1, 3)] {
            if let Ok(c) = Rat::new(Int::from_i64(n), Int::from_i64(den)) {
                out.push(BTreeMap::from([(d, c)]));
            }
        }
    }
    out
}

fn solve_ms_cubic(a3: &Ms, a2: &Ms, a1: &Ms, a0: &Ms) -> Option<Vec<Expr>> {
    let coeffs = [a0.clone(), a1.clone(), a2.clone(), a3.clone()];
    for cand in candidate_small_roots() {
        if eval_poly_ms(&coeffs, &cand)?.is_empty() {
            let q = synthetic_div(&coeffs, &cand)?;
            let mut out = vec![canon(&ms_to_expr(&cand)).ok()?];
            for r in solve_ms_quad_expr(&q[2], &q[1], &q[0])? {
                if !out.contains(&r) {
                    out.push(r);
                }
            }
            return Some(out);
        }
    }
    None
}

fn solve_ms_quartic(a4: &Ms, a3: &Ms, a2: &Ms, a1: &Ms, a0: &Ms) -> Option<Vec<Expr>> {
    if a3.is_empty() && a1.is_empty() {
        return lift_square_roots(&solve_ms_quad_expr(a4, a2, a0)?);
    }
    let coeffs = [a0.clone(), a1.clone(), a2.clone(), a3.clone(), a4.clone()];
    for cand in candidate_small_roots() {
        if eval_poly_ms(&coeffs, &cand)?.is_empty() {
            let q = synthetic_div(&coeffs, &cand)?;
            let mut out = vec![canon(&ms_to_expr(&cand)).ok()?];
            for r in solve_ms_cubic(&q[3], &q[2], &q[1], &q[0])? {
                if !out.contains(&r) {
                    out.push(r);
                }
            }
            return Some(out);
        }
    }
    if a4 == a0 && a3 == a1 {
        let c0 = super::ms::ms_sub(a2, &ms_mul(&ms_i64(2), a4)?)?;
        return lift_reciprocal_sum_roots(&solve_ms_quad_expr(a4, a3, &c0)?);
    }
    None
}

fn lift_square_roots(y_roots: &[Expr]) -> Option<Vec<Expr>> {
    let mut out = Vec::new();
    for yr in y_roots {
        let Some(ym) = ms_from_expr(yr, 0) else {
            continue;
        };
        let Some(yq) = ms_to_quad(&ym) else { continue };
        let Some(s) = ms_sqrt_quad(&yq) else { continue };
        let pos = canon(&s.to_expr()).ok()?;
        if !out.contains(&pos) {
            out.push(pos);
        }
        if !s.is_zero() {
            let neg = canon(&neg_expr(s.to_expr())).ok()?;
            if !out.contains(&neg) {
                out.push(neg);
            }
        }
    }
    Some(out)
}

fn lift_reciprocal_sum_roots(u_roots: &[Expr]) -> Option<Vec<Expr>> {
    let mut out = Vec::new();
    for ur in u_roots {
        let um = ms_from_expr(ur, 0)?;
        for r in solve_ms_quad_expr(&ms_i64(1), &ms_neg(&um), &ms_i64(1))? {
            if !out.contains(&r) {
                out.push(r);
            }
        }
    }
    Some(out)
}

/// Recognizes `A*(t*(t^2 - 1))^2 + B*(t*(t^2 - 1)) + C = 0`.
fn solve_deg6_w_cubic(p: &MsPoly) -> Option<Vec<Expr>> {
    let get = |i: u32| p.get(&i).cloned().unwrap_or_default();
    if !get(5).is_empty() {
        return None;
    }
    let (a, b, c) = (get(6), get(3), get(0));
    if get(4) != ms_mul(&ms_i64(-2), &a)? || get(2) != a || get(1) != ms_neg(&b) {
        return None;
    }
    let w_roots = solve_ms_quad_expr(&a, &b, &c)?;
    let max_w2 = Rat::new(Int::from_i64(4), Int::from_i64(27)).ok()?;
    let mut out = Vec::new();
    for wr in w_roots {
        let wm = ms_from_expr(&wr, 0)?;
        let w2 = ms_to_quad(&ms_mul(&wm, &wm)?)?;
        if w2.cmp_real(&QuadSurd::from_rat(&max_w2)).ok()? == Ordering::Greater {
            continue;
        }
        for r in solve_ms_cubic(&ms_i64(1), &ms_zero(), &ms_i64(-1), &ms_neg(&wm))? {
            if !out.contains(&r) {
                out.push(r);
            }
        }
    }
    Some(out)
}

/// Lifts a root value `val` of `kind(angle) = val` to `Family` branches in `var`.
pub(super) fn lift_trig_value(kind: FuncKind, val: &Expr, angle: &AngleLin) -> Option<Vec<Family>> {
    let raw = if let Some(s) = QuadSurd::try_from_expr(val).ok().flatten() {
        match m3_trig_eq_values::solve_value(kind, &s) {
            ValueFamilies::Families(f) => f,
            ValueFamilies::NoSolution => return Some(Vec::new()),
        }
    } else {
        let vf = eval_f64_const(val)?;
        if matches!(kind, FuncKind::Sin | FuncKind::Cos) && vf.abs() > 1.0 + 1e-11 {
            return Some(Vec::new());
        }
        m3_trig_eq_values::solve_expr(kind, val)?
    };
    let mut out = Vec::new();
    for (ub, up_expr) in raw {
        let fam = lift_one_branch(ub, &pi_multiple(&up_expr)?, angle)?;
        if !out.contains(&fam) {
            out.push(fam);
        }
    }
    Some(out)
}

fn lift_one_branch(ub: Expr, up_pi: &Rat, angle: &AngleLin) -> Option<Family> {
    let diff = Expr::add(vec![ub, neg_expr(angle.shift.clone())]);
    let (base, period) = match &angle.slope {
        PeriodUnit::Rat(k) => {
            let inv = Rat::one().checked_div(k).ok()?;
            let b = canon(&Expr::mul(vec![diff, rat_expr(&inv)])).ok()?;
            (b, PeriodUnit::Pi(up_pi.checked_div(&k.abs()).ok()?))
        }
        PeriodUnit::Pi(k) => {
            let inv = Rat::one().checked_div(k).ok()?;
            let num = Expr::mul(vec![diff, rat_expr(&inv)]);
            let b = if let Some(r_pi) = pi_multiple(&num) {
                rat_expr(&r_pi)
            } else {
                canon(&Expr::mul(vec![
                    num,
                    Expr::pow(Expr::constant(MathConst::Pi), Expr::int(-1)),
                ]))
                .ok()?
            };
            (b, PeriodUnit::Rat(up_pi.checked_div(&k.abs()).ok()?))
        }
    };
    Some(Family { base, period })
}

/// Exact `atan2(s, c)` in `(-pi, pi]` for unit-circle `QuadSurd` `(s, c)`.
pub(super) fn atan2_exact(s: &QuadSurd, c: &QuadSurd) -> Option<Expr> {
    let pi = Expr::constant(MathConst::Pi);
    let neg_s = QuadSurd::from_rat(&Rat::zero()).checked_sub(s).ok()?;
    match c.sign_real().ok()? {
        Ordering::Greater => Some(m3_trig_eq_values::principal_angle(FuncKind::Sin, s)),
        Ordering::Equal => match s.sign_real().ok()? {
            Ordering::Greater => Some(pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?)),
            Ordering::Less => Some(pi_expr(
                &Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()?,
            )),
            Ordering::Equal => None,
        },
        Ordering::Less => {
            let alpha = m3_trig_eq_values::principal_angle(FuncKind::Sin, &neg_s);
            let shifted = match s.sign_real().ok()? {
                Ordering::Less => Expr::add(vec![neg_expr(pi), alpha]),
                _ => Expr::add(vec![pi, alpha]),
            };
            canon(&shifted).ok()
        }
    }
}
