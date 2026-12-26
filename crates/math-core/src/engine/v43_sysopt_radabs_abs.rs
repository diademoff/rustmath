//! Piecewise-`abs`, mixed `abs`/radical, and `abs`+exp 1-var & 2-var systems (RA5).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Bound, Expr, FuncKind, Interval, RelOp, RuleId, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    clean, const_rat, dedup_tuples, diff_expr, flatten_items, flip_rel, intersect_intervals,
    poly_coeff_1, poly_coeff_2, poly_const, poly_total_degree, rat_expr, solve_poly_ineq,
    solve_quad_rat, tuple_ok,
};
use super::radabs::RadSysAns;

pub(super) struct AbsIvAns {
    pub(super) var: SymbolId,
    pub(super) intervals: Vec<Interval>,
}

/// RA5a: 1-var systems mixing `|x-a|+|x-b|=|b-a|`, `|A|=A`, poly ineq, and single-base exp ineq.
pub(super) fn try_solve_abs_1var_iv(input: &Expr) -> Option<AbsIvAns> {
    let Expr::System(raw) = input else {
        return None;
    };
    let items = flatten_items(raw);
    let syms: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    if items.len() < 2 || syms.len() != 1 {
        return None;
    }
    let x = &syms[0];
    let mut cur = vec![Interval::all_reals()];
    let mut has_abs_eq = false;
    for item in &items {
        let ivs = if let Some(iv) = parse_abs_segment_eq(item, x) {
            has_abs_eq = true;
            iv
        } else if let Some(iv) = parse_abs_self_eq(item, x) {
            has_abs_eq = true;
            iv
        } else if let Some(iv) = parse_poly_ineq_1var(item, x) {
            iv
        } else {
            parse_single_base_exp_ineq(item, x)?
        };
        cur = intersect_intervals(&cur, &ivs)?;
    }
    has_abs_eq.then_some(AbsIvAns {
        var: x.clone(),
        intervals: cur,
    })
}

fn parse_abs_segment_eq(rel: &Expr, x: &SymbolId) -> Option<Vec<Interval>> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    for (sum_e, rhs_e) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        let Expr::Add(ts) = sum_e else { continue };
        if ts.len() != 2 {
            continue;
        }
        let (a1, b1) = abs_linear_1var(&ts[0], x)?;
        let (a2, b2) = abs_linear_1var(&ts[1], x)?;
        if a1.abs() != a2.abs() || a1.is_zero() {
            continue;
        }
        let r1 = b1.neg_val().checked_div(&a1).ok()?;
        let r2 = b2.neg_val().checked_div(&a2).ok()?;
        let span = a1
            .abs()
            .checked_mul(&r1.checked_sub(&r2).ok()?.abs())
            .ok()?;
        let rhs = const_rat(rhs_e)?;
        if rhs != span {
            continue;
        }
        let (lo, hi) = if r1 <= r2 { (r1, r2) } else { (r2, r1) };
        return Some(vec![
            Interval::new(Bound::closed(rat_expr(&lo)), Bound::closed(rat_expr(&hi))).ok()?,
        ]);
    }
    None
}

pub(super) fn abs_linear_1var(e: &Expr, x: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Func(FuncKind::Abs, a) = e else {
        return None;
    };
    if a.len() != 1 {
        return None;
    }
    let p = UniPoly::from_expr(&a[0], x).ok()??;
    (p.degree() == Some(1)).then(|| (p.coeff(1), p.coeff(0)))
}

fn parse_abs_self_eq(rel: &Expr, x: &SymbolId) -> Option<Vec<Interval>> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    for (abs_side, plain_side) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        let Expr::Func(FuncKind::Abs, a) = abs_side else {
            continue;
        };
        if a.len() != 1 || &a[0] != plain_side {
            continue;
        }
        if let Ok(Some(p)) = UniPoly::from_expr(plain_side, x) {
            return solve_poly_ineq(&p, RelOp::Ge);
        }
        if let Some((rad, c)) = parse_sqrt_minus_const(plain_side, x) {
            let dom = solve_poly_ineq(&rad, RelOp::Ge)?;
            if !c.is_positive() {
                return Some(dom);
            }
            let c2 = UniPoly::constant(c.checked_mul(&c).ok()?);
            let sq = solve_poly_ineq(&rad.checked_sub(&c2).ok()?, RelOp::Ge)?;
            return intersect_intervals(&dom, &sq);
        }
    }
    None
}

fn parse_sqrt_minus_const(e: &Expr, x: &SymbolId) -> Option<(UniPoly, Rat)> {
    let Expr::Add(ts) = e else { return None };
    let (mut rad, mut c) = (None, Rat::zero());
    for t in ts {
        if let Some(r) = const_rat(t) {
            c = c.checked_add(&r).ok()?;
        } else if rad.is_none()
            && let Expr::Func(FuncKind::Sqrt, a) = t
            && a.len() == 1
        {
            rad = UniPoly::from_expr(&a[0], x).ok()?;
        } else {
            return None;
        }
    }
    Some((rad?, c.neg_val()))
}

fn parse_poly_ineq_1var(rel: &Expr, x: &SymbolId) -> Option<Vec<Interval>> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let p = UniPoly::from_expr(&diff_expr(l, r), x).ok()??;
    solve_poly_ineq(&p, *op)
}

fn parse_single_base_exp_ineq(rel: &Expr, x: &SymbolId) -> Option<Vec<Interval>> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    for base in [2i64, 3, 5, 7, 10] {
        let b = Rat::from_i64(base);
        let Some(el) = as_base_power_poly(l, &b, x) else {
            continue;
        };
        let Some(er) = as_base_power_poly(r, &b, x) else {
            continue;
        };
        return solve_poly_ineq(&el.checked_sub(&er).ok()?, *op);
    }
    None
}

fn as_base_power_poly(e: &Expr, base: &Rat, x: &SymbolId) -> Option<UniPoly> {
    if e.free_symbols().is_empty() {
        return Some(UniPoly::constant(const_log_base(e, base)?));
    }
    match e {
        Expr::Pow(b, ex) if b.free_symbols().is_empty() => {
            let k = const_log_base(b, base)?;
            let p = UniPoly::from_expr(ex, x).ok()??;
            p.checked_scale(&k).ok()
        }
        Expr::Mul(xs) => {
            let mut acc = UniPoly::zero();
            for item in xs {
                let term = as_base_power_poly(item, base, x)?;
                acc = acc.checked_add(&term).ok()?;
            }
            Some(acc)
        }
        _ => None,
    }
}

pub(super) fn const_log_base(e: &Expr, base: &Rat) -> Option<Rat> {
    if let Some(r) = const_rat(e) {
        return rat_log_int(&r, base);
    }
    match e {
        Expr::Pow(b, ex) => const_log_base(b, base)?.checked_mul(&const_rat(ex)?).ok(),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => const_log_base(&a[0], base)?
            .checked_div(&Rat::from_i64(2))
            .ok(),
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let d = const_rat(&a[0])?;
            (!d.is_zero()).then(|| const_log_base(&a[1], base)?.checked_div(&d).ok())?
        }
        Expr::Mul(xs) => xs.iter().try_fold(Rat::zero(), |acc, x| {
            acc.checked_add(&const_log_base(x, base)?).ok()
        }),
        _ => None,
    }
}

fn rat_log_int(val: &Rat, base: &Rat) -> Option<Rat> {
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

/// RA5b: `{x < 0, y > 0, |y + c/x| + |k + x - y| = k + x + c/x, x^2 + y^2 = R^2}`
/// where `c > 0, k > 0, R^2 + 2c == k^2`.
pub(super) fn try_abs_circle_squeeze(items: &[Expr], syms: &[SymbolId]) -> Option<RadSysAns> {
    if items.len() != 4 {
        return None;
    }
    for &(xi, yi) in &[(0usize, 1usize), (1, 0)] {
        let (x, y) = (&syms[xi], &syms[yi]);
        if let Some(ans) = solve_abs_circle_xy(items, syms, x, y) {
            return Some(ans);
        }
    }
    None
}

fn solve_abs_circle_xy(
    items: &[Expr],
    syms: &[SymbolId],
    x: &SymbolId,
    y: &SymbolId,
) -> Option<RadSysAns> {
    let mut x_neg = false;
    let mut y_pos = false;
    let mut r_sq = None;
    let mut ck = None;
    for item in items {
        if is_var_cmp_zero(item, x, RelOp::Lt) {
            x_neg = true;
        } else if is_var_cmp_zero(item, y, RelOp::Gt) {
            y_pos = true;
        } else if let Some(rr) = parse_circle_origin(item, x, y) {
            r_sq = Some(rr);
        } else if let Some((c, k)) = parse_abs_sum_eq_self(item, x, y) {
            ck = Some((c, k));
        }
    }
    if !(x_neg && y_pos) {
        return None;
    }
    let (r2, (c, k)) = (r_sq?, ck?);
    if !c.is_positive() || !k.is_positive() {
        return None;
    }
    let lhs = r2
        .checked_add(&c.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    let rhs = k.checked_mul(&k).ok()?;
    if lhs != rhs {
        return None;
    }
    let xs = solve_quad_rat(&Rat::one(), &k, &c)?;
    let mut tuples = Vec::new();
    for xv in xs {
        let yv = clean(&Expr::add(vec![xv.clone(), rat_expr(&k)]));
        let env = BTreeMap::from([(x.clone(), xv), (y.clone(), yv)]);
        if tuple_ok(items, &env) {
            tuples.push(env);
        }
    }
    Some(RadSysAns {
        vars: syms.to_vec(),
        tuples: dedup_tuples(syms, tuples),
        rule: RuleId::new("sys_v43_side_ineq"),
    })
}

fn is_var_cmp_zero(rel: &Expr, v: &SymbolId, want: RelOp) -> bool {
    let Expr::Rel(op, l, r) = rel else {
        return false;
    };
    let is_v = |e: &Expr| matches!(e, Expr::Symbol(s) if s == v);
    let is_z = |e: &Expr| const_rat(e).is_some_and(|c| c.is_zero());
    (*op == want && is_v(l) && is_z(r)) || (flip_rel(*op) == want && is_z(l) && is_v(r))
}

fn parse_circle_origin(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Rat> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    let mp = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    if poly_total_degree(&mp) != 2
        || !poly_coeff_2(&mp, x, y).is_zero()
        || !poly_coeff_1(&mp, x, 1).is_zero()
        || !poly_coeff_1(&mp, y, 1).is_zero()
    {
        return None;
    }
    let a = poly_coeff_1(&mp, x, 2);
    if a.is_zero() || a != poly_coeff_1(&mp, y, 2) {
        return None;
    }
    let r2 = poly_const(&mp).neg_val().checked_div(&a).ok()?;
    r2.is_positive().then_some(r2)
}

fn parse_abs_sum_eq_self(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    for (sum_e, rhs_e) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        let Expr::Add(ts) = sum_e else { continue };
        if ts.len() != 2 {
            continue;
        }
        let (Expr::Func(FuncKind::Abs, a1), Expr::Func(FuncKind::Abs, a2)) = (&ts[0], &ts[1])
        else {
            continue;
        };
        if a1.len() != 1 || a2.len() != 1 {
            continue;
        }
        let ab = Expr::add(vec![a1[0].clone(), a2[0].clone()]);
        let cleared = Expr::mul(vec![Expr::Symbol(x.clone()), diff_expr(&ab, rhs_e)]);
        if !MultiPoly::from_expr(&cleared)
            .ok()
            .flatten()
            .is_some_and(|p| p.is_zero())
        {
            continue;
        }
        for (p_a, p_b) in [(&a1[0], &a2[0]), (&a2[0], &a1[0])] {
            let ma = MultiPoly::from_expr(&Expr::mul(vec![Expr::Symbol(x.clone()), p_a.clone()]))
                .ok()??;
            let mb = MultiPoly::from_expr(p_b).ok()??;
            if poly_coeff_2(&ma, x, y) == Rat::one()
                && ma.terms().len() == 2
                && poly_coeff_1(&mb, x, 1) == Rat::one()
                && poly_coeff_1(&mb, y, 1) == Rat::from_i64(-1)
                && poly_total_degree(&mb) == 1
            {
                return Some((poly_const(&ma), poly_const(&mb)));
            }
        }
    }
    None
}
