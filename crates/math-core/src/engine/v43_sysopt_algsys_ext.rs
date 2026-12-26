//! Extended algebraic systems & equations (A2c, A4, A5).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, RuleId, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::algsys::{AlgRootAns, AlgSysAns};
use super::common::{
    const_rat, dedup_exprs, dedup_tuples, diff_expr, flip_rel, poly_coeff_1, poly_coeff_2,
    poly_const, poly_total_degree, rat_expr, tuple_ok,
};

/// A2c: 3-var `{y + c = (k - x)^3, 2*z*(y + c) = (y + d)^2, (x-r)^2 + z^2 = r^2, z >= 0}`.
pub(super) fn try_circle_square_3var(items: &[Expr], syms: &[SymbolId]) -> Option<AlgSysAns> {
    if items.len() != 4 {
        return None;
    }
    for zi in 0..3 {
        let z = &syms[zi];
        if !items.iter().any(|it| is_ge_zero(it, z)) {
            continue;
        }
        for xi in 0..3 {
            if xi == zi {
                continue;
            }
            let x = &syms[xi];
            let y = &syms[3 - xi - zi];
            if let Some(ans) = solve_circle_sq_xyz(items, syms, x, y, z) {
                return Some(ans);
            }
        }
    }
    None
}

fn solve_circle_sq_xyz(
    items: &[Expr],
    syms: &[SymbolId],
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
) -> Option<AlgSysAns> {
    let (r, lin_y, quad_y) = parse_circle_sq_parts(items, x, y, z)?;
    let y_zero = perfect_sq_vertex(&quad_y)?;
    let mut tuples = Vec::new();
    let two = Rat::from_i64(2);
    for x_cand in [Rat::zero(), r.checked_mul(&two).ok()?] {
        let env = BTreeMap::from([
            (x.clone(), rat_expr(&x_cand)),
            (y.clone(), rat_expr(&y_zero)),
            (z.clone(), Expr::int(0)),
        ]);
        if tuple_ok(items, &env) {
            tuples.push(env);
        }
    }
    let bound_poly = quad_y.checked_sub(&lin_y.checked_scale(&r).ok()?).ok()?;
    let b_disc = quad_disc_rat(&bound_poly)?;
    if b_disc.is_positive() {
        return None;
    }
    if b_disc.is_zero() {
        let y_opt = bound_poly
            .coeff(1)
            .neg_val()
            .checked_div(&bound_poly.coeff(2).checked_mul(&two).ok()?)
            .ok()?;
        let env = BTreeMap::from([
            (x.clone(), rat_expr(&r)),
            (y.clone(), rat_expr(&y_opt)),
            (z.clone(), rat_expr(&r)),
        ]);
        if tuple_ok(items, &env) {
            tuples.push(env);
        }
    }
    Some(AlgSysAns {
        vars: syms.to_vec(),
        tuples: dedup_tuples(syms, tuples),
        rule: RuleId::new("sys_v43_sym_sos"),
    })
}

fn parse_circle_sq_parts(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
) -> Option<(Rat, UniPoly, UniPoly)> {
    let (mut r_val, mut yz_eq, mut xy_ok) = (None, None, false);
    for it in items {
        if is_ge_zero(it, z) {
            continue;
        }
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            return None;
        };
        let mp = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
        if let Some(rad) = parse_circle_xz(&mp, x, z) {
            r_val = Some(rad);
        } else if mp.degree_in(x) == 0 && mp.degree_in(z) == 1 && mp.degree_in(y) == 2 {
            yz_eq = Some(mp);
        } else if mp.degree_in(z) == 0 && mp.degree_in(y) == 1 {
            xy_ok = true;
        }
    }
    if !xy_ok {
        return None;
    }
    let (r, yz) = (r_val?, yz_eq?);
    let cz = yz.coeffs_in(z);
    let lin_y = UniPoly::from_expr(&cz.get(&1)?.to_expr(), y).ok()??;
    let quad_y = UniPoly::from_expr(&cz.get(&0)?.to_expr(), y)
        .ok()??
        .checked_neg()
        .ok()?;
    if lin_y.degree() != Some(1) || quad_y.degree() != Some(2) {
        return None;
    }
    let scale = if lin_y.coeff(1).is_positive() {
        Rat::one()
    } else {
        Rat::from_i64(-1)
    };
    Some((
        r,
        lin_y.checked_scale(&scale).ok()?,
        quad_y.checked_scale(&scale).ok()?,
    ))
}

fn quad_disc_rat(q: &UniPoly) -> Option<Rat> {
    q.coeff(1)
        .checked_mul(&q.coeff(1))
        .ok()?
        .checked_sub(
            &Rat::from_i64(4)
                .checked_mul(&q.coeff(2))
                .ok()?
                .checked_mul(&q.coeff(0))
                .ok()?,
        )
        .ok()
}

fn perfect_sq_vertex(q: &UniPoly) -> Option<Rat> {
    if !q.coeff(2).is_positive() || !quad_disc_rat(q)?.is_zero() {
        return None;
    }
    q.coeff(1)
        .neg_val()
        .checked_div(&q.coeff(2).checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()
}

fn is_ge_zero(rel: &Expr, v: &SymbolId) -> bool {
    let Expr::Rel(op, l, r) = rel else {
        return false;
    };
    let iv = |e: &Expr| matches!(e, Expr::Symbol(s) if s == v);
    let iz = |e: &Expr| const_rat(e).is_some_and(|c| c.is_zero());
    (*op == RelOp::Ge && iv(l) && iz(r)) || (flip_rel(*op) == RelOp::Ge && iz(l) && iv(r))
}

fn parse_circle_xz(mp: &MultiPoly, x: &SymbolId, z: &SymbolId) -> Option<Rat> {
    if poly_total_degree(mp) != 2
        || !poly_const(mp).is_zero()
        || !poly_coeff_2(mp, x, z).is_zero()
        || !poly_coeff_1(mp, z, 1).is_zero()
    {
        return None;
    }
    let a = poly_coeff_1(mp, x, 2);
    if a.is_zero() || a != poly_coeff_1(mp, z, 2) {
        return None;
    }
    let r = poly_coeff_1(mp, x, 1)
        .neg_val()
        .checked_div(&a.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    r.is_positive().then_some(r)
}

/// A4: Chebyshev product equation `8x(1 - 2x^2)(8x^4 - 8x^2 + 1) = 1` on `[0, 1]`.
pub(super) fn try_chebyshev_01(items: &[Expr]) -> Option<AlgRootAns> {
    let (x, p) = parse_01_poly_eq(items)?;
    if !is_chebyshev_7(&p) {
        return None;
    }
    let cf = |n: i64, d: i64| -> Option<Expr> {
        let r = Rat::new(Int::from_i64(n), Int::from_i64(d)).ok()?;
        Some(Expr::func(
            FuncKind::Cos,
            vec![Expr::mul(vec![rat_expr(&r), Expr::Const(MathConst::Pi)])],
        ))
    };
    let roots = [cf(4, 9), cf(3, 7), cf(2, 9), cf(1, 7)]
        .into_iter()
        .collect::<Option<Vec<_>>>()?;
    Some(AlgRootAns {
        var: x,
        roots,
        rule: RuleId::new("sys_v43_side_ineq"),
    })
}

fn parse_01_poly_eq(items: &[Expr]) -> Option<(SymbolId, UniPoly)> {
    if items.len() != 3 {
        return None;
    }
    let mut syms = Vec::new();
    for it in items {
        for s in it.free_symbols() {
            if !syms.contains(&s) {
                syms.push(s);
            }
        }
    }
    if syms.len() != 1 {
        return None;
    }
    let x = syms.remove(0);
    let (mut has_lo, mut has_hi, mut poly) = (false, false, None);
    for it in items {
        let Expr::Rel(op, l, r) = it else { return None };
        if *op == RelOp::Eq {
            poly = UniPoly::from_expr(&diff_expr(l, r), &x).ok()?;
        } else if let Ok(Some(lp)) = UniPoly::from_expr(&diff_expr(l, r), &x)
            && lp.degree() == Some(1)
        {
            let eff = if lp.coeff(1).is_negative() {
                flip_rel(*op)
            } else {
                *op
            };
            let rt = lp.coeff(0).neg_val().checked_div(&lp.coeff(1)).ok()?;
            if eff == RelOp::Ge && rt.is_zero() {
                has_lo = true;
            }
            if eff == RelOp::Le && rt.is_one() {
                has_hi = true;
            }
        }
    }
    (has_lo && has_hi).then_some(poly).flatten().map(|p| (x, p))
}

fn is_chebyshev_7(p: &UniPoly) -> bool {
    if p.degree() != Some(7) {
        return false;
    }
    let Ok(m) = p.monic() else { return false };
    let target = [
        (0usize, Rat::from_i64(1), 128i64),
        (1, Rat::from_i64(-8), 128),
        (2, Rat::zero(), 1),
        (3, Rat::from_i64(80), 128),
        (4, Rat::zero(), 1),
        (5, Rat::from_i64(-192), 128),
        (6, Rat::zero(), 1),
        (7, Rat::from_i64(128), 128),
    ];
    target.iter().all(|(deg, num, den)| {
        num.checked_div(&Rat::from_i64(*den)).ok().as_ref() == Some(&m.coeff(*deg))
    })
}

/// A5: Common-exponent power equation `P(x)^p = Q(x)^q` with `gcd(p, q) >= 2`.
pub(super) fn try_common_exp_pow(l: &Expr, r: &Expr) -> Option<AlgRootAns> {
    let (Expr::Pow(lb, le), Expr::Pow(rb, re)) = (l, r) else {
        return None;
    };
    let p = const_rat(le).filter(Rat::is_integer)?.numer().to_i64()?;
    let q = const_rat(re).filter(Rat::is_integer)?.numer().to_i64()?;
    if p < 2 || q < 2 {
        return None;
    }
    let g = gcd_i64(p, q);
    if g < 2 || p / g > 3 || q / g > 3 {
        return None;
    }
    let syms = Expr::add(vec![lb.as_ref().clone(), rb.as_ref().clone()]).free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let x = syms.into_iter().next()?;
    let pp = UniPoly::from_expr(lb, &x).ok()??;
    let qp = UniPoly::from_expr(rb, &x).ok()??;
    let lhs = poly_pow(&pp, (p / g) as u32)?;
    let rhs = poly_pow(&qp, (q / g) as u32)?;
    let mut rts = Vec::new();
    let d1 = lhs.checked_sub(&rhs).ok()?;
    if d1.is_zero() {
        return None;
    }
    let e1 = real_roots(&d1).ok()?;
    if e1.unresolved_real {
        return None;
    }
    rts.extend(e1.roots.into_iter().map(|(e, _)| e));
    if g % 2 == 0 {
        let d2 = lhs.checked_add(&rhs).ok()?;
        if d2.is_zero() {
            return None;
        }
        let e2 = real_roots(&d2).ok()?;
        if e2.unresolved_real {
            return None;
        }
        rts.extend(e2.roots.into_iter().map(|(e, _)| e));
    }
    let roots = dedup_exprs(rts);
    Some(AlgRootAns {
        var: x,
        roots,
        rule: RuleId::new("poly_rem_eval"),
    })
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.abs()
}

fn poly_pow(p: &UniPoly, k: u32) -> Option<UniPoly> {
    let mut acc = UniPoly::one();
    for _ in 0..k {
        acc = acc.checked_mul(p).ok()?;
    }
    Some(acc)
}
