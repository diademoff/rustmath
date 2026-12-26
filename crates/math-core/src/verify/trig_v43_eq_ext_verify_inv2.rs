//! Independent TCB verification for two-term inverse-trig equations
//! `a * inv1(u(x)) + b * inv2(v(x)) = c * pi`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use crate::verify::{eval, exact_eval, interval_scan, trig_equiv_angles};

use super::super::common::{
    diff_expr, flatten_mul, pi_expr, rat_to_ast, tcb_const_surd, tcb_expand_sum,
    tcb_fold_const_trig, tcb_pi_multiple, within_unit,
};
use super::linear_rat_tcb;

type InvTerm = (i64, FuncKind, Expr);

/// Independently derives exact roots of `a*inv1(u) + b*inv2(v) = c*pi`.
pub(super) fn expected_two_term_roots(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    let ((a, k1, u), (b, k2, v), target_pi) = parse_two_terms(left, right, var)?;
    let pe = two_term_poly_tcb(a, k1, &u, b, k2, &v, &target_pi)
        .or_else(|| two_term_poly_tcb(b, k2, &v, a, k1, &u, &target_pi))?;
    let poly = UniPoly::from_expr(&pe, var).ok()??;
    if poly.is_zero() || poly.degree().is_none_or(|d| d > 4) {
        return None;
    }
    let mut out = Vec::new();
    for x in interval_scan::roots_of(&poly)? {
        let uv = exact_eval::eval_at_point(&u, var, &x)?;
        let vv = exact_eval::eval_at_point(&v, var, &x)?;
        if !within_unit(&uv) || !within_unit(&vv) {
            continue;
        }
        let s1 = trig_equiv_angles::special_value(k1, &uv.to_expr())?;
        let s2 = trig_equiv_angles::special_value(k2, &vv.to_expr())?;
        let a1 = tcb_pi_multiple(&s1)?;
        let a2 = tcb_pi_multiple(&s2)?;
        let sum = a1
            .checked_mul(&Rat::from_i64(a))
            .ok()?
            .checked_add(&a2.checked_mul(&Rat::from_i64(b)).ok()?)
            .ok()?;
        let xe = x.to_expr();
        if sum == target_pi && !out.iter().any(|p: &Expr| eval::eval_diff_is_zero(p, &xe)) {
            out.push(xe);
        }
    }
    Some(out)
}

fn parse_two_terms(left: &Expr, right: &Expr, var: &SymbolId) -> Option<(InvTerm, InvTerm, Rat)> {
    let items = tcb_expand_sum(&tcb_fold_const_trig(&diff_expr(left, right)), 0)?;
    let (mut c_pi, mut terms) = (Rat::zero(), Vec::new());
    for item in items {
        if item.free_symbols().is_empty() {
            c_pi = c_pi.checked_add(&tcb_pi_multiple(&item)?).ok()?;
            continue;
        }
        let mut fs = Vec::new();
        flatten_mul(&item, &mut fs);
        let (mut c, mut f) = (1i64, None);
        for x in fs {
            if let Some(r) = exact_eval::constant_rational(&x) {
                let n = r.is_integer().then(|| r.numer().to_i64()).flatten()?;
                c = c.checked_mul(n)?;
            } else if f.is_none()
                && let Expr::Func(k @ (FuncKind::Asin | FuncKind::Acos), a) = x
                && a.len() == 1
            {
                linear_rat_tcb(&a[0], var)?;
                f = Some((k, a[0].clone()));
            } else {
                return None;
            }
        }
        let (k, u) = f?;
        if !matches!(c.abs(), 1 | 2) {
            return None;
        }
        terms.push((c, k, u));
    }
    if terms.len() != 2 {
        return None;
    }
    let second = terms.pop()?;
    let first = terms.pop()?;
    Some((first, second, c_pi.neg_val()))
}

fn two_term_poly_tcb(
    a: i64,
    k1: FuncKind,
    u: &Expr,
    mut b: i64,
    mut k2: FuncKind,
    v: &Expr,
    c_pi: &Rat,
) -> Option<Expr> {
    let mut target = c_pi.clone();
    if b.abs() == 1 && k2 == FuncKind::Asin {
        let shift = Rat::new(Int::from_i64(b), Int::from_i64(2)).ok()?;
        target = target.checked_sub(&shift).ok()?;
        (b, k2) = (-b, FuncKind::Acos);
    }
    let c2 = cos_scaled_tcb(b, k2, v)?;
    let ang = pi_expr(&target);
    let sc = tcb_const_surd(&trig_equiv_angles::special_value(FuncKind::Sin, &ang)?)?;
    let cc = tcb_const_surd(&trig_equiv_angles::special_value(FuncKind::Cos, &ang)?)?;
    let (poly_p, rad_c, extra_u2) = rhs_decomp_tcb(a, k1, u, &sc, &cc)?;
    if !rad_c.b().is_zero() {
        return None;
    }
    let lhs = Expr::add(vec![c2, Expr::mul(vec![Expr::int(-1), poly_p])]);
    if rad_c.is_zero() {
        return Some(lhs);
    }
    let one_m_u2 = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), Expr::pow(u.clone(), Expr::int(2))]),
    ]);
    let mut rad_term = vec![Expr::int(-1), rat_to_ast(rad_c.a()), one_m_u2];
    if extra_u2 {
        rad_term.push(Expr::pow(u.clone(), Expr::int(2)));
    }
    Some(Expr::add(vec![
        Expr::pow(lhs, Expr::int(2)),
        Expr::mul(rad_term),
    ]))
}

fn cos_scaled_tcb(b: i64, k: FuncKind, e: &Expr) -> Option<Expr> {
    let sq = |s: i64| {
        Expr::add(vec![
            Expr::int(s),
            Expr::mul(vec![Expr::int(-2 * s), Expr::pow(e.clone(), Expr::int(2))]),
        ])
    };
    match (b.abs(), k) {
        (1, FuncKind::Acos) => Some(e.clone()),
        (2, FuncKind::Asin) => Some(sq(1)),
        (2, FuncKind::Acos) => Some(sq(-1)),
        _ => None,
    }
}

fn rhs_decomp_tcb(
    a: i64,
    k1: FuncKind,
    u: &Expr,
    sc: &QuadSurd,
    cc: &QuadSurd,
) -> Option<(Expr, QuadSurd, bool)> {
    match (a, k1) {
        (1 | -1, FuncKind::Asin) if sc.b().is_zero() => {
            let coef = sc.a().checked_mul(&Rat::from_i64(a)).ok()?;
            Some((
                Expr::mul(vec![rat_to_ast(&coef), u.clone()]),
                cc.checked_mul(cc).ok()?,
                false,
            ))
        }
        (1 | -1, FuncKind::Acos) if cc.b().is_zero() => Some((
            Expr::mul(vec![rat_to_ast(cc.a()), u.clone()]),
            sc.checked_mul(sc).ok()?,
            false,
        )),
        (2 | -2, FuncKind::Asin | FuncKind::Acos) if cc.b().is_zero() => {
            let c1 = cos_scaled_tcb(2, k1, u)?;
            let four = QuadSurd::from_rat(&Rat::from_i64(4));
            let rc = sc.checked_mul(sc).ok()?.checked_mul(&four).ok()?;
            Some((Expr::mul(vec![rat_to_ast(cc.a()), c1]), rc, true))
        }
        _ => None,
    }
}
