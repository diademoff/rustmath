//! Independent TCB verifier for v4.3.0 univariate radical equation fallback routes:
//! 1. Complementary fourth-root sums: `root(4, A(x)) +/- root(4, B(x)) = c` (`A + B = S`).
//! 2. Cube-root sums: `c1*root(3, A) + c2*root(3, B) = c` or `= c3*root(3, C)`.
//! 3. Quadratic radical substitution: `P(x) + c*sqrt(Q(x)) = d` (`P = alpha*Q + beta`).
//! 4. Nested conjugate radical sums: `sqrt(A + B*sqrt(C)) +/- sqrt(A - B*sqrt(C)) = d`.
#![forbid(unsafe_code)]

#[path = "rad_eq_v43_verify_routes.rs"]
mod routes;

use core::cmp::Ordering;

use crate::ast::{Answer, BaseSet, Completeness, Expr, FuncKind, RelOp, Step, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use self::routes::{expected_cube_root_sum, expected_nested_conj_sum, expected_quad_rad_subst};
use super::interval_scan::{roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{exact_eval, sturm};

/// Verifies `RootIsolation` or `NoSolutionProof` steps produced by `rad_eq_v43`.
pub(crate) fn check(ctx: &VerificationContext<'_>, _step: &Step) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return false;
    };
    let syms = ctx.original_problem.free_symbols();
    let Some(var) = (ctx.active_domain.base_set == BaseSet::Real && syms.len() == 1)
        .then(|| syms.into_iter().next())
        .flatten()
    else {
        return false;
    };
    let hints = claimed_hints(ctx);
    expected_fourth_root_sum(left, right, &var, &hints)
        .or_else(|| expected_cube_root_sum(left, right, &var, &hints))
        .or_else(|| expected_quad_rad_subst(left, right, &var, &hints))
        .or_else(|| expected_nested_conj_sum(left, right, &var, &hints))
        .is_some_and(|exp| match_expected(ctx, exp))
}

fn claimed_hints(ctx: &VerificationContext<'_>) -> Vec<QuadSurd> {
    let mut out = Vec::new();
    let Some(Answer::RootSet { roots, .. }) = ctx.answer else {
        return out;
    };
    for r in roots {
        if let Some(q) = exact_eval::constant_expr_value(&r.expr) {
            if !q.b().is_zero()
                && let Ok(conj) = QuadSurd::new(q.a().clone(), q.b().neg_val(), q.d().clone())
                && !out.contains(&conj)
            {
                out.push(conj);
            }
            if !out.contains(&q) {
                out.push(q);
            }
        }
    }
    out
}

fn hint_min_poly(h: &QuadSurd) -> Option<UniPoly> {
    if h.b().is_zero() {
        return UniPoly::from_coeffs(vec![h.a().neg_val(), Rat::one()]).ok();
    }
    let a2 = h.a().checked_mul(h.a()).ok()?;
    let b2d = h
        .b()
        .checked_mul(h.b())
        .ok()?
        .checked_mul(&Rat::from_int(h.d().clone()))
        .ok()?;
    let c1 = h.a().checked_mul(&Rat::from_i64(-2)).ok()?;
    UniPoly::from_coeffs(vec![a2.checked_sub(&b2d).ok()?, c1, Rat::one()]).ok()
}

pub(super) fn certified_roots(poly: &UniPoly, hints: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return None;
    }
    let count = sturm::real_root_count(poly).ok()?;
    if count == 0 {
        return Some(Vec::new());
    }
    if let Some(rs) = roots_of(poly)
        && rs.len() == count
    {
        return Some(rs);
    }
    let (mut rem, mut found) = (poly.clone(), Vec::new());
    for h in hints {
        if !rem.eval_surd(h).is_ok_and(|v| v.is_zero()) {
            continue;
        }
        found.push(h.clone());
        if !h.b().is_zero()
            && let Ok(conj) = QuadSurd::new(h.a().clone(), h.b().neg_val(), h.d().clone())
        {
            found.push(conj);
        }
        if let Some(mp) = hint_min_poly(h) {
            while rem.degree() >= mp.degree() {
                let Ok((q, r)) = rem.checked_div_rem(&mp) else {
                    break;
                };
                if !r.is_zero() {
                    break;
                }
                rem = q;
            }
        }
    }
    if let Some(rs) = roots_of(&rem) {
        found.extend(rs);
    }
    let unique = sorted_critical(found)?;
    (unique.len() == count).then_some(unique)
}

fn match_expected(ctx: &VerificationContext<'_>, expected: Vec<QuadSurd>) -> bool {
    let Some(expected) = sorted_critical(expected) else {
        return false;
    };
    match ctx.answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => expected.is_empty(),
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }) if roots.len() == expected.len() && roots.iter().all(|r| r.multiplicity == 1) => roots
            .iter()
            .map(|r| exact_eval::constant_expr_value(&r.expr))
            .collect::<Option<Vec<_>>>()
            .and_then(sorted_critical)
            .is_some_and(|got| got == expected),
        _ => false,
    }
}

pub(super) fn flatten_signed(
    e: &Expr,
    sc: &Rat,
    depth: usize,
    out: &mut Vec<(Rat, Expr)>,
) -> Option<()> {
    if depth > 32 {
        return None;
    }
    if let Expr::Add(xs) = e {
        return xs
            .iter()
            .try_for_each(|x| flatten_signed(x, sc, depth + 1, out));
    }
    if let Expr::Mul(xs) = e {
        let (mut k, mut ys_opt, mut ok) = (Rat::one(), None, true);
        for x in xs {
            if let Some(r) = exact_eval::constant_rational(x) {
                k = k.checked_mul(&r).ok()?;
            } else if let Expr::Add(ys) = x
                && ys_opt.is_none()
            {
                ys_opt = Some(ys.as_slice());
            } else {
                ok = false;
                break;
            }
        }
        if ok && let Some(ys) = ys_opt {
            let next = sc.checked_mul(&k).ok()?;
            return ys
                .iter()
                .try_for_each(|y| flatten_signed(y, &next, depth + 1, out));
        }
    }
    out.push((sc.clone(), e.clone()));
    Some(())
}

pub(super) fn collect_diff_terms(left: &Expr, right: &Expr) -> Option<Vec<(Rat, Expr)>> {
    let mut out = Vec::new();
    flatten_signed(left, &Rat::one(), 0, &mut out)?;
    flatten_signed(right, &Rat::from_i64(-1), 0, &mut out)?;
    Some(out)
}

pub(super) fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        other => out.push(other),
    }
}

pub(super) fn nth_root_node(expr: &Expr, deg: i64) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if deg == 2 && a.len() == 1 => Some(a[0].clone()),
        Expr::Func(FuncKind::Root, a)
            if a.len() == 2 && exact_eval::as_int(&a[0]).and_then(|v| v.to_i64()) == Some(deg) =>
        {
            Some(a[1].clone())
        }
        Expr::Pow(b, e)
            if exact_eval::constant_rational(e)
                .is_some_and(|r| r.numer().is_one() && r.denom().to_i64() == Some(deg)) =>
        {
            Some(b.as_ref().clone())
        }
        _ => None,
    }
}

pub(super) fn scaled_var_root(expr: &Expr, var: &SymbolId, deg: i64) -> Option<(Rat, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut rad) = (Rat::one(), None);
    for f in factors {
        if let Some(r) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if rad.is_none()
            && let Some(r) = nth_root_node(f, deg)
            && r.free_symbols().contains(var)
        {
            rad = Some(r);
        } else {
            return None;
        }
    }
    (!coeff.is_zero()).then_some((coeff, rad?))
}

fn parse_fourth_root_sum(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(UniPoly, UniPoly, i64, Rat, Rat)> {
    let (mut roots, mut c_sum) = (Vec::new(), Rat::zero());
    for (sc, term) in collect_diff_terms(left, right)? {
        if let Some((c, rad)) = scaled_var_root(&term, var, 4) {
            roots.push((sc.checked_mul(&c).ok()?, rad));
        } else if term.free_symbols().is_empty() {
            c_sum = c_sum
                .checked_add(
                    &sc.checked_mul(&exact_eval::constant_rational(&term)?)
                        .ok()?,
                )
                .ok()?;
        } else {
            return None;
        }
    }
    if roots.len() != 2 {
        return None;
    }
    let ((c2, b_e), (c1, a_e)) = (roots.pop()?, roots.pop()?);
    let sign = if c1 == c2 {
        1
    } else if c1 == c2.neg_val() {
        -1
    } else {
        return None;
    };
    let c = c_sum.neg_val().checked_div(&c1).ok()?;
    let (pa, pb) = (
        UniPoly::from_expr(&a_e, var).ok()??,
        UniPoly::from_expr(&b_e, var).ok()??,
    );
    if pa.degree().is_none_or(|d| d == 0 || d > 2) || pb.degree().is_none_or(|d| d == 0 || d > 2) {
        return None;
    }
    let sum_ab = pa.checked_add(&pb).ok()?;
    sum_ab
        .degree()
        .is_none_or(|d| d == 0)
        .then(|| (pa, pb, sign, c, sum_ab.coeff(0)))
}

fn expected_fourth_root_sum(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<Vec<QuadSurd>> {
    let (pa, pb, sign, c, s_const) = parse_fourth_root_sum(left, right, var)?;
    if s_const.is_negative() || (sign == 1 && c.is_negative()) {
        return Some(Vec::new());
    }
    let c2 = c.checked_mul(&c).ok()?;
    let lin_y = Rat::from_i64(-4 * sign).checked_mul(&c2).ok()?;
    let const_y = c2.checked_mul(&c2).ok()?.checked_sub(&s_const).ok()?;
    let y_poly = UniPoly::from_coeffs(vec![const_y, lin_y, Rat::from_i64(2)]).ok()?;
    let max_s = QuadSurd::from_rat(&c2.checked_div(&Rat::from_i64(4)).ok()?);
    let (prod, mut kept) = (pa.checked_mul(&pb).ok()?, Vec::new());
    for y in certified_roots(&y_poly, &[])? {
        if y.sign_real().ok()? == Ordering::Less
            || (sign == 1 && y.cmp_real(&max_s).ok()? == Ordering::Greater)
        {
            continue;
        }
        if !y.b().is_zero() {
            return None;
        }
        let x_poly = prod
            .checked_sub(&UniPoly::constant(y.a().checked_pow(4).ok()?))
            .ok()?;
        for pt in certified_roots(&x_poly, hints)? {
            let (va, vb) = (pa.eval_surd(&pt).ok()?, pb.eval_surd(&pt).ok()?);
            if va.sign_real().ok()? == Ordering::Less || vb.sign_real().ok()? == Ordering::Less {
                continue;
            }
            if sign == -1 && va.checked_sub(&vb).ok()?.sign_real().ok()? != c.cmp(&Rat::zero()) {
                continue;
            }
            kept.push(pt);
        }
    }
    Some(kept)
}
