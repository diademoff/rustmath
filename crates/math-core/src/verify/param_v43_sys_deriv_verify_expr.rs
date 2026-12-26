//! Independent TCB verifier for `Answer::Expr` results: tangent-secant `x`,
//! ellipsoid Schur-complement extrema, and factorable cubic root-set closed-form
//! `Abs` extrema.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::binders::real_exists;
use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, StepKind, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{exact_eval, interval_roots, interval_scan};
use super::num::{VRad, certified_tcb_roots, push_crit, v_const_rat, v_int_to_rat};
use super::parse::{VVarDom, v_func_args, v_parse_binder, v_pick_param};
use super::roots::v_rational_rel_set;
use super::setop::VCard;
use super::subst::{v_eq_multipoly, v_solve_2x2_rat};

/// Independently verifies an `Answer::Expr(claimed)` transform step.
pub(super) fn verify_expr_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
    claimed: &Expr,
) -> Result<Confidence, VerifyFailure> {
    if step.kind != StepKind::Transform
        || step.before != *ctx.original_problem
        || step.after != *claimed
    {
        return Err(VerifyFailure::NonZeroResidual);
    }
    let ok = verify_tangent_secant_x(ctx.original_problem, ctx.target_var, claimed)
        || verify_ellipsoid_ext(ctx.original_problem, claimed)
        || verify_cubic_root_opt(ctx.original_problem, claimed)
        || super::expr_ext::verify_chebyshev_opt(ctx.original_problem, claimed)
        || super::expr_ext::verify_vieta_opt(ctx.original_problem, claimed);
    if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NonZeroResidual)
    }
}

fn verify_tangent_secant_x(problem: &Expr, target: Option<&SymbolId>, claimed: &Expr) -> bool {
    let Expr::System(items) = problem else {
        return false;
    };
    if items.len() != 3 {
        return false;
    }
    let (x, x1, x2) = (
        target.cloned().unwrap_or_else(|| SymbolId::new("x")),
        SymbolId::new("x_1"),
        SymbolId::new("x_2"),
    );
    let has_neq = items.iter().any(|e| {
        matches!(e, Expr::Rel(RelOp::Neq, l, r)
        if (l.as_ref() == &Expr::Symbol(x1.clone()) && r.as_ref() == &Expr::Symbol(x2.clone()))
        || (l.as_ref() == &Expr::Symbol(x2.clone()) && r.as_ref() == &Expr::Symbol(x1.clone())))
    });
    if !has_neq {
        return false;
    }
    let Ok(diff_sym) = MultiPoly::var(x1.clone()).checked_sub(&MultiPoly::var(x2.clone())) else {
        return false;
    };
    let (Some((s, (cx, cs, c0))), Some(got)) = (
        v_extract_secant_eqs(items, &x, &x1, &x2, &diff_sym),
        v_const_rat(claimed),
    ) else {
        return false;
    };
    cs.checked_mul(&s)
        .and_then(|p| p.checked_add(&c0))
        .and_then(|n| n.neg_val().checked_div(&cx))
        .ok()
        == Some(got)
}

fn v_extract_secant_eqs(
    items: &[Expr],
    x: &SymbolId,
    x1: &SymbolId,
    x2: &SymbolId,
    diff_sym: &MultiPoly,
) -> Option<(Rat, (Rat, Rat, Rat))> {
    let (mut sum_val, mut x_eq) = (None, None);
    for it in items {
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            continue;
        };
        let d = Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]);
        let (num, _) = extract_multivar_rational(&d).ok()??;
        let red = num.exact_div_by(diff_sym).ok()??;
        let (Some(c1), Some(c2)) = (
            red.coeffs_in(x1)
                .get(&1)
                .and_then(|m| m.as_constant().cloned()),
            red.coeffs_in(x2)
                .get(&1)
                .and_then(|m| m.as_constant().cloned()),
        ) else {
            continue;
        };
        let c0 = red
            .terms()
            .get(&BTreeMap::new())
            .cloned()
            .unwrap_or_else(Rat::zero);
        if c1 == c2 && red.degree_in(x) == 0 && !c1.is_zero() {
            sum_val = c0.neg_val().checked_div(&c1).ok();
        } else if c1 == c2
            && red.degree_in(x) == 1
            && let Some(cx) = red
                .coeffs_in(x)
                .get(&1)
                .and_then(|m| m.as_constant().cloned())
            && !cx.is_zero()
        {
            x_eq = Some((cx, c1, c0));
        }
    }
    Some((sum_val?, x_eq?))
}

fn verify_ellipsoid_ext(problem: &Expr, claimed: &Expr) -> bool {
    let Some(got) = exact_eval::constant_expr_value(claimed) else {
        return false;
    };
    let (is_min, sb) = match (
        v_func_args(problem, "opt_min", 1),
        v_func_args(problem, "opt_max", 1),
    ) {
        (Some([sb]), None) => (true, sb),
        (None, Some([sb])) => (false, sb),
        _ => return false,
    };
    let Some([xb, ex]) = v_func_args(sb, "set_builder", 2) else {
        return false;
    };
    let Some((x, domain)) = v_parse_binder(xb, None) else {
        return false;
    };
    let Some((yz, eq)) = real_exists(ex) else {
        return false;
    };
    if yz.len() != 2 || yz.contains(&x) {
        return false;
    }
    let Some(mp) = v_eq_multipoly(eq) else {
        return false;
    };
    let Some((q2, q1, q0)) = v_schur_3d(&mp, &x, &yz[0], &yz[1]) else {
        return false;
    };
    let coeffs = [q0, q1, q2].map(|r| QuadSurd::from_rat(&r));
    check_projection(&domain, &coeffs, &got, is_min) == Some(true)
}

fn check_projection(
    domain: &VVarDom,
    coeffs: &[QuadSurd],
    got: &QuadSurd,
    is_min: bool,
) -> Option<bool> {
    let one = QuadSurd::from_rat(&Rat::one());
    let den = std::slice::from_ref(&one);
    let feasible = v_rational_rel_set(coeffs, den, RelOp::Le)?
        .intersect(&domain.eval_at(got, VRad::from_surd)?)?;
    if !feasible.contains(&VRad::from_surd(got.clone()))?
        || (domain.is_int && (!got.b().is_zero() || !got.a().is_integer()))
    {
        return Some(false);
    }
    let cmp = if is_min { RelOp::Lt } else { RelOp::Gt };
    let neg = QuadSurd::from_rat(&Rat::zero()).checked_sub(got).ok()?;
    let better = feasible.intersect(&v_rational_rel_set(&[neg, one.clone()], den, cmp)?)?;
    if domain.is_int {
        Some(better.int_card()? == VCard::Finite(0))
    } else {
        Some(better.is_empty())
    }
}

fn v_schur_3d(mp: &MultiPoly, x: &SymbolId, y: &SymbolId, z: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    if mp.terms().keys().any(|m| {
        m.get(x).copied().unwrap_or(0)
            + m.get(y).copied().unwrap_or(0)
            + m.get(z).copied().unwrap_or(0)
            > 2
            || m.keys().any(|k| k != x && k != y && k != z)
    }) {
        return None;
    }
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let sign = if v_mono_c(mp, x, y, z, 0, 2, 0).is_negative() {
        v_int_to_rat(-1)
    } else {
        Rat::one()
    };
    let s = |ex, ey, ez| v_mono_c(mp, x, y, z, ex, ey, ez).checked_mul(&sign).ok();
    let (a00, a11, a01) = (
        s(0, 2, 0)?,
        s(0, 0, 2)?,
        s(0, 1, 1)?.checked_mul(&half).ok()?,
    );
    let det_a = a00
        .checked_mul(&a11)
        .ok()?
        .checked_sub(&a01.checked_mul(&a01).ok()?)
        .ok()?;
    if !a00.is_positive() || !det_a.is_positive() {
        return None;
    }
    let ma = [[a00, a01.clone()], [a01, a11]];
    let bx = [
        s(1, 1, 0)?.checked_mul(&half).ok()?,
        s(1, 0, 1)?.checked_mul(&half).ok()?,
    ];
    let b0 = [
        s(0, 1, 0)?.checked_mul(&half).ok()?,
        s(0, 0, 1)?.checked_mul(&half).ok()?,
    ];
    let (ux, u0) = (
        v_solve_2x2_rat(ma.clone(), bx.clone())?,
        v_solve_2x2_rat(ma, b0.clone())?,
    );
    let q2 = s(2, 0, 0)?.checked_sub(&v_dot2(&bx, &ux)?).ok()?;
    let q1 = s(1, 0, 0)?
        .checked_sub(&v_dot2(&bx, &u0)?.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    let q0 = s(0, 0, 0)?.checked_sub(&v_dot2(&b0, &u0)?).ok()?;
    q2.is_positive().then_some((q2, q1, q0))
}

fn v_dot2(p: &[Rat; 2], q: &[Rat; 2]) -> Option<Rat> {
    p[0].checked_mul(&q[0])
        .ok()?
        .checked_add(&p[1].checked_mul(&q[1]).ok()?)
        .ok()
}

fn v_mono_c(
    mp: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    ex: u32,
    ey: u32,
    ez: u32,
) -> Rat {
    let mut mon = BTreeMap::new();
    if ex > 0 {
        mon.insert(x.clone(), ex);
    }
    if ey > 0 {
        mon.insert(y.clone(), ey);
    }
    if ez > 0 {
        mon.insert(z.clone(), ez);
    }
    mp.terms().get(&mon).cloned().unwrap_or_else(Rat::zero)
}

/// Independently verifies factorable cubic closed-form `Abs` extrema by verifying exact
/// polynomial factorization AND exact point/cell equality `claimed(a) == opt_i r_i(a)`.
fn verify_cubic_root_opt(problem: &Expr, claimed: &Expr) -> bool {
    let (is_min, sb) = match (
        v_func_args(problem, "opt_min", 1),
        v_func_args(problem, "opt_max", 1),
    ) {
        (Some([sb]), None) => (true, sb),
        (None, Some([sb])) => (false, sb),
        _ => return false,
    };
    let Some([b, eq]) = v_func_args(sb, "set_builder", 2) else {
        return false;
    };
    let Some((x, domain)) = v_parse_binder(b, None) else {
        return false;
    };
    if domain != VVarDom::all_reals() {
        return false;
    }
    let Some(param) = v_pick_param(eq, &x, None, None) else {
        return false;
    };
    let Some(mp) = v_eq_multipoly(eq) else {
        return false;
    };
    let Some(roots) = factor_v_cubic_roots(&mp, &x, &param) else {
        return false;
    };
    let Some(pts) = v_cubic_test_points(&roots, claimed, &param) else {
        return false;
    };
    for pt in &pts {
        let Some(got) = exact_eval::eval_at_point(claimed, &param, pt) else {
            return false;
        };
        let Ok(vals) = roots
            .iter()
            .map(|r| r.eval_surd(pt))
            .collect::<Result<Vec<_>, _>>()
        else {
            return false;
        };
        let Some(exp) = pick_opt_surd(&vals, is_min) else {
            return false;
        };
        if interval_roots::compare_surds(&got, &exp) != Some(Ordering::Equal) {
            return false;
        }
    }
    true
}

fn v_cubic_test_points(
    roots: &[UniPoly; 3],
    claimed: &Expr,
    param: &SymbolId,
) -> Option<Vec<QuadSurd>> {
    let mut crit_p = Vec::new();
    for i in 0..3 {
        for j in (i + 1)..3 {
            if let Ok(d) = roots[i].checked_sub(&roots[j]) {
                push_crit(&mut crit_p, d);
            }
        }
    }
    collect_abs_arg_polys(claimed, param, &mut crit_p);
    let mut crit = Vec::new();
    for cp in &crit_p {
        crit.extend(certified_tcb_roots(cp)?);
    }
    let crit = interval_roots::sorted_critical(crit)?;
    let probes = interval_scan::cell_samples(&crit)?;
    Some(crit.into_iter().chain(probes).collect())
}

fn factor_v_cubic_roots(mp: &MultiPoly, x: &SymbolId, param: &SymbolId) -> Option<[UniPoly; 3]> {
    let cs = mp.coeffs_in(x);
    let c3 = cs.get(&3)?.as_constant()?.clone();
    if mp.degree_in(x) != 3 || c3.is_zero() {
        return None;
    }
    let c2 = cs.get(&2).cloned().unwrap_or_else(MultiPoly::zero);
    let f1 = MultiPoly::var(x.clone())
        .checked_scale(&c3)
        .ok()?
        .checked_add(&c2)
        .ok()?;
    let q = mp.exact_div_by(&f1).ok()??;
    if q.degree_in(x) != 2 || !q.coeffs_in(x).get(&1).is_none_or(MultiPoly::is_zero) {
        return None;
    }
    let nq0 = UniPoly::from_expr(
        &q.coeffs_in(x).get(&0)?.checked_neg().ok()?.to_expr(),
        param,
    )
    .ok()??;
    if nq0.degree() != Some(2) {
        return None;
    }
    let (sa, sc) = (
        nq0.coeff(2).checked_exact_sqrt().ok()??,
        nq0.coeff(0).checked_exact_sqrt().ok()??,
    );
    let two = sa
        .checked_mul(&sc)
        .ok()?
        .checked_mul(&Rat::from_i64(2))
        .ok()?;
    let r2 = if nq0.coeff(1) == two {
        UniPoly::from_coeffs(vec![sc, sa]).ok()?
    } else if nq0.coeff(1) == two.neg_val() {
        UniPoly::from_coeffs(vec![sc.neg_val(), sa]).ok()?
    } else {
        return None;
    };
    let r1 = UniPoly::from_expr(
        &c2.checked_neg()
            .ok()?
            .checked_scale(&c3.checked_recip().ok()?)
            .ok()?
            .to_expr(),
        param,
    )
    .ok()??;
    Some([r1, r2.clone(), r2.checked_neg().ok()?])
}

fn collect_abs_arg_polys(expr: &Expr, param: &SymbolId, out: &mut Vec<UniPoly>) {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            if let Ok(Some(u)) = UniPoly::from_expr(&a[0], param) {
                push_crit(out, u);
            }
            collect_abs_arg_polys(&a[0], param, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|i| collect_abs_arg_polys(i, param, out))
        }
        Expr::Pow(a, b) => {
            collect_abs_arg_polys(a, param, out);
            collect_abs_arg_polys(b, param, out);
        }
        _ => {}
    }
}

pub(super) fn pick_opt_surd(vals: &[QuadSurd], is_min: bool) -> Option<QuadSurd> {
    let mut best = vals.first()?.clone();
    for v in vals.iter().skip(1) {
        let ord = interval_roots::compare_surds(v, &best)?;
        if (is_min && ord == Ordering::Less) || (!is_min && ord == Ordering::Greater) {
            best = v.clone();
        }
    }
    Some(best)
}
