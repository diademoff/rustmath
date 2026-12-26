//! Independent TCB verifier for affine L1-diamond regions, parameterized `area_of = A`
//! equations, and centered nested-abs disk wedges.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Confidence, Expr, FuncKind, Obligation, RelOp, Step, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::numeric_eval::rat_expr;
use super::super::obligations::VerificationContext;
use super::disk::parse_and_certify_disk_rel;
use super::surd::const_rat;
use super::{area_expr_eq, flatten_rel, unwrap_set_builder};

struct AffineDiamond {
    det_abs: Rat,
    rhs: Expr,
}

/// Independently recomputes exact area `2*R^2/|det|` for `|a1*x+b1*y+c1| + |a2*x+b2*y+c2| <= R`.
pub(super) fn recompute_affine_diamond(
    rels: &[Expr],
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Option<Expr> {
    if rels.len() != 1 {
        return None;
    }
    let d = parse_affine_diamond(&rels[0], x_var, y_var)?;
    let r = const_rat(&d.rhs)?;
    if !r.is_positive() {
        return None;
    }
    let area = Rat::from_i64(2)
        .checked_mul(&r)
        .ok()?
        .checked_mul(&r)
        .ok()?
        .checked_div(&d.det_abs)
        .ok()?;
    Some(rat_expr(&area))
}

/// Independently verifies `area_of(diamond(p)) = target` (`RootIsolation` or `NoSolutionProof`).
pub(super) fn verify_area_equation(
    ctx: &VerificationContext<'_>,
    step: &Step,
    region: &Expr,
    target: &Expr,
) -> Result<Confidence, VerifyFailure> {
    let target_val = const_rat(target).ok_or(VerifyFailure::VietaMismatch)?;
    let (raw_rels, bound_vars) = unwrap_set_builder(region);
    let mut rels = Vec::new();
    for item in &raw_rels {
        if !flatten_rel(item, &mut rels) {
            return Err(VerifyFailure::VietaMismatch);
        }
    }
    if rels.len() != 1 || bound_vars.len() != 2 || bound_vars[0] == bound_vars[1] {
        return Err(VerifyFailure::VietaMismatch);
    }
    let d = parse_affine_diamond(&rels[0], &bound_vars[0], &bound_vars[1])
        .ok_or(VerifyFailure::VietaMismatch)?;
    let syms = d.rhs.free_symbols();
    if syms.len() != 1 {
        return Err(VerifyFailure::VietaMismatch);
    }
    let param = syms
        .into_iter()
        .next()
        .ok_or(VerifyFailure::VietaMismatch)?;
    let p_poly = UniPoly::from_expr(&d.rhs, &param)
        .ok()
        .flatten()
        .ok_or(VerifyFailure::VietaMismatch)?;
    if p_poly.degree() != Some(1) {
        return Err(VerifyFailure::VietaMismatch);
    }
    let expected = solve_diamond_param(&p_poly, &d.det_abs, &target_val);
    match (&step.obligation, ctx.answer, expected) {
        (Obligation::NoSolutionProof, Some(Answer::NoSolution { .. }), None) => {
            Ok(Confidence::Proved)
        }
        (
            Obligation::RootIsolation { .. },
            Some(Answer::RootSet { roots, .. }),
            Some(root_expr),
        ) if ctx.target_var == Some(&param)
            && roots.len() == 1
            && roots[0].multiplicity == 1
            && area_expr_eq(&root_expr, &roots[0].expr) =>
        {
            Ok(Confidence::Proved)
        }
        _ => Err(VerifyFailure::VietaMismatch),
    }
}

fn solve_diamond_param(p_poly: &UniPoly, det_abs: &Rat, target: &Rat) -> Option<Expr> {
    if !target.is_positive() {
        return None;
    }
    let r2 = target
        .checked_mul(det_abs)
        .ok()?
        .checked_div(&Rat::from_i64(2))
        .ok()?;
    let r = QuadSurd::from_sqrt_rat(&r2).ok()?;
    let c1 = QuadSurd::from_rat(&p_poly.coeff(1));
    let c0 = QuadSurd::from_rat(&p_poly.coeff(0));
    let root = r.checked_sub(&c0).ok()?.checked_div(&c1).ok()?;
    let check_rhs = c1.checked_mul(&root).ok()?.checked_add(&c0).ok()?;
    if check_rhs != r {
        return None;
    }
    Some(root.to_expr())
}

fn parse_affine_diamond(rel: &Expr, x_var: &SymbolId, y_var: &SymbolId) -> Option<AffineDiamond> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    let (abs_side, bound_side) = match op {
        RelOp::Le | RelOp::Lt => (lhs.as_ref(), rhs.as_ref()),
        RelOp::Ge | RelOp::Gt => (rhs.as_ref(), lhs.as_ref()),
        _ => return None,
    };
    let Expr::Add(items) = abs_side else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let (a1, b1) = extract_scaled_abs_linear(&items[0], x_var, y_var)?;
    let (a2, b2) = extract_scaled_abs_linear(&items[1], x_var, y_var)?;
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let bsyms = bound_side.free_symbols();
    if bsyms.contains(x_var) || bsyms.contains(y_var) {
        return None;
    }
    Some(AffineDiamond {
        det_abs: if det.is_negative() {
            det.neg_val()
        } else {
            det
        },
        rhs: bound_side.clone(),
    })
}

fn extract_scaled_abs_linear(
    expr: &Expr,
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Option<(Rat, Rat)> {
    let (scale, inner) = match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => (Rat::one(), &args[0]),
        Expr::Mul(items) => {
            let (mut s, mut abs_inner) = (Rat::one(), None);
            for item in items {
                if let Some(r) = const_rat(item) {
                    s = s.checked_mul(&r).ok()?;
                } else if let Expr::Func(FuncKind::Abs, args) = item
                    && args.len() == 1
                    && abs_inner.is_none()
                {
                    abs_inner = Some(&args[0]);
                } else {
                    return None;
                }
            }
            (s, abs_inner?)
        }
        _ => return None,
    };
    if !scale.is_positive() {
        return None;
    }
    let poly = MultiPoly::from_expr(inner).ok().flatten()?;
    let (ax, ay, _) = extract_linear_coeffs(&poly, x_var, y_var)?;
    Some((ax.checked_mul(&scale).ok()?, ay.checked_mul(&scale).ok()?))
}

/// Verifies centered disk + `||u| - |v|| = u - v` (exact circular wedge sum `u >= v >= 0` U `0 >= u >= v`).
pub(super) fn verify_disk_and_nested_abs(
    rels: &[Expr],
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Option<Expr> {
    if rels.len() != 2 {
        return None;
    }
    let (disk, other) = if let Some(d) = parse_and_certify_disk_rel(&rels[0], x_var, y_var) {
        (d, &rels[1])
    } else {
        let d = parse_and_certify_disk_rel(&rels[1], x_var, y_var)?;
        (d, &rels[0])
    };
    let Expr::Rel(RelOp::Eq, lhs, rhs) = other else {
        return None;
    };
    let (u, v) = match_nested_abs_diff(lhs, rhs).or_else(|| match_nested_abs_diff(rhs, lhs))?;
    let pu = MultiPoly::from_expr(&u).ok().flatten()?;
    let pv = MultiPoly::from_expr(&v).ok().flatten()?;
    let a = extract_linear_coeffs(&pu, x_var, y_var)?;
    let b = extract_linear_coeffs(&pv, x_var, y_var)?;
    let theta = exact_centered_wedge_angle(&disk, a, b)?;
    let r2_half = disk.r2.checked_div(&Rat::from_i64(2)).ok()?;
    Some(Expr::mul(vec![rat_expr(&r2_half), theta]))
}

fn exact_centered_wedge_angle(
    disk: &super::disk::Disk,
    (ax, ay, ac): (Rat, Rat, Rat),
    (bx, by, bc): (Rat, Rat, Rat),
) -> Option<Expr> {
    let val_u = ax
        .checked_mul(&disk.cx)
        .ok()?
        .checked_add(&ay.checked_mul(&disk.cy).ok()?)
        .ok()?
        .checked_add(&ac)
        .ok()?;
    let val_v = bx
        .checked_mul(&disk.cx)
        .ok()?
        .checked_add(&by.checked_mul(&disk.cy).ok()?)
        .ok()?
        .checked_add(&bc)
        .ok()?;
    if !val_u.is_zero() || !val_v.is_zero() {
        return None;
    }
    let det = ax
        .checked_mul(&by)
        .ok()?
        .checked_sub(&ay.checked_mul(&bx).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let (rvx, rvy, rux, ruy) = if det.is_positive() {
        (by, bx.neg_val(), ay.neg_val(), ax)
    } else {
        (by.neg_val(), bx, ay, ax.neg_val())
    };
    let dot = rvx
        .checked_mul(&rux)
        .ok()?
        .checked_add(&rvy.checked_mul(&ruy).ok()?)
        .ok()?;
    let nv2 = rvx
        .checked_mul(&rvx)
        .ok()?
        .checked_add(&rvy.checked_mul(&rvy).ok()?)
        .ok()?;
    let nu2 = rux
        .checked_mul(&rux)
        .ok()?
        .checked_add(&ruy.checked_mul(&ruy).ok()?)
        .ok()?;
    let denom = QuadSurd::from_sqrt_rat(&nv2.checked_mul(&nu2).ok()?).ok()?;
    let cos_theta = QuadSurd::from_rat(&dot).checked_div(&denom).ok()?;
    let asin_val = super::surd::asin_exact(&cos_theta)?;
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let half_pi = Expr::mul(vec![
        rat_expr(&half),
        Expr::Const(crate::ast::MathConst::Pi),
    ]);
    Some(super::surd::diff_expr(&half_pi, &asin_val))
}

fn match_nested_abs_diff(abs_side: &Expr, lin_side: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Func(FuncKind::Abs, outer) = abs_side else {
        return None;
    };
    let [inner] = outer.as_slice() else {
        return None;
    };
    let (u, v) = split_abs_difference(inner)?;
    let lp = MultiPoly::from_expr(lin_side).ok().flatten()?;
    let up = MultiPoly::from_expr(&u).ok().flatten()?;
    let vp = MultiPoly::from_expr(&v).ok().flatten()?;
    if lp == up.checked_sub(&vp).ok()? {
        return Some((u, v));
    }
    if lp == vp.checked_sub(&up).ok()? {
        return Some((v, u));
    }
    None
}

fn split_abs_difference(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let (s0, e0) = signed_abs_atom(&items[0])?;
    let (s1, e1) = signed_abs_atom(&items[1])?;
    match (s0, s1) {
        (1, -1) => Some((e0, e1)),
        (-1, 1) => Some((e1, e0)),
        _ => None,
    }
}

fn signed_abs_atom(expr: &Expr) -> Option<(i8, Expr)> {
    if let Expr::Func(FuncKind::Abs, args) = expr
        && args.len() == 1
    {
        return Some((1, args[0].clone()));
    }
    if let Expr::Mul(items) = expr {
        let mut sign = 1i8;
        let mut inner = None;
        for item in items {
            if let Some(r) = const_rat(item) {
                if r == Rat::one() {
                    continue;
                } else if r == Rat::from_i64(-1) {
                    sign = -sign;
                } else {
                    return None;
                }
            } else if let Expr::Func(FuncKind::Abs, args) = item
                && args.len() == 1
                && inner.is_none()
            {
                inner = Some(args[0].clone());
            } else {
                return None;
            }
        }
        return Some((sign, inner?));
    }
    None
}

fn extract_linear_coeffs(
    poly: &MultiPoly,
    x_var: &SymbolId,
    y_var: &SymbolId,
) -> Option<(Rat, Rat, Rat)> {
    let (mut ax, mut ay, mut ac) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (mono, coeff) in poly.terms() {
        let (mut dx, mut dy) = (0u32, 0u32);
        for (sym, deg) in mono {
            if sym == x_var {
                dx = *deg;
            } else if sym == y_var {
                dy = *deg;
            } else {
                return None;
            }
        }
        match (dx, dy) {
            (1, 0) => ax = coeff.clone(),
            (0, 1) => ay = coeff.clone(),
            (0, 0) => ac = coeff.clone(),
            _ => return None,
        }
    }
    Some((ax, ay, ac))
}
