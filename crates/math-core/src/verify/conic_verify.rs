//! Independent M4 conic certificates: invariant kind checks, translation and
//! rotation round-trip, vertices, eccentricity, foci, directrices, asymptotes.

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{ConicKind, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;

use super::conic_classify::{
    classify, coefficients, invariants, relation_residual, substitute_pair,
};
use super::conic_verify_geom::{check_asymptotes, check_directrices, check_foci};
use super::eval::{self, Polynomial};
use super::m4_support::{gate, sign_of};
use super::obligations::VerificationContext;

macro_rules! mismatch {
    ($expr:expr) => {
        $expr.ok_or(VerifyFailure::ConicMismatch)?
    };
}

type Check = Result<crate::ast::Confidence, VerifyFailure>;

/// Entry point for the `ConicCheck` obligation.
pub(super) fn check_conic(ctx: &VerificationContext<'_>, step: &Step) -> Check {
    gate(conic(ctx, step), step)
}
fn conic(ctx: &VerificationContext<'_>, step: &Step) -> Check {
    let properties = match ctx.answer {
        Some(crate::ast::Answer::Conic(value)) => value.clone(),
        _ => return Err(VerifyFailure::ConicMismatch),
    };
    let node = match ctx.original_problem {
        Expr::Rel(RelOp::Eq, _, _) => ctx.original_problem,
        _ => match &step.before {
            Expr::Rel(RelOp::Eq, _, _) => &step.before,
            _ => return Err(VerifyFailure::ConicMismatch),
        },
    };
    let residual = relation_residual(node).ok_or(VerifyFailure::ConicMismatch)?;
    let original = eval::polynomial(&residual)
        .ok()
        .flatten()
        .ok_or(VerifyFailure::ConicMismatch)?;
    let mut vars = BTreeMap::new();
    for monomial in original.keys() {
        vars.extend(monomial.keys().cloned().map(|name| (name, true)));
    }
    if vars.len() != 2 {
        return Err(VerifyFailure::ConicMismatch);
    }
    let mut names = vars.keys().cloned();
    let x_var = names.next().ok_or(VerifyFailure::ConicMismatch)?;
    let y_var = names.next().ok_or(VerifyFailure::ConicMismatch)?;
    let coefficients = coefficients(&original, &x_var, &y_var)?;
    let (delta, big_delta) = invariants(&coefficients)?;
    let expected =
        classify(&coefficients, &delta, &big_delta).ok_or(VerifyFailure::ConicMismatch)?;
    if expected != properties.kind {
        return Err(VerifyFailure::ConicMismatch);
    }
    check_rotation(&properties)?;
    check_canonical(&properties, &original, &x_var, &y_var)?;
    check_vertices(&properties, &residual, &x_var, &y_var)?;
    check_eccentricity(&properties)?;
    check_asymptotes(&properties, &original, &x_var, &y_var)?;
    check_foci(&properties, &original, &x_var, &y_var)?;
    check_directrices(&properties, &original, &x_var, &y_var)?;
    Ok(crate::ast::Confidence::Proved)
}
fn check_rotation(properties: &crate::ast::ConicProperties) -> Result<(), VerifyFailure> {
    let Some((cos, sin)) = properties.rotation.as_ref() else {
        return Ok(());
    };
    let identity = Expr::add(vec![
        Expr::pow(cos.clone(), Expr::int(2)),
        Expr::pow(sin.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::int(-1), Expr::int(1)]),
    ]);
    if matches!(sign_of(&identity), Some(Ordering::Equal)) {
        Ok(())
    } else {
        Err(VerifyFailure::ConicMismatch)
    }
}
fn check_canonical(
    properties: &crate::ast::ConicProperties,
    original: &Polynomial,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<(), VerifyFailure> {
    let canonical =
        relation_residual(&properties.canonical_eq).ok_or(VerifyFailure::ConicMismatch)?;
    let (cos, sin) = properties
        .rotation
        .clone()
        .unwrap_or((Expr::int(1), Expr::int(0)));
    let (h, k) = properties
        .center
        .clone()
        .unwrap_or((Expr::int(0), Expr::int(0)));
    let dx = Expr::add(vec![
        Expr::Symbol(x.clone()),
        Expr::mul(vec![Expr::int(-1), h]),
    ]);
    let dy = Expr::add(vec![
        Expr::Symbol(y.clone()),
        Expr::mul(vec![Expr::int(-1), k]),
    ]);
    let u = Expr::add(vec![
        Expr::mul(vec![cos.clone(), dx.clone()]),
        Expr::mul(vec![sin.clone(), dy.clone()]),
    ]);
    let v = Expr::add(vec![
        Expr::mul(vec![Expr::int(-1), sin, dx]),
        Expr::mul(vec![cos, dy]),
    ]);
    let sub = substitute_pair(&canonical, x, &u, y, &v);
    let transformed = eval::polynomial(&sub)
        .ok()
        .flatten()
        .ok_or(VerifyFailure::ConicMismatch)?;
    proportional(original, &transformed)
}
fn proportional(left: &Polynomial, right: &Polynomial) -> Result<(), VerifyFailure> {
    if left.is_empty() || right.is_empty() || left.len() != right.len() {
        return Err(VerifyFailure::ConicMismatch);
    }
    let (monomial, value) = left.iter().next().ok_or(VerifyFailure::ConicMismatch)?;
    let other = right.get(monomial).ok_or(VerifyFailure::ConicMismatch)?;
    let scale = other
        .checked_div(value)
        .map_err(|_| VerifyFailure::ConicMismatch)?;
    if scale.is_zero() {
        return Err(VerifyFailure::ConicMismatch);
    }
    for (monomial, coefficient) in left {
        if right.get(monomial) != Some(&mismatch!(qmul(coefficient, &scale))) {
            return Err(VerifyFailure::ConicMismatch);
        }
    }
    Ok(())
}
fn check_vertices(
    properties: &crate::ast::ConicProperties,
    residual: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<(), VerifyFailure> {
    for (vx, vy) in &properties.vertices {
        let value = substitute_pair(residual, x, vx, y, vy);
        if !matches!(eval::constant_value(&value), Some(coefficient) if coefficient.is_zero()) {
            return Err(VerifyFailure::ConicMismatch);
        }
    }
    Ok(())
}
fn check_eccentricity(properties: &crate::ast::ConicProperties) -> Result<(), VerifyFailure> {
    let wanted = match properties.kind {
        ConicKind::Circle | ConicKind::Parabola => Some(Ordering::Equal),
        ConicKind::Ellipse => Some(Ordering::Less),
        ConicKind::Hyperbola => Some(Ordering::Greater),
        _ => None,
    };
    let Some(wanted) = wanted else { return Ok(()) };
    let Some(eccentricity) = properties.eccentricity.as_ref() else {
        return Err(VerifyFailure::ConicMismatch);
    };
    if properties.kind == ConicKind::Circle {
        return if matches!(sign_of(eccentricity), Some(Ordering::Equal)) {
            Ok(())
        } else {
            Err(VerifyFailure::ConicMismatch)
        };
    }
    let gap = Expr::add(vec![
        eccentricity.clone(),
        Expr::mul(vec![Expr::int(-1), Expr::int(1)]),
    ]);
    let ok = match (wanted, sign_of(&gap)) {
        (Ordering::Less, Some(Ordering::Less)) => sign_of(eccentricity) == Some(Ordering::Greater),
        (Ordering::Greater, Some(Ordering::Greater)) => true,
        (Ordering::Equal, Some(Ordering::Equal)) => true,
        _ => false,
    };
    if ok {
        Ok(())
    } else {
        Err(VerifyFailure::ConicMismatch)
    }
}
fn qmul(left: &QuadSurd, right: &QuadSurd) -> Option<QuadSurd> {
    left.checked_mul(right).ok()
}
