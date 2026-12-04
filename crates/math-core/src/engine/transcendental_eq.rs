//! Exponential equation solving for the M2 engine.

use super::alg_eq::{self, difference, equation_parts};
use super::poly_extract::{self, rat_expr};
use crate::ast::{Expr, MathConst, RelOp, Root, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum PolyRoots {
    Roots(Vec<Root>),
    ZeroPoly,
    NonPoly,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum TransSolution {
    Roots {
        kept: Vec<Root>,
        discarded: Vec<Expr>,
    },
    NoSolution,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ExpStep {
    SameBase(Expr),
    TakeLog(Expr),
    NoSolution,
}
pub(crate) fn const_surd(expr: &Expr) -> Option<QuadSurd> {
    QuadSurd::try_from_expr(&canon(expr).ok()?).ok().flatten()
}
pub(crate) fn const_rational(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ => None,
    }
}
pub(crate) fn is_valid_base(base: &Expr) -> bool {
    matches!(base, Expr::Const(MathConst::E))
        || const_rational(base).is_some_and(|value| value.is_positive() && !value.is_one())
}
pub(crate) fn log_target(argument: &Expr, base: &Expr) -> Expr {
    match base {
        Expr::Const(MathConst::E) => Expr::ln(argument.clone()),
        Expr::Int(value) if value.to_i64() == Some(10) => Expr::log10(argument.clone()),
        _ => Expr::log(argument.clone(), base.clone()),
    }
}
fn single_exp(problem: &Expr) -> Option<(Expr, Expr, Expr)> {
    let (left, right) = equation_parts(problem)?;
    let (base, exponent, constant) = match (left, right) {
        (Expr::Pow(b, e), other) if is_valid_base(b) => {
            (b.as_ref().clone(), e.as_ref().clone(), other.clone())
        }
        (other, Expr::Pow(b, e)) if is_valid_base(b) => {
            (b.as_ref().clone(), e.as_ref().clone(), other.clone())
        }
        _ => return None,
    };
    constant
        .free_symbols()
        .is_empty()
        .then_some((base, exponent, constant))
}
fn both_exp(problem: &Expr) -> Option<(Expr, Expr, Expr, Expr)> {
    let (Expr::Pow(b1, e1), Expr::Pow(b2, e2)) = equation_parts(problem)? else {
        return None;
    };
    (is_valid_base(b1) && is_valid_base(b2)).then(|| {
        (
            b1.as_ref().clone(),
            e1.as_ref().clone(),
            b2.as_ref().clone(),
            e2.as_ref().clone(),
        )
    })
}
fn roots_or_none(residual: &Expr, var: &SymbolId) -> Result<TransSolution, Unsupported> {
    match roots_of_expression(residual, var)? {
        PolyRoots::Roots(roots) if roots.is_empty() => Ok(TransSolution::NoSolution),
        PolyRoots::Roots(roots) => Ok(TransSolution::Roots {
            kept: roots,
            discarded: Vec::new(),
        }),
        PolyRoots::ZeroPoly => Err(Unsupported::OutOfScope("transcendental_identity")),
        PolyRoots::NonPoly => Err(Unsupported::OutOfScope("mixed_transcendental_equation")),
    }
}
fn const_sign(expr: &Expr) -> Option<core::cmp::Ordering> {
    if matches!(expr, Expr::Const(MathConst::E)) {
        return Some(core::cmp::Ordering::Greater);
    }
    const_surd(expr)?.sign_real().ok()
}
pub(crate) fn exp_apply(problem: &Expr, _var: &SymbolId) -> Result<Option<ExpStep>, Unsupported> {
    if let Some((base, exponent, constant)) = single_exp(problem) {
        let sign = const_sign(&constant)
            .ok_or(Unsupported::OutOfScope("mixed_transcendental_equation"))?;
        if sign != core::cmp::Ordering::Greater {
            return Ok(Some(ExpStep::NoSolution));
        }
        let target = canon(&log_target(&constant, &base))?;
        return Ok(Some(if const_rational(&target).is_some() {
            ExpStep::SameBase(Expr::rel(RelOp::Eq, exponent, target))
        } else {
            ExpStep::TakeLog(Expr::rel(RelOp::Eq, exponent, target))
        }));
    }
    if let Some((b1, e1, b2, e2)) = both_exp(problem) {
        let ratio = if b1 == b2 {
            Expr::int(1)
        } else {
            canon(&log_target(&b2, &b1))?
        };
        let Some(k) = const_rational(&ratio) else {
            return Ok(None);
        };
        let rhs = Expr::mul(vec![rat_expr(&k), e2]);
        return Ok(Some(ExpStep::SameBase(canon(&Expr::rel(
            RelOp::Eq,
            e1,
            rhs,
        ))?)));
    }
    Ok(None)
}
fn form_solution(
    base: &Expr,
    exponent: &Expr,
    constant: &Expr,
    var: &SymbolId,
) -> Result<TransSolution, Unsupported> {
    let sign =
        const_sign(constant).ok_or(Unsupported::OutOfScope("mixed_transcendental_equation"))?;
    if sign != core::cmp::Ordering::Greater {
        return Ok(TransSolution::NoSolution);
    }
    let target = canon(&log_target(constant, base))?;
    if const_rational(&target).is_some() {
        return roots_or_none(&difference(exponent, &target), var);
    }
    let Some(root) = linear_target_root(exponent, &target, var)? else {
        return Err(Unsupported::OutOfScope("mixed_transcendental_equation"));
    };
    Ok(TransSolution::Roots {
        kept: vec![Root {
            expr: root,
            multiplicity: 1,
        }],
        discarded: Vec::new(),
    })
}
fn aligned_solution(
    first: (&Expr, &Expr),
    second: (&Expr, &Expr),
    var: &SymbolId,
) -> Result<TransSolution, Unsupported> {
    let ratio = if first.0 == second.0 {
        Expr::int(1)
    } else {
        canon(&log_target(second.0, first.0))?
    };
    let k =
        const_rational(&ratio).ok_or(Unsupported::OutOfScope("mixed_transcendental_equation"))?;
    roots_or_none(
        &difference(first.1, &Expr::mul(vec![rat_expr(&k), second.1.clone()])),
        var,
    )
}
pub(crate) fn exp_solution(problem: &Expr, var: &SymbolId) -> Result<TransSolution, Unsupported> {
    if let Some((base, exponent, constant)) = single_exp(problem) {
        return form_solution(&base, &exponent, &constant, var);
    }
    if let Some((b1, e1, b2, e2)) = both_exp(problem) {
        return aligned_solution((&b1, &e1), (&b2, &e2), var);
    }
    match super::eq_kernels::quadratic_exp_solution(problem, var)? {
        Some(solution) => Ok(solution),
        None => Err(Unsupported::OutOfScope("mixed_transcendental_equation")),
    }
}

pub(crate) fn roots_of_expression(
    residual: &Expr,
    var: &SymbolId,
) -> Result<PolyRoots, Unsupported> {
    let Some(poly) = alg_eq::expression_unipoly(residual, var)? else {
        return Ok(PolyRoots::NonPoly);
    };
    if poly.is_zero() {
        return Ok(PolyRoots::ZeroPoly);
    }
    let extraction = alg_eq::real_roots(&poly)?;
    if extraction.unresolved_real {
        return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
    }
    Ok(PolyRoots::Roots(
        extraction
            .roots
            .into_iter()
            .map(|(expr, multiplicity)| Root { expr, multiplicity })
            .collect(),
    ))
}

pub(crate) fn linear_target_root(
    exponent: &Expr,
    target: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let Some(coefficients) = poly_extract::expression_coefficients(exponent, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    let a = coefficients.get(&1).cloned().unwrap_or_else(Rat::zero);
    if a.is_zero() {
        return Ok(None);
    }
    let d = coefficients.get(&0).cloned().unwrap_or_else(Rat::zero);
    let numerator = Expr::add(vec![target.clone(), rat_expr(&d.neg_val())]);
    Ok(Some(canon(&Expr::mul(vec![
        numerator,
        Expr::pow(rat_expr(&a), Expr::int(-1)),
    ]))?))
}
