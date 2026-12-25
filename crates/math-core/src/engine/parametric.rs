//! Verified parametric equations and solve-for-variable case analysis.

use crate::ast::{
    Answer, Completeness, Condition, Domain, Expr, FuncKind, Guard, RelOp, Root, SymbolId,
    Unsupported,
};
use crate::canon::canon;
use crate::canon::interval::canonical_guard;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::parametric_helpers::{Branch, finish};
use super::poly_extract::num_error;

/// Solves `A*x + B = 0` and `A*x^2 + B*x + C = 0` for one target symbol.
pub(crate) fn solve(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((coefficients, degree)) = coefficients(problem, var)? else {
        if let Some(outcome) = super::parametric_higher::solve(problem, var)? {
            return Ok(Some(outcome));
        }
        return super::m2_literal::solve(current, problem, target);
    };
    let branches = match degree {
        1 => linear_branches(&coefficients[1], &coefficients[0], &[])?,
        2 => quadratic_branches(&coefficients[2], &coefficients[1], &coefficients[0], &[])?,
        _ => return Ok(None),
    };
    let finished = finish(var, branches, problem, &[])?;
    let mut result = KernelOutcome {
        step: KernelStep {
            after: finished.after,
            obligation: finished.obligation,
            args: Vec::new(),
            kind: finished.kind,
            rule: None,
            detail: finished.detail,
            substeps: Vec::new(),
        },
        answer: Some(finished.answer),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    };
    if let Some(prefix) =
        super::param_steps::equation_prefix(current, problem, var, degree, &coefficients)
    {
        let mut terminal = core::mem::replace(&mut result.step, prefix);
        if let [c, b, a] = coefficients.as_slice()
            && let Some(answer) = &result.answer
        {
            super::param_steps::quadratic_terminal(&mut terminal, var, a, b, c, answer);
        }
        result.extra_steps.push((None, terminal));
    }
    Ok(Some(result))
}

fn coefficients(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<(Vec<MultiPoly>, u32)>, Unsupported> {
    let Some(residual) = super::poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    let Some(poly) = MultiPoly::from_expr(&residual)? else {
        return Ok(None);
    };
    let map = poly.coeffs_in(var);
    let degree = map.keys().next_back().copied().unwrap_or(0);
    if !(1..=2).contains(&degree) {
        return Ok(None);
    }
    let coefficients = (0..=degree)
        .map(|value| map.get(&value).cloned().unwrap_or_else(MultiPoly::zero))
        .collect();
    Ok(Some((coefficients, degree)))
}

pub(super) fn linear_branches(
    a: &MultiPoly,
    b: &MultiPoly,
    base: &[Guard],
) -> Result<Vec<Branch>, Unsupported> {
    if a.is_zero() {
        return zero_leading(b, base);
    }
    let root = poly_ratio(&b.checked_neg()?, a)?;
    if a.as_constant().is_some() {
        return Ok(vec![Branch {
            condition: condition(base, None),
            answer: root_set(vec![(root, 1)]),
            obligation: crate::ast::Obligation::RootIsolation { degree: 1 },
        }]);
    }
    let split_poly = super::parametric_guards::perfect_square_poly(a)
        .map(|(q, _)| q)
        .unwrap_or_else(|| a.clone());
    let non_zero = guard(RelOp::Neq, &split_poly)?;
    let already_nonzero = base
        .iter()
        .any(|g| matches!(g.op(), RelOp::Neq | RelOp::Gt | RelOp::Lt) && g.lhs() == non_zero.lhs());
    if already_nonzero {
        return Ok(vec![Branch {
            condition: condition(base, None),
            answer: root_set(vec![(root, 1)]),
            obligation: crate::ast::Obligation::RootIsolation { degree: 1 },
        }]);
    }
    let mut branches = vec![Branch {
        condition: condition(base, Some(non_zero.clone())),
        answer: root_set(vec![(root, 1)]),
        obligation: crate::ast::Obligation::RootIsolation { degree: 1 },
    }];
    let zero = guard(RelOp::Eq, &split_poly)?;
    let reduced = reduce_under_zero(b, &split_poly)?;
    let mut base_with_zero = base.to_vec();
    base_with_zero.push(zero);
    branches.extend(zero_leading(&reduced, &base_with_zero)?);
    Ok(branches)
}

fn zero_leading(b: &MultiPoly, base: &[Guard]) -> Result<Vec<Branch>, Unsupported> {
    if b.is_zero() {
        return Ok(vec![Branch {
            condition: condition(base, None),
            answer: Answer::Identity(Domain::real()),
            obligation: crate::ast::Obligation::IdentityProof,
        }]);
    }
    if b.as_constant().is_some() {
        return Ok(vec![Branch {
            condition: condition(base, None),
            answer: Answer::NoSolution {
                base_set: crate::ast::BaseSet::Real,
            },
            obligation: crate::ast::Obligation::NoSolutionProof,
        }]);
    }
    let zero = guard(RelOp::Eq, b)?;
    let non_zero = guard(RelOp::Neq, b)?;
    Ok(vec![
        Branch {
            condition: condition(base, Some(zero)),
            answer: Answer::Identity(Domain::real()),
            obligation: crate::ast::Obligation::IdentityProof,
        },
        Branch {
            condition: condition(base, Some(non_zero)),
            answer: Answer::NoSolution {
                base_set: crate::ast::BaseSet::Real,
            },
            obligation: crate::ast::Obligation::NoSolutionProof,
        },
    ])
}

pub(super) fn quadratic_branches(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    base: &[Guard],
) -> Result<Vec<Branch>, Unsupported> {
    if a.is_zero() {
        return linear_branches(b, c, base);
    }
    if a.as_constant().is_some() {
        return nonzero_quadratic(a, b, c, base);
    }
    let a_guard = guard(RelOp::Neq, a)?;
    if base
        .iter()
        .any(|g| matches!(g.op(), RelOp::Neq | RelOp::Gt | RelOp::Lt) && g.lhs() == a_guard.lhs())
    {
        return nonzero_quadratic(a, b, c, base);
    }
    if let Some((q_a, _)) = super::parametric_guards::perfect_square_poly(a) {
        return split_leading_factor(a, b, c, &q_a, base);
    }
    let factors = super::parametric_factor::split_leading_factors(a);
    if factors.len() >= 2 {
        return super::parametric_factor::composite_leading_branches(a, b, c, &factors, base);
    }
    let disc = discriminant(a, b, c)?;
    if let Some(q) = disc.exact_div_by(a)? {
        if let Some(scale) = q.as_constant()
            && !scale.is_zero()
        {
            return proportional_disc_branches(a, b, c, &disc, scale, base);
        }
        if let Some(branches) =
            super::parametric_factor::linear_quotient_disc_branches(a, b, c, &disc, &q, base)?
        {
            return Ok(branches);
        }
    }
    split_leading_factor(a, b, c, a, base)
}

fn split_leading_factor(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    zero_factor: &MultiPoly,
    base: &[Guard],
) -> Result<Vec<Branch>, Unsupported> {
    let zero = guard(RelOp::Eq, zero_factor)?;
    let non_zero = guard(RelOp::Neq, zero_factor)?;
    let reduced_b = reduce_under_zero(b, zero_factor)?;
    let reduced_c = reduce_under_zero(c, zero_factor)?;
    let mut linear_base = base.to_vec();
    linear_base.push(zero);
    let mut quadratic_base = base.to_vec();
    quadratic_base.push(non_zero);
    let mut branches = linear_branches(&reduced_b, &reduced_c, &linear_base)?;
    // For x(ax+b), split on b directly instead of testing an expanded square.
    if zero_factor == a
        && c.is_zero()
        && b.as_constant().is_none()
        && let Some(q) = b.exact_div_by(a)?
        && q.as_constant().is_none()
    {
        let obligation = crate::ast::Obligation::RootIsolation { degree: 2 };
        branches.extend([
            Branch {
                condition: condition(&quadratic_base, Some(guard(RelOp::Eq, b)?)),
                answer: double_root(a, b)?,
                obligation: obligation.clone(),
            },
            Branch {
                condition: condition(&quadratic_base, Some(guard(RelOp::Neq, b)?)),
                answer: root_set(vec![(Expr::int(0), 1), (q.checked_neg()?.to_expr(), 1)]),
                obligation,
            },
        ]);
    } else {
        branches.extend(nonzero_quadratic(a, b, c, &quadratic_base)?);
    }
    Ok(branches)
}

fn proportional_disc_branches(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    disc: &MultiPoly,
    scale: &Rat,
    base: &[Guard],
) -> Result<Vec<Branch>, Unsupported> {
    let zero = guard(RelOp::Eq, a)?;
    let reduced_b = reduce_under_zero(b, a)?;
    let reduced_c = reduce_under_zero(c, a)?;
    let mut linear_base = base.to_vec();
    linear_base.push(zero);
    let mut branches = linear_branches(&reduced_b, &reduced_c, &linear_base)?;
    let (pos_op, neg_op) = if scale.is_positive() {
        (RelOp::Gt, RelOp::Lt)
    } else {
        (RelOp::Lt, RelOp::Gt)
    };
    branches.push(Branch {
        condition: condition(base, Some(guard(neg_op, a)?)),
        answer: Answer::NoSolution {
            base_set: crate::ast::BaseSet::Real,
        },
        obligation: crate::ast::Obligation::NoSolutionProof,
    });
    branches.push(Branch {
        condition: condition(base, Some(guard(pos_op, a)?)),
        answer: two_roots(a, b, c, disc)?,
        obligation: crate::ast::Obligation::RootIsolation { degree: 2 },
    });
    Ok(branches)
}

pub(super) fn nonzero_quadratic(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    base: &[Guard],
) -> Result<Vec<Branch>, Unsupported> {
    let discriminant = discriminant(a, b, c)?;
    if discriminant.is_zero() {
        return Ok(vec![Branch {
            condition: condition(base, None),
            answer: double_root(a, b)?,
            obligation: crate::ast::Obligation::RootIsolation { degree: 2 },
        }]);
    }
    if let Some(value) = discriminant.as_constant() {
        let (answer, obligation) = if value.is_negative() {
            (
                Answer::NoSolution {
                    base_set: crate::ast::BaseSet::Real,
                },
                crate::ast::Obligation::NoSolutionProof,
            )
        } else if value.is_zero() {
            (
                double_root(a, b)?,
                crate::ast::Obligation::RootIsolation { degree: 2 },
            )
        } else {
            (
                two_roots(a, b, c, &discriminant)?,
                crate::ast::Obligation::RootIsolation { degree: 2 },
            )
        };
        return Ok(vec![Branch {
            condition: condition(base, None),
            answer,
            obligation,
        }]);
    }
    if let Some((root_poly, scale)) = super::parametric_guards::perfect_square_poly(&discriminant) {
        return super::parametric_guards::square_discriminant_branches(
            a, b, &root_poly, &scale, base,
        );
    }
    let negative = guard(RelOp::Lt, &discriminant)?;
    let zero = guard(RelOp::Eq, &discriminant)?;
    let positive = guard(RelOp::Gt, &discriminant)?;
    Ok(vec![
        Branch {
            condition: condition(base, Some(negative)),
            answer: Answer::NoSolution {
                base_set: crate::ast::BaseSet::Real,
            },
            obligation: crate::ast::Obligation::NoSolutionProof,
        },
        Branch {
            condition: condition(base, Some(zero)),
            answer: double_root(a, b)?,
            obligation: crate::ast::Obligation::RootIsolation { degree: 2 },
        },
        Branch {
            condition: condition(base, Some(positive)),
            answer: two_roots(a, b, c, &discriminant)?,
            obligation: crate::ast::Obligation::RootIsolation { degree: 2 },
        },
    ])
}

pub(super) fn discriminant(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
) -> Result<MultiPoly, Unsupported> {
    let square = b.checked_mul(b)?;
    let product = a.checked_mul(c)?;
    let four = MultiPoly::constant(Rat::from_i64(4));
    square.checked_sub(&four.checked_mul(&product)?)
}

pub(super) fn double_root(a: &MultiPoly, b: &MultiPoly) -> Result<Answer, Unsupported> {
    let denominator = a.checked_scale(&Rat::from_i64(2))?;
    let root = poly_ratio(&b.checked_neg()?, &denominator)?;
    Ok(root_set(vec![(root, 2)]))
}

pub(super) fn two_roots(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    discriminant: &MultiPoly,
) -> Result<Answer, Unsupported> {
    if b.is_zero() {
        let mut num = c.checked_neg()?;
        let mut den = a.clone();
        if let Some(scale) = positive_den_scale(&den) {
            num = num.checked_scale(&scale)?;
            den = den.checked_scale(&scale)?;
        }
        let root = if let Some(quotient) = num.exact_div_by(&den)? {
            Expr::func(FuncKind::Sqrt, vec![quotient.to_expr()])
        } else {
            let radicand = num.checked_mul(&den)?;
            ratio_expr(&Expr::func(FuncKind::Sqrt, vec![radicand.to_expr()]), &den)?
        };
        let neg_root = Expr::mul(vec![Expr::int(-1), root.clone()]);
        let mut roots = vec![(neg_root, 1), (root, 1)];
        roots.sort_by(|left, right| left.0.cmp(&right.0));
        return Ok(root_set(roots));
    }
    let denominator = a.checked_scale(&Rat::from_i64(2))?;
    if let Some(value) = discriminant.as_constant()
        && !value.is_negative()
        && let (Ok(Some(ns)), Ok(Some(ds))) = (
            value.numer().checked_exact_sqrt(),
            value.denom().checked_exact_sqrt(),
        )
        && let Ok(root_rat) = Rat::new(ns, ds)
    {
        let root_poly = MultiPoly::constant(root_rat);
        let neg_b = b.checked_neg()?;
        let plus = poly_ratio(&neg_b.checked_add(&root_poly)?, &denominator)?;
        let minus = poly_ratio(&neg_b.checked_sub(&root_poly)?, &denominator)?;
        let mut roots = vec![(plus, 1), (minus, 1)];
        roots.sort_by(|left, right| left.0.cmp(&right.0));
        return Ok(root_set(roots));
    }
    let minus_b = b.checked_neg()?.to_expr();
    let root = Expr::func(FuncKind::Sqrt, vec![discriminant.to_expr()]);
    let plus = ratio_expr(
        &Expr::add(vec![minus_b.clone(), root.clone()]),
        &denominator,
    )?;
    let minus = ratio_expr(
        &Expr::add(vec![minus_b, Expr::mul(vec![Expr::int(-1), root])]),
        &denominator,
    )?;
    let mut roots = vec![(plus, 1), (minus, 1)];
    roots.sort_by(|left, right| left.0.cmp(&right.0));
    Ok(root_set(roots))
}

pub(super) fn root_set(roots: Vec<(Expr, u8)>) -> Answer {
    Answer::RootSet {
        roots: roots
            .into_iter()
            .map(|(expr, multiplicity)| Root { expr, multiplicity })
            .collect(),
        completeness: Completeness::Complete,
    }
}

pub(super) fn poly_ratio(
    numerator: &MultiPoly,
    denominator: &MultiPoly,
) -> Result<Expr, Unsupported> {
    if let Some(quotient) = numerator.exact_div_by(denominator)? {
        return Ok(quotient.to_expr());
    }
    if let Some(value) = denominator.as_constant() {
        let inverse = Rat::one().checked_div(value).map_err(num_error)?;
        return Ok(numerator.checked_scale(&inverse)?.to_expr());
    }
    ratio_expr(&numerator.to_expr(), denominator)
}

pub(super) fn ratio_expr(numerator: &Expr, denominator: &MultiPoly) -> Result<Expr, Unsupported> {
    let inverse = Expr::pow(denominator.to_expr(), Expr::int(-1));
    canon(&Expr::mul(vec![numerator.clone(), inverse]))
}

fn positive_den_scale(den: &MultiPoly) -> Option<Rat> {
    let lead = den.terms().values().next()?;
    if lead.is_negative() || !lead.is_integer() {
        let scale = Rat::from_int(lead.denom());
        Some(if lead.is_negative() {
            scale.neg_val()
        } else {
            scale
        })
    } else {
        None
    }
}

fn guard(op: RelOp, poly: &MultiPoly) -> Result<Guard, Unsupported> {
    canonical_guard(op, poly.to_expr(), Expr::int(0))
}

fn condition(base: &[Guard], extra: Option<Guard>) -> Condition {
    Condition::from_guards(base.iter().cloned().chain(extra))
}

pub(super) use super::parametric_factor::reduce_under_zero;
