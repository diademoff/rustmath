//! Verified parametric equations and solve-for-variable case analysis.

use crate::ast::{
    Answer, Completeness, Condition, Confidence, Constraint, Domain, Expr, FuncKind, Guard,
    MAX_CONDITIONAL_BRANCHES, RelOp, Root, RuleId, Step, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::interval::canonical_guard;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::poly_extract::num_error;

struct Branch {
    condition: Condition,
    answer: Answer,
    obligation: crate::ast::Obligation,
}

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
        return Ok(None);
    };
    let branches = match degree {
        1 => linear_branches(&coefficients[1], &coefficients[0], &[])?,
        2 => quadratic_branches(&coefficients[2], &coefficients[1], &coefficients[0], &[])?,
        _ => return Ok(None),
    };
    let (answer, obligation) = finish(branches, problem)?;
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: current.clone(),
            obligation,
            args: Vec::new(),
        },
        answer: Some(answer),
        guards: Vec::new(),
    }))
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

fn finish(
    mut branches: Vec<Branch>,
    problem: &Expr,
) -> Result<(Answer, crate::ast::Obligation), Unsupported> {
    if branches.len() > MAX_CONDITIONAL_BRANCHES {
        return Err(Unsupported::OutOfScope("conditional_branch_budget"));
    }
    branches.sort_by(|left, right| left.condition.cmp(&right.condition));
    if branches.len() == 1 && branches[0].condition.is_empty() {
        let branch = branches.remove(0);
        return Ok((branch.answer, branch.obligation));
    }
    let leaves = branches
        .into_iter()
        .map(|branch| {
            let reader = Step {
                rule: RuleId::new("param_eq_case_split"),
                before: problem.clone(),
                after: problem.clone(),
                obligation: branch.obligation,
                confidence: Confidence::Proved,
                args: Vec::new(),
            };
            crate::ast::ConditionalBranch::new(
                branch.condition.clone(),
                vec![reader],
                branch.answer,
                domain_of(&branch.condition),
                Confidence::Proved,
            )
        })
        .collect();
    Ok((
        Answer::Conditional { branches: leaves },
        crate::ast::Obligation::ParametricCaseSplit,
    ))
}

fn linear_branches(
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
    let non_zero = guard(RelOp::Neq, a)?;
    let mut branches = vec![Branch {
        condition: condition(base, Some(non_zero.clone())),
        answer: root_set(vec![(root, 1)]),
        obligation: crate::ast::Obligation::RootIsolation { degree: 1 },
    }];
    let zero = guard(RelOp::Eq, a)?;
    let reduced = reduce_under_zero(b, a)?;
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

fn quadratic_branches(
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
    let zero = guard(RelOp::Eq, a)?;
    let non_zero = guard(RelOp::Neq, a)?;
    let reduced_b = reduce_under_zero(b, a)?;
    let reduced_c = reduce_under_zero(c, a)?;
    let mut linear_base = base.to_vec();
    linear_base.push(zero);
    let mut quadratic_base = base.to_vec();
    quadratic_base.push(non_zero);
    let mut branches = linear_branches(&reduced_b, &reduced_c, &linear_base)?;
    branches.extend(nonzero_quadratic(a, b, c, &quadratic_base)?);
    Ok(branches)
}

fn nonzero_quadratic(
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
                two_roots(a, b, &discriminant)?,
                crate::ast::Obligation::RootIsolation { degree: 2 },
            )
        };
        return Ok(vec![Branch {
            condition: condition(base, None),
            answer,
            obligation,
        }]);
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
            answer: two_roots(a, b, &discriminant)?,
            obligation: crate::ast::Obligation::RootIsolation { degree: 2 },
        },
    ])
}

fn discriminant(a: &MultiPoly, b: &MultiPoly, c: &MultiPoly) -> Result<MultiPoly, Unsupported> {
    let square = b.checked_mul(b)?;
    let product = a.checked_mul(c)?;
    let four = MultiPoly::constant(Rat::from_i64(4));
    square.checked_sub(&four.checked_mul(&product)?)
}

fn double_root(a: &MultiPoly, b: &MultiPoly) -> Result<Answer, Unsupported> {
    let denominator = a.checked_scale(&Rat::from_i64(2))?;
    let root = poly_ratio(&b.checked_neg()?, &denominator)?;
    Ok(root_set(vec![(root, 2)]))
}

fn two_roots(
    a: &MultiPoly,
    b: &MultiPoly,
    discriminant: &MultiPoly,
) -> Result<Answer, Unsupported> {
    let denominator = a.checked_scale(&Rat::from_i64(2))?;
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

fn root_set(roots: Vec<(Expr, u8)>) -> Answer {
    Answer::RootSet {
        roots: roots
            .into_iter()
            .map(|(expr, multiplicity)| Root { expr, multiplicity })
            .collect(),
        completeness: Completeness::Complete,
    }
}

fn poly_ratio(numerator: &MultiPoly, denominator: &MultiPoly) -> Result<Expr, Unsupported> {
    if let Some(quotient) = numerator.exact_div_by(denominator)? {
        return Ok(quotient.to_expr());
    }
    if let Some(value) = denominator.as_constant() {
        let inverse = Rat::one().checked_div(value).map_err(num_error)?;
        return Ok(numerator.checked_scale(&inverse)?.to_expr());
    }
    ratio_expr(&numerator.to_expr(), denominator)
}

fn ratio_expr(numerator: &Expr, denominator: &MultiPoly) -> Result<Expr, Unsupported> {
    let inverse = Expr::pow(denominator.to_expr(), Expr::int(-1));
    canon(&Expr::mul(vec![numerator.clone(), inverse]))
}

fn guard(op: RelOp, poly: &MultiPoly) -> Result<Guard, Unsupported> {
    canonical_guard(op, poly.to_expr(), Expr::int(0))
}

fn condition(base: &[Guard], extra: Option<Guard>) -> Condition {
    Condition::from_guards(base.iter().cloned().chain(extra))
}

fn domain_of(condition: &Condition) -> Domain {
    let mut domain = Domain::real();
    for guard in condition.guards() {
        let constraint = match guard.op() {
            RelOp::Eq => Constraint::zero(guard.lhs().clone()),
            RelOp::Neq => Constraint::non_zero(guard.lhs().clone()),
            RelOp::Gt => Constraint::positive(guard.lhs().clone()),
            RelOp::Ge => Constraint::non_negative(guard.lhs().clone()),
            RelOp::Lt => Constraint::negative(guard.lhs().clone()),
            RelOp::Le => {
                Constraint::non_negative(Expr::mul(vec![Expr::int(-1), guard.lhs().clone()]))
            }
        };
        domain.insert(constraint);
    }
    domain
}

fn affine_single_parameter(poly: &MultiPoly) -> Result<Option<(SymbolId, Rat)>, Unsupported> {
    let mut symbol: Option<SymbolId> = None;
    let mut linear = Rat::zero();
    let mut constant = Rat::zero();
    for (monomial, coefficient) in poly.terms() {
        match monomial.len() {
            0 => constant = coefficient.clone(),
            1 => {
                let Some((name, exponent)) = monomial.iter().next() else {
                    return Ok(None);
                };
                if *exponent != 1 || symbol.as_ref().is_some_and(|prev| prev != name) {
                    return Ok(None);
                }
                symbol = Some(name.clone());
                linear = coefficient.clone();
            }
            _ => return Ok(None),
        }
    }
    let Some(name) = symbol else {
        return Ok(None);
    };
    if linear.is_zero() {
        return Ok(None);
    }
    let root = constant.neg_val().checked_div(&linear).map_err(num_error)?;
    Ok(Some((name, root)))
}

fn reduce_under_zero(poly: &MultiPoly, parameter: &MultiPoly) -> Result<MultiPoly, Unsupported> {
    if poly.exact_div_by(parameter)?.is_some() {
        return Ok(MultiPoly::zero());
    }
    match affine_single_parameter(parameter)? {
        Some((symbol, root)) => poly.substitute_var(&symbol, &MultiPoly::constant(root)),
        None => Ok(poly.clone()),
    }
}
