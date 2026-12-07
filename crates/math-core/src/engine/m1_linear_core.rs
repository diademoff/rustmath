//! Algebraic helpers for the textbook M1 linear solver.

use crate::ast::{
    Answer, Completeness, Domain, Expr, Obligation, RelOp, Root, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep};
use super::poly_extract::rat_expr;

pub(crate) fn coefficient_expr(value: &Rat, var: &SymbolId) -> Expr {
    let symbol = Expr::Symbol(var.clone());
    if value.is_one() {
        symbol
    } else if value.neg_val().is_one() {
        Expr::mul(vec![Expr::int(-1), symbol])
    } else {
        Expr::mul(vec![rat_expr(value), symbol])
    }
}

pub(crate) fn linear_side(value: &Rat, constant: &Rat, var: &SymbolId) -> Expr {
    let variable = coefficient_expr(value, var);
    if value.is_zero() {
        rat_expr(constant)
    } else if constant.is_zero() {
        variable
    } else {
        Expr::add(vec![variable, rat_expr(constant)])
    }
}

pub(crate) fn denominator_lcm(expr: &Expr, current: i64) -> i64 {
    match expr {
        Expr::Rat(value) => match value.denom().to_i64() {
            Some(denom) if denom != 0 => lcm(current, denom),
            _ => current,
        },
        Expr::Pow(base, exponent) if exponent.as_ref() == &Expr::int(-1) => {
            if let Expr::Int(value) = base.as_ref()
                && let Some(denom) = value.to_i64()
            {
                return lcm(current, denom);
            }
            denominator_lcm(base, current)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => items
            .iter()
            .fold(current, |acc, item| denominator_lcm(item, acc)),
        Expr::Pow(base, exponent) => denominator_lcm(exponent, denominator_lcm(base, current)),
        Expr::Func(_, args) => args
            .iter()
            .fold(current, |acc, arg| denominator_lcm(arg, acc)),
        Expr::Rel(_, left, right) => denominator_lcm(right, denominator_lcm(left, current)),
        _ => current,
    }
}

#[cfg(test)]
use super::steps_m1_arith::gcd;
pub(crate) use super::steps_m1_arith::lcm;

pub(crate) fn scale(expr: &Expr, factor: i64) -> Result<Expr, Unsupported> {
    let Some((left, right)) = sides(expr) else {
        return Ok(expr.clone());
    };
    Ok(Expr::rel(
        RelOp::Eq,
        canon(&mul(left, Expr::int(factor)))?,
        canon(&mul(right, Expr::int(factor)))?,
    ))
}

pub(crate) fn distribute(items: &[Expr], index: usize) -> Option<Expr> {
    let Expr::Add(terms) = items.get(index)? else {
        return None;
    };
    let others = items
        .iter()
        .enumerate()
        .filter(|(position, _)| *position != index)
        .map(|(_, item)| item.clone())
        .collect::<Vec<_>>();
    let distributed = terms
        .iter()
        .map(|term| {
            let mut factors = others.clone();
            factors.push(term.clone());
            Expr::mul(factors)
        })
        .collect::<Vec<_>>();
    Some(Expr::add(distributed))
}

pub(crate) fn replace(items: &[Expr], index: usize, value: Expr) -> Expr {
    let mut next = items.to_vec();
    next[index] = value;
    Expr::mul(next)
}

pub(crate) fn expand_mul(items: &[Expr]) -> Result<Option<(Expr, Expr)>, Unsupported> {
    if let Some(index) = items.iter().position(|item| matches!(item, Expr::Add(_)))
        && let Some(distributed) = distribute(items, index)
    {
        let factor = items
            .iter()
            .enumerate()
            .find(|(position, _)| *position != index)
            .map(|(_, item)| item.clone())
            .unwrap_or_else(|| Expr::int(1));
        return Ok(Some((canon(&distributed)?, factor)));
    }
    for (index, item) in items.iter().enumerate() {
        if let Some((value, factor)) = expand_node(item)? {
            return Ok(Some((replace(items, index, value), factor)));
        }
    }
    Ok(None)
}

pub(crate) fn expand_node(expr: &Expr) -> Result<Option<(Expr, Expr)>, Unsupported> {
    match expr {
        Expr::Mul(items) => expand_mul(items),
        Expr::Add(items) => {
            for (index, item) in items.iter().enumerate() {
                if let Some((value, factor)) = expand_node(item)? {
                    let mut next = items.to_vec();
                    next[index] = value;
                    return Ok(Some((Expr::add(next), factor)));
                }
            }
            Ok(None)
        }
        Expr::Pow(base, exponent) => {
            if let Some((value, factor)) = expand_node(base)? {
                return Ok(Some((Expr::pow(value, exponent.as_ref().clone()), factor)));
            }
            if let Some((value, factor)) = expand_node(exponent)? {
                return Ok(Some((Expr::pow(base.as_ref().clone(), value), factor)));
            }
            Ok(None)
        }
        Expr::Func(kind, args) => {
            for (index, arg) in args.iter().enumerate() {
                if let Some((value, factor)) = expand_node(arg)? {
                    let mut next = args.clone();
                    next[index] = value;
                    return Ok(Some((Expr::func(*kind, next), factor)));
                }
            }
            Ok(None)
        }
        Expr::Rel(op, left, right) => {
            if let Some((value, factor)) = expand_node(left)? {
                return Ok(Some((
                    Expr::rel(*op, value, right.as_ref().clone()),
                    factor,
                )));
            }
            if let Some((value, factor)) = expand_node(right)? {
                return Ok(Some((Expr::rel(*op, left.as_ref().clone(), value), factor)));
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

pub(crate) fn root_answer(root: &Rat) -> Answer {
    Answer::RootSet {
        roots: vec![Root {
            expr: rat_expr(root),
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    }
}

pub(crate) fn conclusion(root: &Expr, var: &SymbolId) -> KernelStep {
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root.clone());
    step(
        "kernel_verify_answer",
        after,
        Obligation::RootIsolation { degree: 1 },
        vec![root.clone()],
        StepKind::Conclusion,
    )
}

pub(crate) fn verify_constant(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((left, right)) = sides(current) else {
        return Ok(None);
    };
    let left = canon(left)?;
    let right = canon(right)?;
    if left == right {
        return Ok(single(
            step(
                "linear_identity",
                current.clone(),
                Obligation::IdentityProof,
                Vec::new(),
                StepKind::Conclusion,
            ),
            Some(Answer::Identity(Domain::real())),
        ));
    }
    Ok(single(
        step(
            "linear_no_solution",
            current.clone(),
            Obligation::NoSolutionProof,
            vec![left, right],
            StepKind::Conclusion,
        ),
        Some(Answer::NoSolution {
            base_set: crate::ast::BaseSet::Real,
        }),
    ))
}

pub(crate) fn constant_case(left: &Rat, right: &Rat) -> Option<KernelOutcome> {
    if left == right {
        return single(
            step(
                "linear_identity",
                Expr::rel(RelOp::Eq, rat_expr(left), rat_expr(right)),
                Obligation::IdentityProof,
                Vec::new(),
                StepKind::Conclusion,
            ),
            Some(Answer::Identity(Domain::real())),
        );
    }
    single(
        step(
            "linear_no_solution",
            Expr::rel(RelOp::Eq, rat_expr(left), rat_expr(right)),
            Obligation::NoSolutionProof,
            vec![rat_expr(left), rat_expr(right)],
            StepKind::Conclusion,
        ),
        Some(Answer::NoSolution {
            base_set: crate::ast::BaseSet::Real,
        }),
    )
}

pub(crate) fn root_answer_from_expr(root: &Expr) -> Answer {
    Answer::RootSet {
        roots: vec![Root {
            expr: root.clone(),
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    }
}

pub(crate) fn step(
    rule: &'static str,
    after: Expr,
    obligation: Obligation,
    args: Vec<Expr>,
    kind: StepKind,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args,
        kind,
        rule: Some(rule),
        detail: None,
        substeps: Vec::new(),
    }
}

pub(crate) fn single(outcome: KernelStep, answer: Option<Answer>) -> Option<KernelOutcome> {
    Some(KernelOutcome {
        step: outcome,
        answer,
        guards: Vec::new(),
        extra_steps: Vec::new(),
    })
}

pub(crate) fn mul(left: &Expr, right: Expr) -> Expr {
    Expr::mul(vec![left.clone(), right])
}

pub(crate) fn subtract(left: &Expr, right: &Expr) -> Expr {
    Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ])
}

pub(crate) fn sides(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => Some((left, right)),
        _ => None,
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn lcm_and_gcd_are_exact() {
        assert_eq!(lcm(4, 6), 12);
        assert_eq!(gcd(18, 12), 6);
    }

    #[test]
    fn coefficient_expression_handles_signs() {
        let var = SymbolId::new("x");
        assert_eq!(coefficient_expr(&Rat::one(), &var), Expr::sym("x"));
        assert_eq!(
            coefficient_expr(&Rat::from_i64(-1), &var),
            Expr::mul(vec![Expr::int(-1), Expr::sym("x")])
        );
    }
}
