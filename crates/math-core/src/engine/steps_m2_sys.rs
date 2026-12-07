//! Additive textbook rewrites for M2 equations and inequalities.
#![forbid(unsafe_code)]

use crate::ast::{
    AssignRole, CalcKind, CalcLine, Confidence, Expr, FuncKind, Obligation, PhaseId, RelOp,
    StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;

use super::abs_eq;
use super::kernels::{KernelOutcome, outcome};
use super::poly_extract;
use super::transcendental_eq::{ExpStep, exp_apply};
fn equation_parts(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => Some((left.as_ref(), right.as_ref())),
        _ => None,
    }
}

pub(crate) fn align_exp_base(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(ExpStep::SameBase(relation)) = exp_apply(problem, var)? else {
        return super::eq_kernels_trans::isolate_scaled(current, problem);
    };
    let Some((exponent, value)) = equation_parts(&relation) else {
        return Ok(None);
    };
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let base = match (left, right) {
        (Expr::Pow(base, power), _) if power.as_ref() == exponent => base.as_ref().clone(),
        (_, Expr::Pow(base, power)) if power.as_ref() == exponent => base.as_ref().clone(),
        _ => return Ok(None),
    };
    let after = Expr::rel(
        RelOp::Eq,
        Expr::pow(base.clone(), exponent.clone()),
        Expr::pow(base.clone(), value.clone()),
    );
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::EqAddSub,
        None,
        vec![base, exponent.clone(), value.clone()],
    )))
}

fn abs_inner(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, args) => args.first(),
        _ => None,
    }
}

pub(crate) fn abs_split(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let (inner, other) = if let Some(inner) = abs_inner(left) {
        (inner, abs_inner(right).unwrap_or(right))
    } else if let Some(inner) = abs_inner(right) {
        (inner, left)
    } else {
        return Ok(None);
    };
    if crate::canon::surd::QuadSurd::try_from_expr(&canon(other)?)?
        .is_some_and(|value| value.sign_real().ok() == Some(core::cmp::Ordering::Less))
    {
        return Ok(None);
    }
    let difference = Expr::add(vec![
        inner.clone(),
        Expr::mul(vec![Expr::int(-1), other.clone()]),
    ]);
    let sum = Expr::add(vec![inner.clone(), other.clone()]);
    let after = Expr::rel(RelOp::Eq, Expr::mul(vec![difference, sum]), Expr::int(0));
    if after == *current {
        return Ok(None);
    }
    let mut result = outcome(
        after,
        Obligation::ImplicationStep,
        None,
        vec![inner.clone(), other.clone()],
    );
    if let Some(items) = abs_eq::split_items(problem, var) {
        result.step.detail = Some(abs_eq::split_detail(items));
    }
    Ok(Some(result))
}

fn radical_term(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _))
}

pub(crate) fn isolate_radical(
    current: &Expr,
    problem: &Expr,
    _target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let (side, other) = if radical_term(left) || radical_term(right) {
        return Ok(None);
    } else if let Expr::Add(terms) = left {
        (terms, right)
    } else if let Expr::Add(terms) = right {
        (terms, left)
    } else {
        return Ok(None);
    };
    let mut radical = None;
    let mut rest = Vec::new();
    for term in side {
        if radical.is_none() && radical_term(term) {
            radical = Some(term.clone());
        } else if radical_term(term) {
            // Two-radical equations are squared directly by the kernel.
            return Ok(None);
        } else {
            rest.push(term.clone());
        }
    }
    let Some(radical) = radical else {
        return Ok(None);
    };
    let mut terms = vec![other.clone()];
    terms.extend(
        rest.into_iter()
            .map(|term| Expr::mul(vec![Expr::int(-1), term])),
    );
    let after = canon(&Expr::rel(RelOp::Eq, radical, Expr::add(terms)))?;
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(after, Obligation::EqAddSub, None, Vec::new())))
}

pub(crate) fn substitute_exponential(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    if exponential_terms(problem, var) < 2 {
        return Ok(None);
    }
    if super::eq_kernels::quadratic_exp_solution(problem, var)?.is_none() {
        return Ok(None);
    }
    let Some(base) = super::transcendental_eq::substitution_base(problem, var) else {
        return Ok(None);
    };
    let line = CalcLine {
        kind: CalcKind::Assign {
            role: AssignRole::SubExpr,
        },
        lhs: Some(Expr::sym("t")),
        var: Some(var.clone()),
        formula: None,
        chain: vec![base],
        confidence: Confidence::Proved,
    };
    let mut result = outcome(current.clone(), Obligation::EqAddSub, None, Vec::new());
    result.step.kind = StepKind::Conclusion;
    result.step.detail = Some(StepDetail::Calculations(vec![line]));
    Ok(Some(result))
}

fn exponential_terms(problem: &Expr, var: &SymbolId) -> usize {
    let Some(residual) = poly_extract::equation_residual(problem) else {
        return 0;
    };
    let mut count = 0;
    for term in super::eq_kernels_trans::flatten_terms(&residual) {
        if super::eq_kernels_trans::has_var_power(&term, var) {
            count += 1;
        }
    }
    count
}

pub(crate) fn linear_inequality_phase(
    phase: PhaseId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Expr::Rel(_, _, _) = current else {
        return Ok(None);
    };
    match phase {
        PhaseId::MoveConstsRight => move_const_right(current, var),
        PhaseId::CombineLikeTerms => {
            let Expr::Rel(op, left, right) = current else {
                return Ok(None);
            };
            let after = Expr::rel(*op, canon(left)?, canon(right)?);
            if after == *current {
                return Ok(None);
            }
            Ok(Some(outcome(
                after,
                Obligation::InequalityPreserved {
                    scale: None,
                    flipped: false,
                },
                None,
                Vec::new(),
            )))
        }
        PhaseId::MoveVarsLeft => move_vars_left(current, var, problem),
        _ => Ok(None),
    }
}

fn move_const_right(current: &Expr, var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Rel(op, left, right) = current else {
        return Ok(None);
    };
    let (left, right) = (left.as_ref(), right.as_ref());
    if right.free_symbols().contains(var) {
        return Ok(None);
    }
    let Expr::Add(terms) = left else {
        return Ok(None);
    };
    let mut variable = None;
    let mut constants = Vec::new();
    for term in terms {
        if term.free_symbols().contains(var) {
            if variable.replace(term.clone()).is_some() {
                return Ok(None);
            }
        } else {
            constants.push(term.clone());
        }
    }
    let Some(variable) = variable else {
        return Ok(None);
    };
    if constants.is_empty() {
        return Ok(None);
    }
    let mut rhs = vec![right.clone()];
    rhs.extend(
        constants
            .iter()
            .cloned()
            .map(|term| Expr::mul(vec![Expr::int(-1), term])),
    );
    let after = Expr::rel(*op, variable, Expr::add(rhs));
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        },
        None,
        constants,
    )))
}

fn move_vars_left(
    current: &Expr,
    var: &SymbolId,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Rel(op, _, _) = problem else {
        return Ok(None);
    };
    let Expr::Rel(_, left, right) = current else {
        return Ok(None);
    };
    let right = right.as_ref();
    if !right.free_symbols().contains(var) {
        return Ok(None);
    }
    let after = Expr::rel(
        *op,
        Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.clone()]),
        ]),
        Expr::int(0),
    );
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        },
        None,
        vec![right.clone()],
    )))
}
