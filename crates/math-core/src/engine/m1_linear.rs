//! Textbook M1 linear-equation phases without declarative pattern rewrites.

use crate::ast::{Expr, Obligation, PhaseId, RelOp, StepKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep};
use super::m1_linear_core::{
    coefficient_expr, conclusion, constant_case, denominator_lcm, expand_node, linear_side,
    root_answer, root_answer_from_expr, scale, sides, single, step, subtract, verify_constant,
};
use super::poly_extract::{self, coefficient, rat_expr};

pub(crate) use super::m1_linear_terminal::linear_final;

pub(crate) fn phase(
    phase: PhaseId,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return match phase {
            PhaseId::VerifyAnswer => verify_constant(current),
            _ => Ok(None),
        };
    };
    match phase {
        PhaseId::NormalizeSides => normalize_sides(current, var),
        PhaseId::MoveVarsLeft => move_vars_left(current, var),
        PhaseId::MoveConstsRight => move_consts_right(current, var),
        PhaseId::CombineLikeTerms => combine_like_terms(current, var),
        PhaseId::DivideLeadingCoeff => divide_leading_coeff(current, var),
        PhaseId::VerifyAnswer => verify_answer(current, var),
        _ => Ok(None),
    }
}

fn side_coeffs(side: &Expr, var: &SymbolId) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let Some(map) = poly_extract::expression_coefficients(side, var)? else {
        return Ok(None);
    };
    if map.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    Ok(Some((coefficient(&map, 1), coefficient(&map, 0))))
}

fn chained(mut steps: Vec<KernelStep>) -> Option<KernelOutcome> {
    if steps.is_empty() {
        return None;
    }
    let first = steps.remove(0);
    Some(KernelOutcome {
        step: first,
        answer: None,
        guards: Vec::new(),
        extra_steps: steps.into_iter().map(|step| (None, step)).collect(),
    })
}

fn normalize_sides(current: &Expr, _var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((left, right)) = sides(current) else {
        return Ok(None);
    };
    let factor = denominator_lcm(right, denominator_lcm(left, 1));
    let mut steps = Vec::new();
    let mut current = current.clone();
    if factor > 1 {
        let after = scale(&current, factor)?;
        if after != current {
            steps.push(step(
                "kernel_normalize_sides",
                after.clone(),
                Obligation::EqScale {
                    factor: Expr::int(factor),
                },
                vec![Expr::int(factor)],
                StepKind::Transform,
            ));
            current = after;
        }
    }
    for _ in 0..8 {
        let Some((after, factor)) = expand_node(&current)? else {
            break;
        };
        steps.push(step(
            "expand_linear_parens",
            after.clone(),
            Obligation::EqAddSub,
            vec![factor],
            StepKind::Transform,
        ));
        current = after;
    }
    Ok(chained(steps))
}

fn move_vars_left(current: &Expr, var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((left, right)) = sides(current) else {
        return Ok(None);
    };
    let Some((value, _)) = side_coeffs(right, var)? else {
        return Ok(None);
    };
    if value.is_zero() {
        return Ok(None);
    }
    let term = coefficient_expr(&value, var);
    let after = Expr::rel(
        RelOp::Eq,
        canon(&subtract(left, &term))?,
        canon(&subtract(right, &term))?,
    );
    if after == *current {
        return Ok(None);
    }
    Ok(single(
        step(
            "move_var_left",
            after,
            Obligation::EqAddSub,
            vec![term],
            StepKind::Transform,
        ),
        None,
    ))
}

fn move_consts_right(current: &Expr, var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((left, right)) = sides(current) else {
        return Ok(None);
    };
    let Some((value, constant)) = side_coeffs(left, var)? else {
        return Ok(None);
    };
    if value.is_zero() || constant.is_zero() {
        return Ok(None);
    }
    let term = rat_expr(&constant);
    let after = Expr::rel(
        RelOp::Eq,
        canon(&subtract(left, &term))?,
        canon(&subtract(right, &term))?,
    );
    if after == *current {
        return Ok(None);
    }
    Ok(single(
        step(
            "move_const_right",
            after,
            Obligation::EqAddSub,
            vec![term],
            StepKind::Transform,
        ),
        None,
    ))
}

fn combine_like_terms(
    current: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((left, right)) = sides(current) else {
        return Ok(None);
    };
    let (Some((left_value, left_const)), Some((right_value, right_const))) =
        (side_coeffs(left, var)?, side_coeffs(right, var)?)
    else {
        return Ok(None);
    };
    let after = Expr::rel(
        RelOp::Eq,
        canon(&linear_side(&left_value, &left_const, var))?,
        canon(&linear_side(&right_value, &right_const, var))?,
    );
    if after == *current {
        return Ok(None);
    }
    Ok(single(
        step(
            "combine_linear_terms",
            after,
            Obligation::EqAddSub,
            vec![rat_expr(&left_value), rat_expr(&left_const)],
            StepKind::Transform,
        ),
        None,
    ))
}

fn divide_leading_coeff(
    current: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((left, _right)) = sides(current) else {
        return Ok(None);
    };
    if matches!(left, Expr::Symbol(name) if name == var) {
        return Ok(None);
    }
    let Some(coefficients) = poly_extract::polynomial_coefficients(current, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    let value = coefficient(&coefficients, 1);
    if value.is_zero() {
        return Ok(None);
    }
    let root = coefficient(&coefficients, 0)
        .neg_val()
        .checked_div(&value)
        .map_err(poly_extract::num_error)?;
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), rat_expr(&root));
    if after == *current {
        return Ok(None);
    }
    Ok(single(
        step(
            "divide_leading_coeff",
            after,
            Obligation::RootIsolation { degree: 1 },
            vec![rat_expr(&value)],
            StepKind::Conclusion,
        ),
        Some(root_answer(&root)),
    ))
}

fn isolated_root(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Expr> {
    if matches!(left, Expr::Symbol(name) if name == var) && !right.free_symbols().contains(var) {
        return Some(right.clone());
    }
    if matches!(right, Expr::Symbol(name) if name == var) && !left.free_symbols().contains(var) {
        return Some(left.clone());
    }
    None
}

fn verify_answer(current: &Expr, var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((left, right)) = sides(current) else {
        return Ok(None);
    };
    let (Some((left_value, left_const)), Some((right_value, right_const))) =
        (side_coeffs(left, var)?, side_coeffs(right, var)?)
    else {
        return Ok(None);
    };
    if left_value.is_zero() && right_value.is_zero() {
        return Ok(constant_case(&left_const, &right_const));
    }
    let root = if let Some(root) = isolated_root(left, right, var) {
        root
    } else {
        let Some(coefficients) = poly_extract::polynomial_coefficients(current, var)? else {
            return Ok(None);
        };
        if coefficients.keys().any(|degree| *degree > 1) {
            return Ok(None);
        }
        let value = coefficient(&coefficients, 1);
        if value.is_zero() {
            return Ok(None);
        }
        let root = coefficient(&coefficients, 0)
            .neg_val()
            .checked_div(&value)
            .map_err(poly_extract::num_error)?;
        rat_expr(&root)
    };
    Ok(single(
        conclusion(&root, var),
        Some(root_answer_from_expr(&root)),
    ))
}
