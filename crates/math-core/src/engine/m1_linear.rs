//! Textbook M1 linear-equation phases without declarative pattern rewrites.

use crate::ast::{Expr, Obligation, PhaseId, RelOp, StepKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep};
use super::m1_linear_core::{
    coefficient_expr, conclusion, constant_case, denominator_lcm, expand_node, linear_side,
    root_answer, root_answer_from_expr, scale, sides, single, step, subtract, verify_constant,
};
use super::m1_linear_terminal::{
    surd_coeff_expr, surd_equation_coeffs, surd_linear_side, surd_side_coeffs,
};
use super::poly_extract::{self, coefficient, rat_expr};

pub(crate) use super::m1_linear_terminal::{linear_final, surd_linear_degree};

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

fn normalize_sides(current: &Expr, var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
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
    cancel_higher_degree_terms(&current, var, &mut steps)?;
    Ok(chained(steps))
}

fn cancel_higher_degree_terms(
    current: &Expr,
    var: &SymbolId,
    steps: &mut Vec<KernelStep>,
) -> Result<(), Unsupported> {
    let Some((left, right)) = sides(current) else {
        return Ok(());
    };
    if side_coeffs(left, var)?.is_some() && side_coeffs(right, var)?.is_some() {
        return Ok(());
    }
    let Some(coeffs) = poly_extract::polynomial_coefficients(current, var)? else {
        return Ok(());
    };
    if coeffs.keys().any(|degree| *degree > 1) {
        return Ok(());
    }
    let expanded = Expr::rel(
        RelOp::Eq,
        crate::canon::canon_expand(left)?,
        crate::canon::canon_expand(right)?,
    );
    if expanded != *current {
        steps.push(step(
            "kernel_normalize_standard_form",
            expanded.clone(),
            Obligation::EqAddSub,
            Vec::new(),
            StepKind::Transform,
        ));
    }
    let linear_lhs = canon(&linear_side(
        &coefficient(&coeffs, 1),
        &coefficient(&coeffs, 0),
        var,
    ))?;
    let collapsed = Expr::rel(RelOp::Eq, linear_lhs, Expr::int(0));
    if collapsed != expanded {
        steps.push(step(
            "combine_linear_terms",
            collapsed,
            Obligation::EqAddSub,
            vec![
                rat_expr(&coefficient(&coeffs, 1)),
                rat_expr(&coefficient(&coeffs, 0)),
            ],
            StepKind::Transform,
        ));
    }
    Ok(())
}

fn move_vars_left(current: &Expr, var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((left, right)) = sides(current) else {
        return Ok(None);
    };
    let term = if let Some((value, _)) = side_coeffs(right, var)? {
        if value.is_zero() {
            return Ok(None);
        }
        coefficient_expr(&value, var)
    } else if let Some((value, _)) = surd_side_coeffs(right, var)? {
        if value.is_zero() {
            return Ok(None);
        }
        surd_coeff_expr(&value, var)?
    } else {
        return Ok(None);
    };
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
    let term = if let Some((value, constant)) = side_coeffs(left, var)? {
        if value.is_zero() || constant.is_zero() {
            return Ok(None);
        }
        rat_expr(&constant)
    } else if let Some((value, constant)) = surd_side_coeffs(left, var)? {
        if value.is_zero() || constant.is_zero() {
            return Ok(None);
        }
        canon(&constant.to_expr())?
    } else {
        return Ok(None);
    };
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
    let (after, args) = if let (Some((lv, lc)), Some((rv, rc))) =
        (side_coeffs(left, var)?, side_coeffs(right, var)?)
    {
        let after = Expr::rel(
            RelOp::Eq,
            canon(&linear_side(&lv, &lc, var))?,
            canon(&linear_side(&rv, &rc, var))?,
        );
        (after, vec![rat_expr(&lv), rat_expr(&lc)])
    } else if let (Some((lv, lc)), Some((rv, rc))) =
        (surd_side_coeffs(left, var)?, surd_side_coeffs(right, var)?)
    {
        let after = Expr::rel(
            RelOp::Eq,
            surd_linear_side(&lv, &lc, var)?,
            surd_linear_side(&rv, &rc, var)?,
        );
        (after, vec![canon(&lv.to_expr())?, canon(&lc.to_expr())?])
    } else {
        return Ok(None);
    };
    if after == *current {
        return Ok(None);
    }
    Ok(single(
        step(
            "combine_linear_terms",
            after,
            Obligation::EqAddSub,
            args,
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
        return divide_surd_leading(current, var);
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

fn divide_surd_leading(
    current: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((a, b)) = surd_equation_coeffs(current, var)? else {
        return Ok(None);
    };
    if a.is_zero() {
        return Ok(None);
    }
    let Ok(neg_b) = QuadSurd::from_rat(&Rat::zero()).checked_sub(&b) else {
        return Ok(None);
    };
    let Ok(root_surd) = neg_b.checked_div(&a) else {
        return Ok(None);
    };
    let root = canon(&root_surd.to_expr())?;
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root.clone());
    if after == *current {
        return Ok(None);
    }
    Ok(single(
        step(
            "divide_leading_coeff",
            after,
            Obligation::RootIsolation { degree: 1 },
            vec![canon(&a.to_expr())?],
            StepKind::Conclusion,
        ),
        Some(root_answer_from_expr(&root)),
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
    if let (Some((left_value, left_const)), Some((right_value, right_const))) =
        (side_coeffs(left, var)?, side_coeffs(right, var)?)
    {
        if left_value.is_zero() && right_value.is_zero() {
            return Ok(constant_case(&left_const, &right_const));
        }
    } else if let Some((a, _)) = surd_equation_coeffs(current, var)? {
        if a.is_zero() {
            return verify_constant(current);
        }
    } else {
        return Ok(None);
    }
    let root = if let Some(root) = isolated_root(left, right, var) {
        root
    } else if let Some(coefficients) = poly_extract::polynomial_coefficients(current, var)? {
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
    } else {
        let Some((a, b)) = surd_equation_coeffs(current, var)? else {
            return Ok(None);
        };
        if a.is_zero() {
            return Ok(None);
        }
        let Ok(neg_b) = QuadSurd::from_rat(&Rat::zero()).checked_sub(&b) else {
            return Ok(None);
        };
        let Ok(root_surd) = neg_b.checked_div(&a) else {
            return Ok(None);
        };
        canon(&root_surd.to_expr())?
    };
    Ok(single(
        conclusion(&root, var),
        Some(root_answer_from_expr(&root)),
    ))
}
