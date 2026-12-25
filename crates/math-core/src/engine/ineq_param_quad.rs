//! Quadratic parametric inequality answers and branch splitting.

use core::cmp::Ordering;

use crate::ast::{Answer, Bound, Expr, FuncKind, Interval, RelOp, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::ineq_param::{Branch, branch, condition, flip, guard, obligation_for};
use super::poly_extract::num_error;

pub(super) fn no_solution() -> Answer {
    Answer::NoSolution {
        base_set: crate::ast::BaseSet::Real,
    }
}

pub(super) fn all_reals(var: &SymbolId) -> Answer {
    answer(var, vec![Interval::all_reals()])
}

fn answer(var: &SymbolId, intervals: Vec<Interval>) -> Answer {
    Answer::IntervalSet {
        var: var.clone(),
        intervals,
    }
}

fn point(var: &SymbolId, value: Expr) -> Answer {
    answer(var, vec![Interval::point(value)])
}

fn rays(var: &SymbolId, value: Expr) -> Result<Answer, Unsupported> {
    Ok(answer(
        var,
        vec![
            Interval::new(Bound::neg_inf(), Bound::open(value.clone()))?,
            Interval::new(Bound::open(value), Bound::pos_inf())?,
        ],
    ))
}

fn outside(var: &SymbolId, value: Expr, inside: bool) -> Result<Answer, Unsupported> {
    let lower = Expr::mul(vec![Expr::int(-1), value.clone()]);
    let (first, second) = if inside {
        (Bound::open(lower), Bound::open(value))
    } else {
        (Bound::closed(lower), Bound::closed(value))
    };
    Ok(answer(
        var,
        vec![
            Interval::new(Bound::neg_inf(), first)?,
            Interval::new(second, Bound::pos_inf())?,
        ],
    ))
}

fn segment(var: &SymbolId, value: Expr, closed: bool) -> Result<Answer, Unsupported> {
    let lower = Expr::mul(vec![Expr::int(-1), value.clone()]);
    let (first, second) = if closed {
        (Bound::closed(lower), Bound::closed(value))
    } else {
        (Bound::open(lower), Bound::open(value))
    };
    Ok(answer(var, vec![Interval::new(first, second)?]))
}

pub(super) fn ray(var: &SymbolId, op: RelOp, value: Expr) -> Result<Answer, Unsupported> {
    Ok(match op {
        RelOp::Lt => answer(
            var,
            vec![Interval::new(Bound::neg_inf(), Bound::open(value))?],
        ),
        RelOp::Le => answer(
            var,
            vec![Interval::new(Bound::neg_inf(), Bound::closed(value))?],
        ),
        RelOp::Gt => answer(
            var,
            vec![Interval::new(Bound::open(value), Bound::pos_inf())?],
        ),
        RelOp::Ge => answer(
            var,
            vec![Interval::new(Bound::closed(value), Bound::pos_inf())?],
        ),
        RelOp::Neq => rays(var, value)?,
        RelOp::Eq => point(var, value),
    })
}

fn sqrt_expr(value: &MultiPoly) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![value.to_expr()])
}

fn quadratic_answer(
    op: RelOp,
    region: Ordering,
    shift: &MultiPoly,
    var: &SymbolId,
) -> Result<Answer, Unsupported> {
    let root = sqrt_expr(shift);
    Ok(match region {
        Ordering::Less => {
            if matches!(op, RelOp::Gt | RelOp::Ge | RelOp::Neq) {
                all_reals(var)
            } else {
                no_solution()
            }
        }
        Ordering::Equal => match op {
            RelOp::Gt | RelOp::Neq => rays(var, Expr::int(0))?,
            RelOp::Ge => all_reals(var),
            RelOp::Le => point(var, Expr::int(0)),
            RelOp::Lt | RelOp::Eq => no_solution(),
        },
        Ordering::Greater => match op {
            RelOp::Gt => outside(var, root, true)?,
            RelOp::Ge => outside(var, root, false)?,
            RelOp::Lt => segment(var, root, false)?,
            RelOp::Le => segment(var, root, true)?,
            RelOp::Neq => {
                let lower = Expr::mul(vec![Expr::int(-1), root.clone()]);
                answer(
                    var,
                    vec![
                        Interval::new(Bound::neg_inf(), Bound::open(lower.clone()))?,
                        Interval::new(Bound::open(lower), Bound::open(root.clone()))?,
                        Interval::new(Bound::open(root), Bound::pos_inf())?,
                    ],
                )
            }
            RelOp::Eq => no_solution(),
        },
    })
}

pub(super) fn quadratic_branches(
    op: RelOp,
    coefficient: &MultiPoly,
    constant: &MultiPoly,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    let Some(scale) = coefficient.as_constant() else {
        return Ok(Vec::new());
    };
    if scale.is_zero() {
        return Ok(Vec::new());
    }
    let (op, abs_scale, scaled_const) = if scale.is_negative() {
        (flip(op), scale.neg_val(), constant.checked_neg()?)
    } else {
        (op, scale.clone(), constant.clone())
    };
    let inverse = Rat::one().checked_div(&abs_scale).map_err(num_error)?;
    let shift = scaled_const.checked_neg()?.checked_scale(&inverse)?;
    let negative = guard(RelOp::Lt, &shift)?;
    let zero = guard(RelOp::Eq, &shift)?;
    let positive = guard(RelOp::Gt, &shift)?;
    Ok(vec![
        quadratic_branch(vec![negative], op, Ordering::Less, &shift, var)?,
        quadratic_branch(vec![zero], op, Ordering::Equal, &shift, var)?,
        quadratic_branch(vec![positive], op, Ordering::Greater, &shift, var)?,
    ])
}

fn quadratic_branch(
    guards: Vec<crate::ast::Guard>,
    op: RelOp,
    region: Ordering,
    shift: &MultiPoly,
    var: &SymbolId,
) -> Result<Branch, Unsupported> {
    let answer = quadratic_answer(op, region, shift, var)?;
    let obligation = obligation_for(&answer);
    Ok(branch(condition(guards), answer, obligation))
}

/// True when `a*x^2 + b*x + c op 0` is supported by the parametric quadratic solver.
pub(super) fn is_supported_quadratic(
    coefficients: &std::collections::BTreeMap<u32, MultiPoly>,
    var: &SymbolId,
) -> bool {
    if super::ineq_param_quad_gen::supports_general_quadratic(coefficients, var) {
        return true;
    }
    let Some(a_poly) = coefficients.get(&2) else {
        return false;
    };
    let Some(a_rat) = a_poly.as_constant() else {
        return false;
    };
    if a_rat.is_zero() {
        return false;
    }
    let Some(b_poly) = coefficients.get(&1).filter(|v| !v.is_zero()) else {
        return true;
    };
    let c_poly = coefficients
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero);
    let Ok(four_a) = a_rat.checked_mul(&Rat::from_i64(4)) else {
        return false;
    };
    let Ok(disc) = b_poly.checked_mul(b_poly).and_then(|b2| {
        c_poly
            .checked_scale(&four_a)
            .and_then(|f| b2.checked_sub(&f))
    }) else {
        return false;
    };
    let Some((q, scale)) = super::parametric_guards::perfect_square_poly(&disc) else {
        return false;
    };
    let Ok(Some(_)) = scale.checked_exact_sqrt() else {
        return false;
    };
    let syms = q.to_expr().free_symbols();
    syms.len() == 1 && q.degree_in(syms.iter().next().unwrap_or(var)) == 1
}

/// Solves `a*x^2 + b*x + c op 0` for nonzero rational `a` when `b^2 - 4*a*c = s * q(p)^2`
/// with `s > 0` a rational square and `q(p)` linear in a single parameter `p`.
pub(super) fn factored_quadratic_branches(
    op: RelOp,
    a_poly: &MultiPoly,
    b_poly: &MultiPoly,
    c_poly: &MultiPoly,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    let Some(a_rat) = a_poly.as_constant() else {
        return Ok(Vec::new());
    };
    if a_rat.is_zero() {
        return Ok(Vec::new());
    }
    // Normalize so leading coefficient > 0.
    let (op, a, b, c) = if a_rat.is_negative() {
        (
            flip(op),
            a_rat.neg_val(),
            b_poly.checked_neg()?,
            c_poly.checked_neg()?,
        )
    } else {
        (op, a_rat.clone(), b_poly.clone(), c_poly.clone())
    };
    let four_a = a.checked_mul(&Rat::from_i64(4)).map_err(num_error)?;
    let disc = b.checked_mul(&b)?.checked_sub(&c.checked_scale(&four_a)?)?;
    let Some((q, scale)) = super::parametric_guards::perfect_square_poly(&disc) else {
        return Ok(Vec::new());
    };
    let Ok(Some(sqrt_scale)) = scale.checked_exact_sqrt() else {
        return Ok(Vec::new());
    };
    let q_scaled = q.checked_scale(&sqrt_scale)?;
    let q_expr = q_scaled.to_expr();
    let syms = q_expr.free_symbols();
    if syms.len() != 1 || q_scaled.degree_in(syms.iter().next().unwrap_or(var)) != 1 {
        return Ok(Vec::new());
    }
    let inv_2a = a
        .checked_mul(&Rat::from_i64(2))
        .and_then(|v| v.checked_recip())
        .map_err(num_error)?;
    let neg_b = b.checked_neg()?;
    let r_lo = neg_b.checked_sub(&q_scaled)?.checked_scale(&inv_2a)?;
    let r_hi = neg_b.checked_add(&q_scaled)?.checked_scale(&inv_2a)?;
    let r_mid = neg_b.checked_scale(&inv_2a)?;
    let mut out = Vec::with_capacity(3);
    for (sign, lo, hi) in [
        (RelOp::Lt, &r_hi, &r_lo),
        (RelOp::Eq, &r_mid, &r_mid),
        (RelOp::Gt, &r_lo, &r_hi),
    ] {
        let cond = condition(vec![guard(sign, &q_scaled)?]);
        let ans = if sign == RelOp::Eq {
            let root = crate::canon::canon(&super::parametric_helpers::substitute_parameters(
                &r_mid.to_expr(),
                &cond,
            ))?;
            double_root_answer(op, root, var)?
        } else {
            distinct_roots_answer(op, lo.to_expr(), hi.to_expr(), var)?
        };
        let obl = obligation_for(&ans);
        out.push(branch(cond, ans, obl));
    }
    Ok(out)
}

pub(super) fn double_root_answer(
    op: RelOp,
    root: Expr,
    var: &SymbolId,
) -> Result<Answer, Unsupported> {
    Ok(match op {
        RelOp::Gt | RelOp::Neq => rays(var, root)?,
        RelOp::Ge => all_reals(var),
        RelOp::Le => point(var, root),
        RelOp::Lt | RelOp::Eq => no_solution(),
    })
}

pub(super) fn distinct_roots_answer(
    op: RelOp,
    lo: Expr,
    hi: Expr,
    var: &SymbolId,
) -> Result<Answer, Unsupported> {
    Ok(match op {
        RelOp::Lt => answer(var, vec![Interval::new(Bound::open(lo), Bound::open(hi))?]),
        RelOp::Le => answer(
            var,
            vec![Interval::new(Bound::closed(lo), Bound::closed(hi))?],
        ),
        RelOp::Gt => answer(
            var,
            vec![
                Interval::new(Bound::neg_inf(), Bound::open(lo))?,
                Interval::new(Bound::open(hi), Bound::pos_inf())?,
            ],
        ),
        RelOp::Ge => answer(
            var,
            vec![
                Interval::new(Bound::neg_inf(), Bound::closed(lo))?,
                Interval::new(Bound::closed(hi), Bound::pos_inf())?,
            ],
        ),
        RelOp::Neq => answer(
            var,
            vec![
                Interval::new(Bound::neg_inf(), Bound::open(lo.clone()))?,
                Interval::new(Bound::open(lo), Bound::open(hi.clone()))?,
                Interval::new(Bound::open(hi), Bound::pos_inf())?,
            ],
        ),
        RelOp::Eq => no_solution(),
    })
}
