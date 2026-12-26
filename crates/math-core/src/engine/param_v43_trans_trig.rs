//! Part A parametric trigonometric & inverse-trig equations and inequalities (`target_var = x`).
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Completeness, Expr, FuncKind, Interval, MathConst, MethodId, PeriodicFamily, RelOp,
    Report, Solution, SymbolId, Unsupported,
};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::build::{
    RawBranch, finalize_conditional, finalize_uniform, interval_condition, point_condition,
};
use super::exp_cells::no_sol;
use super::trig_angle::{LinAngle, fresh_k, lift_family, lift_pinterval, unwrap_trig_lin};
use super::trig_extra::{sin_cos_ineq_pieces, try_inv_trig_prod, try_sin_shift_sum};
use super::trig_quad;
use super::util::{clean_expr, flip_op, neg_expr, pi_expr};

/// Attempts Part A parametric trigonometric or inverse-trig solving for `target_var = var`.
pub(super) fn try_solve_trig(
    input: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::Rel(op, lhs, rhs) = input else {
        return Ok(None);
    };
    if let Some(res) = try_elem_trig(input, *op, lhs, rhs, var, param) {
        return Ok(Some(res));
    }
    if *op == RelOp::Eq {
        if let Some(res) = try_inv_trig_prod(input, lhs, rhs, var, param) {
            return Ok(Some(res));
        }
        if let Some(res) = try_sin_shift_sum(input, lhs, rhs, var, param) {
            return Ok(Some(res));
        }
    }
    Ok(trig_quad::try_trig_quad_split(
        input, *op, lhs, rhs, var, param,
    ))
}

fn try_elem_trig(
    problem: &Expr,
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let (eff_op, kind, angle, rhs_e) = if let Some((k, ang)) = unwrap_trig_lin(lhs, var)
        && !rhs.free_symbols().contains(var)
    {
        (op, k, ang, rhs)
    } else if let Some((k, ang)) = unwrap_trig_lin(rhs, var)
        && !lhs.free_symbols().contains(var)
    {
        (flip_op(op), k, ang, lhs)
    } else {
        return None;
    };
    let f_poly = UniPoly::from_expr(rhs_e, param).ok()??;
    if f_poly.degree() != Some(1) {
        return None;
    }
    let f_expr = clean_expr(rhs_e.clone());
    match kind {
        FuncKind::Tan | FuncKind::Cot => {
            solve_tan_cot_elem(problem, eff_op, kind == FuncKind::Tan, &angle, f_expr, var)
        }
        FuncKind::Sin | FuncKind::Cos => solve_sin_cos_elem(
            problem,
            eff_op,
            kind == FuncKind::Sin,
            &angle,
            &f_poly,
            f_expr,
            var,
            param,
        ),
        _ => None,
    }
}

fn solve_tan_cot_elem(
    problem: &Expr,
    op: RelOp,
    is_tan: bool,
    angle: &LinAngle,
    f_expr: Expr,
    var: &SymbolId,
) -> Option<(Solution, Report)> {
    let k_sym = fresh_k(var, &f_expr);
    let half_pi = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let pi = Expr::constant(MathConst::Pi);
    let inv_e = Expr::func(
        if is_tan {
            FuncKind::Atan
        } else {
            FuncKind::Acot
        },
        vec![f_expr],
    );
    if op == RelOp::Eq {
        let fam = lift_family(inv_e, &Rat::one(), angle, &k_sym)?;
        let ans = Answer::PeriodicSet {
            var: var.clone(),
            families: vec![fam],
            completeness: Completeness::Complete,
        };
        return finalize_uniform(problem, var, ans, MethodId::TrigEquation);
    }
    let (lo, hi, lc, hc) = tan_cot_bounds(op, is_tan, inv_e, half_pi, pi)?;
    let iv = lift_pinterval(lo, hi, lc, hc, &Rat::one(), angle, &k_sym)?;
    let ans = Answer::PeriodicIntervalSet {
        var: var.clone(),
        intervals: vec![iv],
    };
    finalize_uniform(problem, var, ans, MethodId::TrigInequality)
}

fn tan_cot_bounds(
    op: RelOp,
    is_tan: bool,
    inv_e: Expr,
    half_pi: Expr,
    pi: Expr,
) -> Option<(Expr, Expr, bool, bool)> {
    if is_tan {
        match op {
            RelOp::Ge => Some((inv_e, half_pi, true, false)),
            RelOp::Gt => Some((inv_e, half_pi, false, false)),
            RelOp::Le => Some((neg_expr(half_pi), inv_e, false, true)),
            RelOp::Lt => Some((neg_expr(half_pi), inv_e, false, false)),
            _ => None,
        }
    } else {
        match op {
            RelOp::Ge => Some((Expr::int(0), inv_e, false, true)),
            RelOp::Gt => Some((Expr::int(0), inv_e, false, false)),
            RelOp::Le => Some((inv_e, pi, true, false)),
            RelOp::Lt => Some((inv_e, pi, false, false)),
            _ => None,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn solve_sin_cos_elem(
    problem: &Expr,
    op: RelOp,
    is_sin: bool,
    angle: &LinAngle,
    f_poly: &UniPoly,
    f_expr: Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let m = f_poly.coeff(1);
    let c = f_poly.coeff(0);
    let r_neg1 = Rat::from_i64(-1)
        .checked_sub(&c)
        .ok()?
        .checked_div(&m)
        .ok()?;
    let r_pos1 = Rat::one().checked_sub(&c).ok()?.checked_div(&m).ok()?;
    let k_sym = fresh_k(var, &f_expr);
    let flip = m.is_negative();
    let branches = if op == RelOp::Eq {
        sin_cos_eq_branches(
            is_sin, angle, &f_expr, &r_neg1, &r_pos1, flip, var, param, &k_sym,
        )?
    } else {
        sin_cos_ineq_branches(
            op, is_sin, angle, &f_expr, &r_neg1, &r_pos1, flip, var, param, &k_sym,
        )?
    };
    finalize_conditional(problem, var, op == RelOp::Eq, branches)
}

#[allow(clippy::too_many_arguments)]
fn sin_cos_eq_branches(
    is_sin: bool,
    angle: &LinAngle,
    f_expr: &Expr,
    r_neg1: &Rat,
    r_pos1: &Rat,
    flip: bool,
    var: &SymbolId,
    param: &SymbolId,
    k_sym: &SymbolId,
) -> Option<Vec<RawBranch>> {
    let (at_m1, at_p1, mid) = sin_cos_eq_fams(is_sin, angle, f_expr, k_sym)?;
    let (lo, hi, a_lo, a_hi) = if flip {
        (r_pos1, r_neg1, at_p1, at_m1)
    } else {
        (r_neg1, r_pos1, at_m1, at_p1)
    };
    let mk_ps = |fams| Answer::PeriodicSet {
        var: var.clone(),
        families: fams,
        completeness: Completeness::Complete,
    };
    Some(vec![
        RawBranch {
            condition: interval_condition(param, None, Some((lo, false)), &[]),
            answer: no_sol(),
        },
        RawBranch {
            condition: point_condition(param, lo, &[]),
            answer: mk_ps(a_lo),
        },
        RawBranch {
            condition: interval_condition(param, Some((lo, false)), Some((hi, false)), &[]),
            answer: mk_ps(mid),
        },
        RawBranch {
            condition: point_condition(param, hi, &[]),
            answer: mk_ps(a_hi),
        },
        RawBranch {
            condition: interval_condition(param, Some((hi, false)), None, &[]),
            answer: no_sol(),
        },
    ])
}

type EqFamTriple = (
    Vec<PeriodicFamily>,
    Vec<PeriodicFamily>,
    Vec<PeriodicFamily>,
);

fn sin_cos_eq_fams(
    is_sin: bool,
    angle: &LinAngle,
    f_expr: &Expr,
    k_sym: &SymbolId,
) -> Option<EqFamTriple> {
    let two = Rat::from_i64(2);
    let half_pi = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let pi = Expr::constant(MathConst::Pi);
    if is_sin {
        let a = Expr::func(FuncKind::Asin, vec![f_expr.clone()]);
        let b = clean_expr(Expr::add(vec![pi, neg_expr(a.clone())]));
        Some((
            vec![lift_family(neg_expr(half_pi.clone()), &two, angle, k_sym)?],
            vec![lift_family(half_pi, &two, angle, k_sym)?],
            vec![
                lift_family(a, &two, angle, k_sym)?,
                lift_family(b, &two, angle, k_sym)?,
            ],
        ))
    } else {
        let a = Expr::func(FuncKind::Acos, vec![f_expr.clone()]);
        Some((
            vec![lift_family(pi, &two, angle, k_sym)?],
            vec![lift_family(Expr::int(0), &two, angle, k_sym)?],
            vec![
                lift_family(neg_expr(a.clone()), &two, angle, k_sym)?,
                lift_family(a, &two, angle, k_sym)?,
            ],
        ))
    }
}

#[allow(clippy::too_many_arguments)]
fn sin_cos_ineq_branches(
    op: RelOp,
    is_sin: bool,
    angle: &LinAngle,
    f_expr: &Expr,
    r_neg1: &Rat,
    r_pos1: &Rat,
    flip: bool,
    var: &SymbolId,
    param: &SymbolId,
    k_sym: &SymbolId,
) -> Option<Vec<RawBranch>> {
    let all_r = Answer::IntervalSet {
        var: var.clone(),
        intervals: vec![Interval::all_reals()],
    };
    let (mid_iv, at_m1, at_p1) = sin_cos_ineq_pieces(op, is_sin, angle, f_expr, var, k_sym)?;
    let (below_m1, above_p1) = match op {
        RelOp::Ge | RelOp::Gt => (all_r, no_sol()),
        RelOp::Le | RelOp::Lt => (no_sol(), all_r),
        _ => return None,
    };
    let (lo, hi, a_below, a_lo, a_hi, a_above) = if flip {
        (r_pos1, r_neg1, above_p1, at_p1, at_m1, below_m1)
    } else {
        (r_neg1, r_pos1, below_m1, at_m1, at_p1, above_p1)
    };
    Some(assemble_five_trig_branches(
        param, lo, hi, a_below, a_lo, mid_iv, a_hi, a_above,
    ))
}

#[allow(clippy::too_many_arguments)]
fn assemble_five_trig_branches(
    param: &SymbolId,
    lo: &Rat,
    hi: &Rat,
    a_below: Answer,
    a_lo: Answer,
    mid_iv: Answer,
    a_hi: Answer,
    a_above: Answer,
) -> Vec<RawBranch> {
    let merge_lo = a_below == a_lo;
    let merge_hi = a_above == a_hi;
    let mut out = vec![RawBranch {
        condition: interval_condition(param, None, Some((lo, merge_lo)), &[]),
        answer: a_below,
    }];
    if !merge_lo {
        out.push(RawBranch {
            condition: point_condition(param, lo, &[]),
            answer: a_lo,
        });
    }
    out.push(RawBranch {
        condition: interval_condition(param, Some((lo, false)), Some((hi, false)), &[]),
        answer: mid_iv,
    });
    if !merge_hi {
        out.push(RawBranch {
            condition: point_condition(param, hi, &[]),
            answer: a_hi,
        });
    }
    out.push(RawBranch {
        condition: interval_condition(param, Some((hi, merge_hi)), None, &[]),
        answer: a_above,
    });
    out
}
