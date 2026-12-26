//! Part A parametric logarithmic equations & inequalities (`target_var = x`).
//!
//! Handles product-with-log and change-of-base equations, and delegates
//! reciprocal, variable-base, fixed-base, and linear-in-`log_b(x)` cases
//! to `log_varbase` and `log_ext`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Condition, Domain, Expr, FuncKind, RelOp, Report, Root, Solution, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::build::{
    RawBranch, finalize_conditional, interval_condition, linear_guard, point_condition,
};
use super::exp_cells::no_sol;
use super::log_ext::{self, root_set};
use super::log_varbase::{try_recip_log_x_a, try_var_base_log_rel, unwrap_const_base_log};
use super::util::{as_exact_rat, clean_expr, diff_expr, exact_rat_log, mp_to_uni, rat_to_expr};

/// Attempts Part A parametric logarithmic solving for `target_var = var`.
pub(super) fn try_solve_log(
    input: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::Rel(op, lhs, rhs) = input else {
        return Ok(None);
    };
    if *op == RelOp::Eq {
        if let Some(res) = try_prod_log(input, lhs, rhs, var, param) {
            return Ok(Some(res));
        }
        if let Some(res) = try_change_of_base_eq(input, lhs, rhs, var, param) {
            return Ok(Some(res));
        }
        if let Some(res) = try_recip_log_x_a(input, lhs, rhs, var, param) {
            return Ok(Some(res));
        }
    }
    if let Some(res) = try_var_base_log_rel(input, *op, lhs, rhs, var, param) {
        return Ok(Some(res));
    }
    if let Some(res) = log_ext::try_fixed_base_linear_log(input, *op, lhs, rhs, var, param) {
        return Ok(Some(res));
    }
    Ok(log_ext::try_poly_in_log_x(input, *op, lhs, rhs, var, param))
}

fn try_prod_log(
    problem: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let prod = if rhs == &Expr::int(0) {
        lhs
    } else if lhs == &Expr::int(0) {
        rhs
    } else {
        return None;
    };
    let Expr::Mul(factors) = prod else {
        return None;
    };
    if factors.len() != 2 {
        return None;
    }
    match_lin_times_log(&factors[0], &factors[1], problem, var, param)
        .or_else(|| match_lin_times_log(&factors[1], &factors[0], problem, var, param))
}

fn match_lin_times_log(
    lin_e: &Expr,
    log_e: &Expr,
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let (log_arg, base_ok) = unwrap_const_base_log(log_e)?;
    if !base_ok {
        return None;
    }
    let lin_mp = MultiPoly::from_expr(lin_e).ok()??;
    if lin_mp.degree_in(var) != 1 {
        return None;
    }
    let cs = lin_mp.coeffs_in(var);
    let c1 = cs.get(&1)?.as_constant()?;
    let c0_u = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    let root_u = c0_u
        .checked_neg()
        .ok()?
        .checked_scale(&c1.checked_recip().ok()?)
        .ok()?;
    if log_arg == &Expr::Symbol(param.clone()) && root_u.degree().unwrap_or(0) == 0 {
        return solve_const_root_times_log_param(problem, &root_u.coeff(0), var, param);
    }
    let arg_u = UniPoly::from_expr(log_arg, var).ok()??;
    if arg_u.degree() != Some(1)
        || !arg_u.coeff(1).is_one()
        || root_u.degree() != Some(1)
        || !root_u.coeff(1).is_one()
        || !root_u.coeff(0).is_zero()
    {
        return None;
    }
    let branches = build_prod_x_log_branches(&arg_u.coeff(0), param)?;
    finalize_conditional(problem, var, true, branches)
}

fn build_prod_x_log_branches(shift: &Rat, param: &SymbolId) -> Option<Vec<RawBranch>> {
    let log_zero = Rat::one().checked_sub(shift).ok()?;
    let dom_cut = shift.neg_val();
    let r_log = Root {
        expr: rat_to_expr(&log_zero),
        multiplicity: 1,
    };
    let r_a = Root {
        expr: Expr::Symbol(param.clone()),
        multiplicity: 1,
    };
    Some(vec![
        RawBranch {
            condition: interval_condition(param, None, Some((&dom_cut, true)), &[]),
            answer: root_set(vec![r_log.clone()]),
        },
        RawBranch {
            condition: interval_condition(
                param,
                Some((&dom_cut, false)),
                Some((&log_zero, false)),
                &[],
            ),
            answer: root_set(vec![r_a.clone(), r_log.clone()]),
        },
        RawBranch {
            condition: point_condition(param, &log_zero, &[]),
            answer: root_set(vec![r_log.clone()]),
        },
        RawBranch {
            condition: interval_condition(param, Some((&log_zero, false)), None, &[]),
            answer: root_set(vec![r_log, r_a]),
        },
    ])
}

fn solve_const_root_times_log_param(
    problem: &Expr,
    root_val: &Rat,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let pos_g = linear_guard(param, RelOp::Gt, &Rat::zero());
    let branches = vec![
        RawBranch {
            condition: Condition::from_guards([
                pos_g.clone(),
                linear_guard(param, RelOp::Eq, &Rat::one()),
            ]),
            answer: Answer::Identity(Domain::real()),
        },
        RawBranch {
            condition: Condition::from_guards([
                pos_g,
                linear_guard(param, RelOp::Neq, &Rat::one()),
            ]),
            answer: root_set(vec![Root {
                expr: rat_to_expr(root_val),
                multiplicity: 1,
            }]),
        },
    ];
    finalize_conditional(problem, var, true, branches)
}

fn try_change_of_base_eq(
    problem: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let diff = diff_expr(lhs, rhs);
    let mut const_terms: Vec<(Rat, Rat)> = Vec::new();
    let mut param_coeff = Rat::zero();
    let mut const_sum = Rat::zero();
    collect_log_x_terms(
        &diff,
        var,
        param,
        &Rat::one(),
        &mut const_terms,
        &mut param_coeff,
        &mut const_sum,
    )?;
    if param_coeff.is_zero() || const_terms.is_empty() {
        return None;
    }
    let ref_base = const_terms.iter().map(|(_, b)| b.clone()).min()?;
    let mut c_const = Rat::zero();
    for (coef, b) in &const_terms {
        let k = exact_rat_log(b, &ref_base)?;
        c_const = c_const.checked_add(&coef.checked_div(&k).ok()?).ok()?;
    }
    if c_const.is_zero() {
        return None;
    }
    let rhs_val = const_sum.neg_val();
    let crit_exp = param_coeff.neg_val().checked_div(&c_const).ok()?;
    let crit_int = crit_exp.is_integer().then(|| crit_exp.numer().to_i64())??;
    let crit_a = ref_base.checked_pow(i32::try_from(crit_int).ok()?).ok()?;
    let branches = build_cb_branches(&ref_base, &c_const, &param_coeff, &rhs_val, &crit_a, param);
    finalize_conditional(problem, var, true, branches)
}

fn build_cb_branches(
    ref_base: &Rat,
    c_const: &Rat,
    param_coeff: &Rat,
    rhs_val: &Rat,
    crit_a: &Rat,
    param: &SymbolId,
) -> Vec<RawBranch> {
    let base_e = rat_to_expr(ref_base);
    let log_a = Expr::log(Expr::Symbol(param.clone()), base_e.clone());
    let num = clean_expr(Expr::mul(vec![rat_to_expr(rhs_val), log_a.clone()]));
    let den = clean_expr(Expr::add(vec![
        Expr::mul(vec![rat_to_expr(c_const), log_a]),
        rat_to_expr(param_coeff),
    ]));
    let exp_expr = clean_expr(Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]));
    let sol_x = clean_expr(Expr::pow(base_e, exp_expr));
    let intr = [
        linear_guard(param, RelOp::Gt, &Rat::zero()),
        linear_guard(param, RelOp::Neq, &Rat::one()),
    ];
    let deg_ans = if rhs_val.is_zero() {
        Answer::Identity(Domain::real())
    } else {
        no_sol()
    };
    vec![
        RawBranch {
            condition: Condition::from_guards([
                intr[0].clone(),
                intr[1].clone(),
                linear_guard(param, RelOp::Eq, crit_a),
            ]),
            answer: deg_ans,
        },
        RawBranch {
            condition: Condition::from_guards([
                intr[0].clone(),
                intr[1].clone(),
                linear_guard(param, RelOp::Neq, crit_a),
            ]),
            answer: root_set(vec![Root {
                expr: sol_x,
                multiplicity: 1,
            }]),
        },
    ]
}

fn collect_log_x_terms(
    expr: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    scale: &Rat,
    const_terms: &mut Vec<(Rat, Rat)>,
    param_coeff: &mut Rat,
    const_sum: &mut Rat,
) -> Option<()> {
    if let Some(r) = as_exact_rat(expr) {
        *const_sum = const_sum.checked_add(&scale.checked_mul(&r).ok()?).ok()?;
        return Some(());
    }
    match expr {
        Expr::Add(xs) => {
            for x in xs {
                collect_log_x_terms(x, var, param, scale, const_terms, param_coeff, const_sum)?;
            }
            Some(())
        }
        Expr::Mul(xs) => {
            collect_log_mul_term(xs, var, param, scale, const_terms, param_coeff, const_sum)
        }
        Expr::Func(FuncKind::Log, args)
            if args.len() == 2 && args[0] == Expr::Symbol(var.clone()) =>
        {
            if args[1] == Expr::Symbol(param.clone()) {
                *param_coeff = param_coeff.checked_add(scale).ok()?;
                Some(())
            } else if let Some(b) = as_exact_rat(&args[1])
                && b.is_positive()
                && !b.is_one()
            {
                const_terms.push((scale.clone(), b));
                Some(())
            } else {
                None
            }
        }
        _ => None,
    }
}

fn collect_log_mul_term(
    xs: &[Expr],
    var: &SymbolId,
    param: &SymbolId,
    scale: &Rat,
    const_terms: &mut Vec<(Rat, Rat)>,
    param_coeff: &mut Rat,
    const_sum: &mut Rat,
) -> Option<()> {
    let mut s = scale.clone();
    let mut log_item = None;
    for x in xs {
        if let Some(r) = as_exact_rat(x) {
            s = s.checked_mul(&r).ok()?;
        } else if log_item.is_none() {
            log_item = Some(x);
        } else {
            return None;
        }
    }
    match log_item {
        Some(it) => collect_log_x_terms(it, var, param, &s, const_terms, param_coeff, const_sum),
        None => {
            *const_sum = const_sum.checked_add(&s).ok()?;
            Some(())
        }
    }
}
