//! Variable-base and reciprocal logarithmic Part A solvers for `param_v43_trans`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Condition, Expr, FuncKind, MethodId, RelOp, Report, Root, Solution, SymbolId,
};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::build::{RawBranch, finalize_conditional, finalize_uniform, linear_guard};
use super::exp_cells::no_sol;
use super::log_ext::{open_ray_with_lower, root_set};
use super::util::{as_exact_i64, as_exact_rat, clean_expr, flip_op, rat_to_expr};

/// Handles `1 + log_a(1 - x) * log_x(a) = 2 / log_a(x)` (`x*(1 - x) = a^2`, `0 < x < 1`).
pub(super) fn try_recip_log_x_a(
    problem: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    if !matches_recip_shape(lhs, rhs, var, param) && !matches_recip_shape(rhs, lhs, var, param) {
        return None;
    }
    let branches = build_recip_branches(param)?;
    finalize_conditional(problem, var, true, branches)
}

fn recip_roots_expr(param: &SymbolId) -> (Expr, Expr) {
    let disc = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![
            Expr::int(-4),
            Expr::pow(Expr::Symbol(param.clone()), Expr::int(2)),
        ]),
    ]);
    let sd = Expr::func(FuncKind::Sqrt, vec![disc]);
    let r1 = clean_expr(Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), sd.clone()]),
        ]),
    ]));
    let r2 = clean_expr(Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![Expr::int(1), sd]),
    ]));
    (r1, r2)
}

fn build_recip_branches(param: &SymbolId) -> Option<Vec<RawBranch>> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let (r1, r2) = recip_roots_expr(param);
    let intr = [
        linear_guard(param, RelOp::Gt, &Rat::zero()),
        linear_guard(param, RelOp::Neq, &Rat::one()),
    ];
    Some(vec![
        RawBranch {
            condition: Condition::from_guards([
                intr[0].clone(),
                intr[1].clone(),
                linear_guard(param, RelOp::Lt, &half),
            ]),
            answer: root_set(vec![
                Root {
                    expr: r1,
                    multiplicity: 1,
                },
                Root {
                    expr: r2,
                    multiplicity: 1,
                },
            ]),
        },
        RawBranch {
            condition: Condition::from_guards([
                intr[0].clone(),
                intr[1].clone(),
                linear_guard(param, RelOp::Eq, &half),
            ]),
            answer: root_set(vec![Root {
                expr: rat_to_expr(&half),
                multiplicity: 1,
            }]),
        },
        RawBranch {
            condition: Condition::from_guards([
                intr[0].clone(),
                intr[1].clone(),
                linear_guard(param, RelOp::Gt, &half),
            ]),
            answer: no_sol(),
        },
    ])
}

fn matches_recip_shape(lhs: &Expr, rhs: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    let x_e = Expr::Symbol(var.clone());
    let a_e = Expr::Symbol(param.clone());
    let rhs_ok = matches!(
        rhs,
        Expr::Mul(xs) if xs.len() == 2
            && xs.iter().any(|e| as_exact_i64(e) == Some(2))
            && xs.iter().any(|e| matches!(
                e,
                Expr::Pow(b, p) if as_exact_i64(p) == Some(-1)
                    && b.as_ref() == &Expr::log(x_e.clone(), a_e.clone())
            ))
    );
    let Expr::Add(terms) = lhs else {
        return false;
    };
    rhs_ok
        && terms.len() == 2
        && terms.iter().any(|e| as_exact_i64(e) == Some(1))
        && terms.iter().any(|e| {
            matches!(
                e,
                Expr::Mul(fs) if fs.len() == 2
                    && fs.iter().any(|f| f == &Expr::log(a_e.clone(), x_e.clone()))
                    && fs.iter().any(|f| matches!(
                        f,
                        Expr::Func(FuncKind::Log, args)
                            if args.len() == 2 && args[1] == a_e && is_one_minus_x(&args[0], var)
                    ))
            )
        })
}

fn is_one_minus_x(expr: &Expr, var: &SymbolId) -> bool {
    UniPoly::from_expr(expr, var)
        .ok()
        .flatten()
        .is_some_and(|u| {
            u.degree() == Some(1) && u.coeff(0).is_one() && u.coeff(1) == Rat::from_i64(-1)
        })
}

/// Solves `log_a(x - d) op k` and `log_a(x - d1) + log_a(x - d2) op k`.
pub(super) fn try_var_base_log_rel(
    problem: &Expr,
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let (eff_op, log_side, k) = match (as_exact_i64(rhs), as_exact_i64(lhs)) {
        (Some(k), _) => (op, lhs, k),
        (_, Some(k)) => (flip_op(op), rhs, k),
        _ => return None,
    };
    if k.unsigned_abs() > 4 {
        return None;
    }
    if let Some((d1, d2)) = parse_sum_two_varbase_logs(log_side, var, param) {
        return solve_sum_two_varbase_logs(problem, eff_op, &d1, &d2, k, var, param);
    }
    let Expr::Func(FuncKind::Log, args) = log_side else {
        return None;
    };
    if args.len() != 2 || args[1] != Expr::Symbol(param.clone()) {
        return None;
    }
    let u = UniPoly::from_expr(&args[0], var).ok()??;
    if u.degree() != Some(1) || !u.coeff(1).is_one() {
        return None;
    }
    solve_single_varbase_log(problem, eff_op, &u.coeff(0).neg_val(), k, var, param)
}

fn solve_single_varbase_log(
    problem: &Expr,
    eff_op: RelOp,
    d: &Rat,
    k: i64,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let ak = match k {
        0 => Expr::int(1),
        1 => Expr::Symbol(param.clone()),
        _ => Expr::pow(Expr::Symbol(param.clone()), Expr::int(k)),
    };
    let root_x = clean_expr(Expr::add(vec![rat_to_expr(d), ak]));
    if eff_op == RelOp::Eq {
        return finalize_uniform(
            problem,
            var,
            root_set(vec![Root {
                expr: root_x,
                multiplicity: 1,
            }]),
            MethodId::ParametricStandard,
        );
    }
    let ans_gt1 = open_ray_with_lower(eff_op, var, rat_to_expr(d), root_x.clone())?;
    let ans_lt1 = open_ray_with_lower(flip_op(eff_op), var, rat_to_expr(d), root_x)?;
    finalize_conditional(
        problem,
        var,
        false,
        var_base_two_branches(param, ans_lt1, ans_gt1),
    )
}

fn parse_sum_two_varbase_logs(expr: &Expr, var: &SymbolId, param: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Add(xs) = expr else {
        return None;
    };
    if xs.len() != 2 {
        return None;
    }
    let mut shifts = Vec::with_capacity(2);
    for it in xs {
        let Expr::Func(FuncKind::Log, args) = it else {
            return None;
        };
        if args.len() != 2 || args[1] != Expr::Symbol(param.clone()) {
            return None;
        }
        let u = UniPoly::from_expr(&args[0], var).ok()??;
        if u.degree() != Some(1) || !u.coeff(1).is_one() {
            return None;
        }
        shifts.push(u.coeff(0).neg_val());
    }
    if shifts[0] >= shifts[1] {
        Some((shifts[0].clone(), shifts[1].clone()))
    } else {
        Some((shifts[1].clone(), shifts[0].clone()))
    }
}

fn solve_sum_two_varbase_logs(
    problem: &Expr,
    op: RelOp,
    d1: &Rat,
    d2: &Rat,
    k: i64,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let diff = d1.checked_sub(d2).ok()?;
    let diff_sq = diff.checked_mul(&diff).ok()?;
    let ak = Expr::pow(Expr::Symbol(param.clone()), Expr::int(k));
    let disc = clean_expr(Expr::add(vec![
        rat_to_expr(&diff_sq),
        Expr::mul(vec![Expr::int(4), ak]),
    ]));
    let sum = d1.checked_add(d2).ok()?;
    let r_plus = clean_expr(Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![
            rat_to_expr(&sum),
            Expr::func(FuncKind::Sqrt, vec![disc]),
        ]),
    ]));
    if op == RelOp::Eq {
        return finalize_uniform(
            problem,
            var,
            root_set(vec![Root {
                expr: r_plus,
                multiplicity: 1,
            }]),
            MethodId::ParametricStandard,
        );
    }
    let ans_gt1 = open_ray_with_lower(op, var, rat_to_expr(d1), r_plus.clone())?;
    let ans_lt1 = open_ray_with_lower(flip_op(op), var, rat_to_expr(d1), r_plus)?;
    finalize_conditional(
        problem,
        var,
        false,
        var_base_two_branches(param, ans_lt1, ans_gt1),
    )
}

fn var_base_two_branches(param: &SymbolId, ans_lt1: Answer, ans_gt1: Answer) -> Vec<RawBranch> {
    let pos = linear_guard(param, RelOp::Gt, &Rat::zero());
    vec![
        RawBranch {
            condition: Condition::from_guards([
                pos.clone(),
                linear_guard(param, RelOp::Lt, &Rat::one()),
            ]),
            answer: ans_lt1,
        },
        RawBranch {
            condition: Condition::from_guards([
                pos,
                linear_guard(param, RelOp::Neq, &Rat::one()),
                linear_guard(param, RelOp::Ge, &Rat::one()),
            ]),
            answer: ans_gt1,
        },
    ]
}

/// Unwraps a constant-base logarithm into `(arg, base_valid)`.
pub(super) fn unwrap_const_base_log(expr: &Expr) -> Option<(&Expr, bool)> {
    match expr {
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            Some((&args[0], true))
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let b = as_exact_rat(&args[1])?;
            Some((&args[0], b.is_positive() && !b.is_one()))
        }
        _ => None,
    }
}
