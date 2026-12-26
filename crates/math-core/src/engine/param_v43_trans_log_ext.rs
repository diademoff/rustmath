//! Fixed-base logarithmic and linear-in-`log_b(x)` Part A helpers for `param_v43_trans`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Bound, Completeness, Domain, Expr, FuncKind, Interval, MathConst, MethodId, RelOp,
    Report, Root, Solution, SymbolId,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::build::{finalize_conditional, finalize_uniform};
use super::exp_cells::{all_reals_or_id, merge_exp_cells, no_sol, sample_in_rat_cell};
use super::roots::collect_rat_roots;
use super::util::{
    as_exact_i64, as_exact_rat, clean_expr, diff_expr, exact_rat_log, flip_op, mp_to_uni,
    poly_ratio_expr, rat_to_expr, rel_holds,
};

/// Solves `log_b(A(a)*x + B(a)) op c` (constant base `b > 0, b != 1`, integer `c`).
pub(super) fn try_fixed_base_linear_log(
    problem: &Expr,
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let (eff_op, log_e, c_val) = match (as_exact_rat(rhs), as_exact_rat(lhs)) {
        (Some(c), _) => (op, lhs, c),
        (_, Some(c)) => (flip_op(op), rhs, c),
        _ => return None,
    };
    let (arg, base_gt1, base_r) = unwrap_const_rat_log(log_e)?;
    let k_int = c_val.is_integer().then(|| c_val.numer().to_i64())??;
    let rhs_lift = base_r.checked_pow(i32::try_from(k_int).ok()?).ok()?;
    let mp = MultiPoly::from_expr(arg).ok()??;
    if mp.degree_in(var) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(var);
    let a_u = mp_to_uni(cs.get(&1)?, param)?;
    let b_u = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    let b_minus_rhs = b_u.checked_sub(&UniPoly::constant(rhs_lift.clone())).ok()?;
    let crit = collect_rat_roots(&[&a_u, &b_u, &b_minus_rhs])?;
    if crit.len() > 6 {
        return None;
    }
    let lift_op = if base_gt1 { eff_op } else { flip_op(eff_op) };
    solve_fixed_lin_cells(
        problem, op, lift_op, &a_u, &b_u, &rhs_lift, &crit, var, param,
    )
}

#[allow(clippy::too_many_arguments)]
fn solve_fixed_lin_cells(
    problem: &Expr,
    op: RelOp,
    lift_op: RelOp,
    a_u: &UniPoly,
    b_u: &UniPoly,
    rhs_lift: &Rat,
    crit: &[Rat],
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    if crit.is_empty() {
        let ans = eval_fixed_lin_log(lift_op, a_u, b_u, rhs_lift, var, param, &Rat::zero(), false)?;
        let method = if op == RelOp::Eq {
            MethodId::ParametricStandard
        } else {
            MethodId::InequalityParametric
        };
        return finalize_uniform(problem, var, ans, method);
    }
    let mut open_ans = Vec::with_capacity(crit.len() + 1);
    let mut pt_ans = Vec::with_capacity(crit.len());
    for i in 0..=crit.len() {
        let s = sample_in_rat_cell(crit, i)?;
        open_ans.push(eval_fixed_lin_log(
            lift_op, a_u, b_u, rhs_lift, var, param, &s, false,
        )?);
    }
    for c in crit {
        pt_ans.push(eval_fixed_lin_log(
            lift_op, a_u, b_u, rhs_lift, var, param, c, true,
        )?);
    }
    let branches = merge_exp_cells(param, crit, &open_ans, &pt_ans);
    finalize_conditional(problem, var, op == RelOp::Eq, branches)
}

#[allow(clippy::too_many_arguments)]
fn eval_fixed_lin_log(
    lift_op: RelOp,
    a_u: &UniPoly,
    b_u: &UniPoly,
    rhs_lift: &Rat,
    var: &SymbolId,
    param: &SymbolId,
    sample: &Rat,
    at_point: bool,
) -> Option<Answer> {
    let av = a_u.eval_rat(sample).ok()?;
    let bv = b_u.eval_rat(sample).ok()?;
    if av.is_zero() {
        if !bv.is_positive() {
            return Some(no_sol());
        }
        return Some(if rel_holds(lift_op, bv.cmp(rhs_lift)) {
            all_reals_or_id(lift_op, var)
        } else {
            no_sol()
        });
    }
    let dom_val = bv.neg_val().checked_div(&av).ok()?;
    let root_val = rhs_lift.checked_sub(&bv).ok()?.checked_div(&av).ok()?;
    let dom_e = if at_point {
        rat_to_expr(&dom_val)
    } else {
        poly_ratio_expr(&b_u.checked_neg().ok()?, a_u, param)?
    };
    let root_e = if at_point {
        rat_to_expr(&root_val)
    } else {
        let num = UniPoly::constant(rhs_lift.clone()).checked_sub(b_u).ok()?;
        poly_ratio_expr(&num, a_u, param)?
    };
    if lift_op == RelOp::Eq {
        return Some(root_set(vec![Root {
            expr: root_e,
            multiplicity: 1,
        }]));
    }
    if av.is_positive() {
        open_ray_with_lower(lift_op, var, dom_e, root_e)
    } else {
        open_ray_with_upper(flip_op(lift_op), var, root_e, dom_e)
    }
}

/// Solves linear relations `A(a)*log_b(x) + B(a) op 0` over `x > 0`.
pub(super) fn try_poly_in_log_x(
    problem: &Expr,
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let diff = diff_expr(lhs, rhs);
    let (base_e, base_gt1) = find_log_x_base(&diff, var)?;
    let t_sym = SymbolId::new("__log_t");
    let replaced = replace_log_x(&diff, var, &base_e, &t_sym)?;
    if replaced.free_symbols().contains(var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&replaced).ok()??;
    if mp.degree_in(&t_sym) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(&t_sym);
    let a_u = mp_to_uni(cs.get(&1)?, param)?;
    let b_u = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    let crit = collect_rat_roots(&[&a_u, &b_u])?;
    if crit.len() > 5 {
        return None;
    }
    solve_poly_log_cells(
        problem, op, &base_e, base_gt1, &a_u, &b_u, &crit, var, param,
    )
}

#[allow(clippy::too_many_arguments)]
fn solve_poly_log_cells(
    problem: &Expr,
    op: RelOp,
    base_e: &Expr,
    base_gt1: bool,
    a_u: &UniPoly,
    b_u: &UniPoly,
    crit: &[Rat],
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    if crit.is_empty() {
        let ans = eval_lin_log_x(
            op,
            base_e,
            base_gt1,
            a_u,
            b_u,
            var,
            param,
            &Rat::zero(),
            false,
        )?;
        let method = if op == RelOp::Eq {
            MethodId::ParametricStandard
        } else {
            MethodId::InequalityParametric
        };
        return finalize_uniform(problem, var, ans, method);
    }
    let mut open_ans = Vec::with_capacity(crit.len() + 1);
    let mut pt_ans = Vec::with_capacity(crit.len());
    for i in 0..=crit.len() {
        let s = sample_in_rat_cell(crit, i)?;
        open_ans.push(eval_lin_log_x(
            op, base_e, base_gt1, a_u, b_u, var, param, &s, false,
        )?);
    }
    for c in crit {
        pt_ans.push(eval_lin_log_x(
            op, base_e, base_gt1, a_u, b_u, var, param, c, true,
        )?);
    }
    let branches = merge_exp_cells(param, crit, &open_ans, &pt_ans);
    finalize_conditional(problem, var, op == RelOp::Eq, branches)
}

#[allow(clippy::too_many_arguments)]
fn eval_lin_log_x(
    op: RelOp,
    base_e: &Expr,
    base_gt1: bool,
    a_u: &UniPoly,
    b_u: &UniPoly,
    var: &SymbolId,
    param: &SymbolId,
    sample: &Rat,
    at_point: bool,
) -> Option<Answer> {
    let av = a_u.eval_rat(sample).ok()?;
    let bv = b_u.eval_rat(sample).ok()?;
    if av.is_zero() {
        return Some(if rel_holds(op, bv.cmp(&Rat::zero())) {
            if op == RelOp::Eq {
                Answer::Identity(Domain::real())
            } else {
                Answer::IntervalSet {
                    var: var.clone(),
                    intervals: vec![
                        Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf()).ok()?,
                    ],
                }
            }
        } else {
            no_sol()
        });
    }
    let t_e = if at_point {
        rat_to_expr(&bv.neg_val().checked_div(&av).ok()?)
    } else {
        poly_ratio_expr(&b_u.checked_neg().ok()?, a_u, param)?
    };
    let x_e = clean_expr(Expr::pow(base_e.clone(), t_e));
    let mut x_op = if av.is_negative() { flip_op(op) } else { op };
    if !base_gt1 {
        x_op = flip_op(x_op);
    }
    if x_op == RelOp::Eq {
        return Some(root_set(vec![Root {
            expr: x_e,
            multiplicity: 1,
        }]));
    }
    open_ray_with_lower(x_op, var, Expr::int(0), x_e)
}

pub(super) fn open_ray_with_lower(
    op: RelOp,
    var: &SymbolId,
    dom_lo: Expr,
    root_x: Expr,
) -> Option<Answer> {
    let ivs = match op {
        RelOp::Gt => vec![Interval::new(Bound::open(root_x), Bound::pos_inf()).ok()?],
        RelOp::Ge => vec![Interval::new(Bound::closed(root_x), Bound::pos_inf()).ok()?],
        RelOp::Lt => vec![Interval::new(Bound::open(dom_lo), Bound::open(root_x)).ok()?],
        RelOp::Le => vec![Interval::new(Bound::open(dom_lo), Bound::closed(root_x)).ok()?],
        RelOp::Neq => vec![
            Interval::new(Bound::open(dom_lo), Bound::open(root_x.clone())).ok()?,
            Interval::new(Bound::open(root_x), Bound::pos_inf()).ok()?,
        ],
        RelOp::Eq => return None,
    };
    Some(Answer::IntervalSet {
        var: var.clone(),
        intervals: ivs,
    })
}

fn open_ray_with_upper(op: RelOp, var: &SymbolId, root_x: Expr, dom_hi: Expr) -> Option<Answer> {
    let ivs = match op {
        RelOp::Lt => vec![Interval::new(Bound::neg_inf(), Bound::open(root_x)).ok()?],
        RelOp::Le => vec![Interval::new(Bound::neg_inf(), Bound::closed(root_x)).ok()?],
        RelOp::Gt => vec![Interval::new(Bound::open(root_x), Bound::open(dom_hi)).ok()?],
        RelOp::Ge => vec![Interval::new(Bound::closed(root_x), Bound::open(dom_hi)).ok()?],
        RelOp::Neq => vec![
            Interval::new(Bound::neg_inf(), Bound::open(root_x.clone())).ok()?,
            Interval::new(Bound::open(root_x), Bound::open(dom_hi)).ok()?,
        ],
        RelOp::Eq => return None,
    };
    Some(Answer::IntervalSet {
        var: var.clone(),
        intervals: ivs,
    })
}

fn find_log_x_base(expr: &Expr, var: &SymbolId) -> Option<(Expr, bool)> {
    match expr {
        Expr::Func(FuncKind::Ln, args)
            if args.len() == 1 && args[0] == Expr::Symbol(var.clone()) =>
        {
            Some((Expr::constant(MathConst::E), true))
        }
        Expr::Func(FuncKind::Log10, args)
            if args.len() == 1 && args[0] == Expr::Symbol(var.clone()) =>
        {
            Some((Expr::int(10), true))
        }
        Expr::Func(FuncKind::Log, args)
            if args.len() == 2 && args[0] == Expr::Symbol(var.clone()) =>
        {
            let b = as_exact_rat(&args[1])?;
            (b.is_positive() && !b.is_one()).then(|| (args[1].clone(), b > Rat::one()))
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|c| find_log_x_base(c, var))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            find_log_x_base(a, var).or_else(|| find_log_x_base(b, var))
        }
        _ => None,
    }
}

fn replace_log_x(expr: &Expr, var: &SymbolId, base_e: &Expr, t_sym: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Ln, args)
            if args.len() == 1
                && args[0] == Expr::Symbol(var.clone())
                && matches!(base_e, Expr::Const(MathConst::E)) =>
        {
            Some(Expr::Symbol(t_sym.clone()))
        }
        Expr::Func(FuncKind::Log10, args)
            if args.len() == 1
                && args[0] == Expr::Symbol(var.clone())
                && as_exact_i64(base_e) == Some(10) =>
        {
            Some(Expr::Symbol(t_sym.clone()))
        }
        Expr::Func(FuncKind::Log, args)
            if args.len() == 2 && args[0] == Expr::Symbol(var.clone()) =>
        {
            let k = exact_rat_log(&as_exact_rat(&args[1])?, &as_exact_rat(base_e)?)?;
            let inv = k.checked_recip().ok()?;
            Some(if inv.is_one() {
                Expr::Symbol(t_sym.clone())
            } else {
                Expr::mul(vec![rat_to_expr(&inv), Expr::Symbol(t_sym.clone())])
            })
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| replace_log_x(c, var, base_e, t_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| replace_log_x(c, var, base_e, t_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(
            replace_log_x(a, var, base_e, t_sym)?,
            replace_log_x(b, var, base_e, t_sym)?,
        )),
        _ => Some(expr.clone()),
    }
}

fn unwrap_const_rat_log(expr: &Expr) -> Option<(&Expr, bool, Rat)> {
    match expr {
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            Some((&args[0], true, Rat::from_i64(10)))
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let b = as_exact_rat(&args[1])?;
            (b.is_positive() && !b.is_one()).then(|| (&args[0], b > Rat::one(), b))
        }
        _ => None,
    }
}

/// Builds a canonically sorted `RootSet`.
pub(super) fn root_set(mut roots: Vec<Root>) -> Answer {
    roots.sort_by(|a, b| a.expr.cmp(&b.expr));
    Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }
}
