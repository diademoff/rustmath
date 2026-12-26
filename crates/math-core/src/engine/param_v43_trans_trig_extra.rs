//! Elementary `sin`/`cos` inequality pieces, inverse-trig products, and shift-sum equations.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Completeness, Condition, Domain, Expr, FuncKind, Guard, Interval, MathConst,
    PeriodicFamily, RelOp, Report, Root, Solution, SymbolId,
};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::build::{
    RawBranch, finalize_conditional, interval_condition, linear_guard, point_condition,
};
use super::exp_cells::no_sol;
use super::log_ext::root_set;
use super::trig_angle::{LinAngle, fresh_k, lift_family, lift_pinterval};
use super::util::{clean_expr, mp_to_uni, neg_expr, pi_expr, rat_to_expr};

/// Computes `(mid_interval_answer, at_minus_one_answer, at_plus_one_answer)` for `sin`/`cos` inequalities.
pub(super) fn sin_cos_ineq_pieces(
    op: RelOp,
    is_sin: bool,
    angle: &LinAngle,
    f_expr: &Expr,
    var: &SymbolId,
    k_sym: &SymbolId,
) -> Option<(Answer, Answer, Answer)> {
    if is_sin {
        sin_ineq_pieces(op, angle, f_expr, var, k_sym)
    } else {
        cos_ineq_pieces(op, angle, f_expr, var, k_sym)
    }
}

fn sin_ineq_pieces(
    op: RelOp,
    angle: &LinAngle,
    f_expr: &Expr,
    var: &SymbolId,
    k_sym: &SymbolId,
) -> Option<(Answer, Answer, Answer)> {
    let two = Rat::from_i64(2);
    let hp = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let thp = pi_expr(&Rat::new(Int::from_i64(3), Int::from_i64(2)).ok()?);
    let pi = Expr::constant(MathConst::Pi);
    let all_r = Answer::IntervalSet {
        var: var.clone(),
        intervals: vec![Interval::all_reals()],
    };
    let a = Expr::func(FuncKind::Asin, vec![f_expr.clone()]);
    let pi_m_a = clean_expr(Expr::add(vec![pi.clone(), neg_expr(a.clone())]));
    let m_pi_m_a = clean_expr(Expr::add(vec![neg_expr(pi), neg_expr(a.clone())]));
    let mk_pi = |lo, hi, lc, hc| -> Option<Answer> {
        Some(Answer::PeriodicIntervalSet {
            var: var.clone(),
            intervals: vec![lift_pinterval(lo, hi, lc, hc, &two, angle, k_sym)?],
        })
    };
    let mk_ps = |base| -> Option<Answer> {
        Some(Answer::PeriodicSet {
            var: var.clone(),
            families: vec![lift_family(base, &two, angle, k_sym)?],
            completeness: Completeness::Complete,
        })
    };
    match op {
        RelOp::Ge => Some((mk_pi(a, pi_m_a, true, true)?, all_r, mk_ps(hp)?)),
        RelOp::Gt => Some((
            mk_pi(a, pi_m_a, false, false)?,
            mk_pi(neg_expr(hp), thp, false, false)?,
            no_sol(),
        )),
        RelOp::Lt => Some((
            mk_pi(m_pi_m_a, a, false, false)?,
            no_sol(),
            mk_pi(neg_expr(thp), hp, false, false)?,
        )),
        RelOp::Le => Some((mk_pi(m_pi_m_a, a, true, true)?, mk_ps(neg_expr(hp))?, all_r)),
        _ => None,
    }
}

fn cos_ineq_pieces(
    op: RelOp,
    angle: &LinAngle,
    f_expr: &Expr,
    var: &SymbolId,
    k_sym: &SymbolId,
) -> Option<(Answer, Answer, Answer)> {
    let two = Rat::from_i64(2);
    let pi = Expr::constant(MathConst::Pi);
    let two_pi = pi_expr(&two);
    let all_r = Answer::IntervalSet {
        var: var.clone(),
        intervals: vec![Interval::all_reals()],
    };
    let b = Expr::func(FuncKind::Acos, vec![f_expr.clone()]);
    let two_pi_m_b = clean_expr(Expr::add(vec![two_pi.clone(), neg_expr(b.clone())]));
    let mk_pi = |lo, hi, lc, hc| -> Option<Answer> {
        Some(Answer::PeriodicIntervalSet {
            var: var.clone(),
            intervals: vec![lift_pinterval(lo, hi, lc, hc, &two, angle, k_sym)?],
        })
    };
    let mk_ps = |base| -> Option<Answer> {
        Some(Answer::PeriodicSet {
            var: var.clone(),
            families: vec![lift_family(base, &two, angle, k_sym)?],
            completeness: Completeness::Complete,
        })
    };
    match op {
        RelOp::Ge => Some((
            mk_pi(neg_expr(b.clone()), b, true, true)?,
            all_r,
            mk_ps(Expr::int(0))?,
        )),
        RelOp::Gt => Some((
            mk_pi(neg_expr(b.clone()), b, false, false)?,
            mk_pi(neg_expr(pi.clone()), pi, false, false)?,
            no_sol(),
        )),
        RelOp::Lt => Some((
            mk_pi(b, two_pi_m_b, false, false)?,
            no_sol(),
            mk_pi(Expr::int(0), two_pi, false, false)?,
        )),
        RelOp::Le => Some((mk_pi(b, two_pi_m_b, true, true)?, mk_ps(pi)?, all_r)),
        _ => None,
    }
}

/// Solves inverse-trig product equations `(x - a)*acos(x + c) = 0` or `(x - c)*acos(a) = 0`.
pub(super) fn try_inv_trig_prod(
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
    let Expr::Mul(fs) = prod else {
        return None;
    };
    if fs.len() != 2 {
        return None;
    }
    match_lin_inv_trig(&fs[0], &fs[1], problem, var, param)
        .or_else(|| match_lin_inv_trig(&fs[1], &fs[0], problem, var, param))
}

fn match_lin_inv_trig(
    lin_e: &Expr,
    inv_e: &Expr,
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let Expr::Func(kind @ (FuncKind::Acos | FuncKind::Asin), args) = inv_e else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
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
    let zero_val = if *kind == FuncKind::Acos {
        Rat::one()
    } else {
        Rat::zero()
    };
    if arg == &Expr::Symbol(param.clone()) && root_u.degree().unwrap_or(0) == 0 {
        let branches = inv_prod_param_branches(&zero_val, &root_u.coeff(0), param);
        return finalize_conditional(problem, var, true, branches);
    }
    let arg_u = UniPoly::from_expr(arg, var).ok()??;
    if arg_u.degree() != Some(1)
        || !arg_u.coeff(1).is_one()
        || root_u.degree() != Some(1)
        || !root_u.coeff(1).is_one()
        || !root_u.coeff(0).is_zero()
    {
        return None;
    }
    let branches = inv_prod_x_branches(&arg_u.coeff(0), &zero_val, param)?;
    finalize_conditional(problem, var, true, branches)
}

fn inv_prod_param_branches(zero_val: &Rat, root_val: &Rat, param: &SymbolId) -> Vec<RawBranch> {
    vec![
        RawBranch {
            condition: point_condition(param, zero_val, &[]),
            answer: Answer::Identity(Domain::real()),
        },
        RawBranch {
            condition: Condition::from_guards([linear_guard(param, RelOp::Neq, zero_val)]),
            answer: root_set(vec![Root {
                expr: rat_to_expr(root_val),
                multiplicity: 1,
            }]),
        },
    ]
}

fn inv_prod_x_branches(shift: &Rat, zero_val: &Rat, param: &SymbolId) -> Option<Vec<RawBranch>> {
    let lo = Rat::from_i64(-1).checked_sub(shift).ok()?;
    let hi = Rat::one().checked_sub(shift).ok()?;
    let inv_root = zero_val.checked_sub(shift).ok()?;
    let r_inv = Root {
        expr: rat_to_expr(&inv_root),
        multiplicity: 1,
    };
    let r_a = Root {
        expr: Expr::Symbol(param.clone()),
        multiplicity: 1,
    };
    if inv_root == hi {
        return Some(vec![
            RawBranch {
                condition: interval_condition(param, None, Some((&lo, false)), &[]),
                answer: root_set(vec![r_inv.clone()]),
            },
            RawBranch {
                condition: interval_condition(param, Some((&lo, true)), Some((&hi, false)), &[]),
                answer: root_set(vec![r_a, r_inv.clone()]),
            },
            RawBranch {
                condition: interval_condition(param, Some((&hi, true)), None, &[]),
                answer: root_set(vec![r_inv]),
            },
        ]);
    }
    Some(vec![
        RawBranch {
            condition: interval_condition(param, None, Some((&lo, false)), &[]),
            answer: root_set(vec![r_inv.clone()]),
        },
        RawBranch {
            condition: interval_condition(param, Some((&lo, true)), Some((&inv_root, false)), &[]),
            answer: root_set(vec![r_a.clone(), r_inv.clone()]),
        },
        RawBranch {
            condition: point_condition(param, &inv_root, &[]),
            answer: root_set(vec![r_inv.clone()]),
        },
        RawBranch {
            condition: interval_condition(param, Some((&inv_root, false)), Some((&hi, true)), &[]),
            answer: root_set(vec![r_inv.clone(), r_a]),
        },
        RawBranch {
            condition: interval_condition(param, Some((&hi, false)), None, &[]),
            answer: root_set(vec![r_inv]),
        },
    ])
}

/// Handles `sin(x - a) = sin(x) + sin(a)` and `sin(x + a) = sin(x) + sin(a)`.
pub(super) fn try_sin_shift_sum(
    problem: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let sign = match_sin_shift_pair(lhs, rhs, var, param)
        .or_else(|| match_sin_shift_pair(rhs, lhs, var, param))?;
    let half_a = clean_expr(Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::Symbol(param.clone()),
    ]));
    let guard_expr = Expr::func(FuncKind::Sin, vec![half_a]);
    let k_sym = fresh_k(var, &Expr::Symbol(param.clone()));
    let fams = sin_shift_fams(sign, param, &k_sym);
    let branches = vec![
        RawBranch {
            condition: Condition::from_guards([Guard::zero(guard_expr.clone())]),
            answer: Answer::Identity(Domain::real()),
        },
        RawBranch {
            condition: Condition::from_guards([Guard::non_zero(guard_expr)]),
            answer: Answer::PeriodicSet {
                var: var.clone(),
                families: fams,
                completeness: Completeness::Complete,
            },
        },
    ];
    finalize_conditional(problem, var, true, branches)
}

fn sin_shift_fams(sign: i8, param: &SymbolId, k_sym: &SymbolId) -> Vec<PeriodicFamily> {
    let two_pi = pi_expr(&Rat::from_i64(2));
    if sign < 0 {
        let pi = Expr::constant(MathConst::Pi);
        vec![
            PeriodicFamily {
                base: pi.clone(),
                period: two_pi.clone(),
                param: k_sym.clone(),
            },
            PeriodicFamily {
                base: clean_expr(Expr::add(vec![Expr::Symbol(param.clone()), pi])),
                period: two_pi,
                param: k_sym.clone(),
            },
        ]
    } else {
        vec![
            PeriodicFamily {
                base: Expr::int(0),
                period: two_pi.clone(),
                param: k_sym.clone(),
            },
            PeriodicFamily {
                base: neg_expr(Expr::Symbol(param.clone())),
                period: two_pi,
                param: k_sym.clone(),
            },
        ]
    }
}

fn match_sin_shift_pair(l: &Expr, r: &Expr, var: &SymbolId, param: &SymbolId) -> Option<i8> {
    let Expr::Func(FuncKind::Sin, l_args) = l else {
        return None;
    };
    let [arg] = l_args.as_slice() else {
        return None;
    };
    let mp = MultiPoly::from_expr(arg).ok()??;
    let x_p = MultiPoly::var(var.clone());
    let a_p = MultiPoly::var(param.clone());
    let sign = if mp == x_p.checked_sub(&a_p).ok()? {
        -1_i8
    } else if mp == x_p.checked_add(&a_p).ok()? {
        1_i8
    } else {
        return None;
    };
    let Expr::Add(terms) = r else {
        return None;
    };
    let sx = Expr::func(FuncKind::Sin, vec![Expr::Symbol(var.clone())]);
    let sa = Expr::func(FuncKind::Sin, vec![Expr::Symbol(param.clone())]);
    (terms.len() == 2 && terms.contains(&sx) && terms.contains(&sa)).then_some(sign)
}
