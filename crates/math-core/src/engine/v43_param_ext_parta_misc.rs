//! Family D4 (algebraic/radical): Cubic `x*(A*x^2+B)=0` and factored radical relations.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Condition, Domain, Expr, FuncKind, Guard, Interval,
    MethodId, RelOp, Report, Root, Solution, SymbolId,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::{
    RawBranch, build_merged_1d_rat_branches, finalize_conditional, linear_guard,
};
use super::v43_param_ext_parta_log::try_parta_log;
use super::v43_param_ext_parta_trig::try_reducible_trig_param;
use super::v43_param_ext_util::{
    as_i64, certified_uni_roots, clean_expr, diff_expr, mp_to_uni, poly_ratio_expr, rat_expr,
};

pub(super) fn try_parta_misc(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    try_parta_log(problem, var, param)
        .or_else(|| try_reducible_trig_param(problem, var, param))
        .or_else(|| try_cubic_x_times_quad(problem, var, param))
        .or_else(|| try_lin_times_sqrt_ineq(problem, var, param))
        .or_else(|| try_lin_times_sqrt_shift_eq(problem, var, param))
}

fn try_cubic_x_times_quad(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let (a, b, crit) = parse_cubic_x_quad(problem, var, param)?;
    let rad_e = clean_expr(Expr::func(
        FuncKind::Sqrt,
        vec![poly_ratio_expr(&b.checked_neg().ok()?, &a, param)?],
    ));
    let neg_rad = clean_expr(Expr::mul(vec![Expr::int(-1), rad_e.clone()]));
    let branches = build_merged_1d_rat_branches(param, &crit, "param_v43_quad_case", |pv| {
        cubic_x_quad_ans(&a, &b, &neg_rad, &rad_e, pv)
    })?;
    finalize_conditional(
        problem,
        vec![var.clone()],
        MethodId::ParametricStandard,
        branches,
    )
}

fn parse_cubic_x_quad(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, Vec<Rat>)> {
    let Expr::Rel(RelOp::Eq, l, r) = problem else {
        return None;
    };
    let mp = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    if mp.degree_in(var) != 3 {
        return None;
    }
    let cs = mp.coeffs_in(var);
    if !cs.get(&2).is_none_or(MultiPoly::is_zero) || !cs.get(&0).is_none_or(MultiPoly::is_zero) {
        return None;
    }
    let a = mp_to_uni(cs.get(&3)?, param)?;
    let b = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
    if a.degree().unwrap_or(0) > 1 || b.degree().unwrap_or(0) > 1 {
        return None;
    }
    let mut crit = Vec::new();
    for cp in [&a, &b] {
        for s in certified_uni_roots(cp)? {
            if !s.b().is_zero() {
                return None;
            }
            crit.push(s.a().clone());
        }
    }
    crit.sort();
    crit.dedup();
    Some((a, b, crit))
}

fn cubic_x_quad_ans(
    a: &UniPoly,
    b: &UniPoly,
    neg_rad: &Expr,
    rad_e: &Expr,
    pv: &Rat,
) -> Option<Answer> {
    let (av, bv) = (a.eval_rat(pv).ok()?, b.eval_rat(pv).ok()?);
    if av.is_zero() && bv.is_zero() {
        return Some(Answer::Identity(Domain::real()));
    }
    if av.is_zero() || bv.is_zero() || !bv.neg_val().checked_div(&av).ok()?.is_positive() {
        return Some(Answer::RootSet {
            roots: vec![Root {
                expr: Expr::int(0),
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        });
    }
    let mut rs = vec![
        Root {
            expr: neg_rad.clone(),
            multiplicity: 1,
        },
        Root {
            expr: Expr::int(0),
            multiplicity: 1,
        },
        Root {
            expr: rad_e.clone(),
            multiplicity: 1,
        },
    ];
    rs.sort_by(|x, y| x.expr.cmp(&y.expr));
    Some(Answer::RootSet {
        roots: rs,
        completeness: Completeness::Complete,
    })
}

fn try_lin_times_sqrt_ineq(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let (op, d_cut) = parse_lin_sqrt_ineq(problem, var, param)?;
    let (a_e, d_e) = (Expr::Symbol(param.clone()), rat_expr(&d_cut));
    let (lo_ans, iv) = match op {
        RelOp::Le => (
            Answer::RootSet {
                roots: vec![Root {
                    expr: d_e.clone(),
                    multiplicity: 1,
                }],
                completeness: Completeness::Complete,
            },
            Interval::new(Bound::closed(d_e), Bound::closed(a_e)).ok()?,
        ),
        RelOp::Lt => (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Interval::new(Bound::open(d_e), Bound::open(a_e)).ok()?,
        ),
        _ => return None,
    };
    let branches = vec![
        mk_branch([linear_guard(param, RelOp::Le, &d_cut)], lo_ans),
        mk_branch(
            [linear_guard(param, RelOp::Gt, &d_cut)],
            Answer::IntervalSet {
                var: var.clone(),
                intervals: vec![iv],
            },
        ),
    ];
    finalize_conditional(
        problem,
        vec![var.clone()],
        MethodId::InequalityParametric,
        branches,
    )
}

fn parse_lin_sqrt_ineq(problem: &Expr, var: &SymbolId, param: &SymbolId) -> Option<(RelOp, Rat)> {
    let Expr::Rel(op @ (RelOp::Le | RelOp::Lt), l, r) = problem else {
        return None;
    };
    if as_i64(r) != Some(0) {
        return None;
    }
    let Expr::Mul(fs) = l.as_ref() else {
        return None;
    };
    if fs.len() != 2 {
        return None;
    }
    let (lin_e, sq_arg) = match (&fs[0], &fs[1]) {
        (e, Expr::Func(FuncKind::Sqrt, a)) | (Expr::Func(FuncKind::Sqrt, a), e) if a.len() == 1 => {
            (e, &a[0])
        }
        _ => return None,
    };
    let rad_u = UniPoly::from_expr(sq_arg, var).ok()??;
    if rad_u.degree() != Some(1) || !rad_u.coeff(1).is_one() {
        return None;
    }
    let exp_lin = MultiPoly::var(var.clone())
        .checked_sub(&MultiPoly::var(param.clone()))
        .ok()?;
    (MultiPoly::from_expr(lin_e).ok()?? == exp_lin).then(|| (*op, rad_u.coeff(0).neg_val()))
}

fn try_lin_times_sqrt_shift_eq(
    problem: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let c2 = parse_lin_sqrt_shift_c2(problem, var, param)?;
    let (c2_e, a_e) = (rat_expr(&c2), Expr::Symbol(param.clone()));
    let mut rs = vec![
        Root {
            expr: a_e,
            multiplicity: 1,
        },
        Root {
            expr: c2_e.clone(),
            multiplicity: 1,
        },
    ];
    rs.sort_by(|x, y| x.expr.cmp(&y.expr));
    let two_ans = Answer::RootSet {
        roots: rs,
        completeness: Completeness::Complete,
    };
    let one_ans = Answer::RootSet {
        roots: vec![Root {
            expr: c2_e,
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    };
    let branches = vec![
        mk_branch(
            [linear_guard(param, RelOp::Lt, &Rat::zero())],
            one_ans.clone(),
        ),
        mk_branch([linear_guard(param, RelOp::Eq, &c2)], one_ans),
        mk_branch(
            [
                linear_guard(param, RelOp::Ge, &Rat::zero()),
                linear_guard(param, RelOp::Lt, &c2),
            ],
            two_ans.clone(),
        ),
        mk_branch([linear_guard(param, RelOp::Gt, &c2)], two_ans),
    ];
    finalize_conditional(
        problem,
        vec![var.clone()],
        MethodId::ParametricStandard,
        branches,
    )
}

fn parse_lin_sqrt_shift_c2(problem: &Expr, var: &SymbolId, param: &SymbolId) -> Option<Rat> {
    let Expr::Rel(RelOp::Eq, l, r) = problem else {
        return None;
    };
    if as_i64(r) != Some(0) {
        return None;
    }
    let Expr::Mul(fs) = l.as_ref() else {
        return None;
    };
    if fs.len() != 2 {
        return None;
    }
    let (lin_e, sq_e) =
        if fs[0].free_symbols().contains(param) && !fs[1].free_symbols().contains(param) {
            (&fs[0], &fs[1])
        } else if fs[1].free_symbols().contains(param) && !fs[0].free_symbols().contains(param) {
            (&fs[1], &fs[0])
        } else {
            return None;
        };
    let exp_lin = MultiPoly::var(var.clone())
        .checked_sub(&MultiPoly::var(param.clone()))
        .ok()?;
    if MultiPoly::from_expr(lin_e).ok()?? != exp_lin {
        return None;
    }
    let s_sym = SymbolId::new("__sq");
    let sw = replace_atom(
        sq_e,
        &Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(var.clone())]),
        &Expr::Symbol(s_sym.clone()),
    );
    let su = UniPoly::from_expr(&sw, &s_sym).ok()??;
    if su.degree() != Some(1) {
        return None;
    }
    let c = su.coeff(0).neg_val().checked_div(&su.coeff(1)).ok()?;
    (!c.is_negative()).then(|| c.checked_mul(&c).ok()).flatten()
}

fn mk_branch<I: IntoIterator<Item = Guard>>(guards: I, answer: Answer) -> RawBranch {
    RawBranch {
        condition: Condition::from_guards(guards),
        answer,
        rule: "param_v43_quad_case",
    }
}

pub(super) fn replace_atom(e: &Expr, from: &Expr, to: &Expr) -> Expr {
    if e == from {
        return to.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|i| replace_atom(i, from, to)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|i| replace_atom(i, from, to)).collect()),
        Expr::Pow(b, p) => Expr::pow(replace_atom(b, from, to), replace_atom(p, from, to)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|i| replace_atom(i, from, to)).collect()),
        _ => e.clone(),
    }
}
