//! 1-var exp+side (LE5a), sequential exp+quad (LE5b), and integer log ineq (LE6a).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, FuncKind, MethodId, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::common::{
    clean, const_rat, dedup_exprs, dedup_tuples, diff_expr, eval_rel_at, exact_cmp, exact_eq,
    flip_rel, func_args, rat_expr, sqrt_expr, sub_one, tuple_ok,
};

use super::logexp_comp::replace_exact_expr;

use super::{build_root_sol, build_tuple_sol};

/// LE5a: 1-var `b^(a x^2 + c x + d) = k` + side inequality (`[78]`).
pub(super) fn try_solve_1var_exp_side(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((var, base, rhs, q, side)) = parse_1var_exp_side(items, opts)? else {
        return Ok(None);
    };
    if !rhs.is_positive() {
        return Ok(build_root_sol(
            input,
            var,
            Vec::new(),
            "sys_v43_side_ineq",
            MethodId::ExponentialEqStandard,
        ));
    }
    let Some(cands) = solve_quad_exp_roots(&q, &base, &rhs) else {
        return Ok(None);
    };
    let roots: Vec<Expr> = cands
        .into_iter()
        .filter(|rt| eval_rel_at(side, &BTreeMap::from([(var.clone(), rt.clone())])) == Some(true))
        .collect();
    Ok(build_root_sol(
        input,
        var,
        dedup_exprs(roots),
        "sys_v43_side_ineq",
        MethodId::ExponentialEqStandard,
    ))
}

type ExpSideParsed<'a> = (SymbolId, Rat, Rat, UniPoly, &'a Expr);

fn parse_1var_exp_side<'a>(
    items: &'a [Expr],
    opts: &Opts,
) -> Result<Option<ExpSideParsed<'a>>, Unsupported> {
    if items.len() != 2 {
        return Ok(None);
    }
    let syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    let (1, Some(var)) = (syms.len(), syms.into_iter().next()) else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|tv| tv != &var) {
        return Ok(None);
    }
    let (eq, side) = match (&items[0], &items[1]) {
        (Expr::Rel(RelOp::Eq, _, _), Expr::Rel(op, _, _)) if *op != RelOp::Eq => {
            (&items[0], &items[1])
        }
        (Expr::Rel(op, _, _), Expr::Rel(RelOp::Eq, _, _)) if *op != RelOp::Eq => {
            (&items[1], &items[0])
        }
        _ => return Ok(None),
    };
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
    };
    let (Expr::Pow(be, ee), Some(rhs)) = (l.as_ref(), const_rat(r)) else {
        return Ok(None);
    };
    let Some(base) = const_rat(be).filter(|b| b.is_positive() && !b.is_one()) else {
        return Ok(None);
    };
    let Some(q) = UniPoly::from_expr(ee, &var)? else {
        return Ok(None);
    };
    Ok((q.degree() == Some(2)).then_some((var, base, rhs, q, side)))
}

fn solve_quad_exp_roots(q: &UniPoly, base: &Rat, rhs: &Rat) -> Option<Vec<Expr>> {
    let (a, b, c) = (q.coeff(2), q.coeff(1), q.coeff(0));
    let log_rhs = Expr::log(rat_expr(rhs), rat_expr(base));
    let disc = clean(&Expr::add(vec![
        rat_expr(&b.checked_mul(&b).ok()?),
        Expr::mul(vec![
            rat_expr(&Rat::from_i64(-4).checked_mul(&a).ok()?),
            diff_expr(&rat_expr(&c), &log_rhs),
        ]),
    ]));
    let ord = exact_cmp(&disc, &Expr::int(0))?;
    if ord == Ordering::Less {
        return Some(Vec::new());
    }
    let two_a = rat_expr(&Rat::from_i64(2).checked_mul(&a).ok()?);
    let neg_b = rat_expr(&b.neg_val());
    if ord == Ordering::Equal {
        return Some(vec![clean(&Expr::mul(vec![
            neg_b,
            Expr::pow(two_a, Expr::int(-1)),
        ]))]);
    }
    let sd = sqrt_expr(disc);
    Some(vec![
        clean(&Expr::mul(vec![
            diff_expr(&neg_b, &sd),
            Expr::pow(two_a.clone(), Expr::int(-1)),
        ])),
        clean(&Expr::mul(vec![
            Expr::add(vec![neg_b, sd]),
            Expr::pow(two_a, Expr::int(-1)),
        ])),
    ])
}

/// LE5b: Sequential 2-eq exp-quadratic system (`[80]`).
pub(super) fn try_solve_seq_exp_quad(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if items.len() != 2 || opts.target_var().is_some() {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.len() != 2 {
        return Ok(None);
    }
    for (eq1, eq2) in [(&items[0], &items[1]), (&items[1], &items[0])] {
        let s2 = eq2.free_symbols();
        let (1, Some(vp)) = (s2.len(), s2.into_iter().next()) else {
            continue;
        };
        let Some(vx) = vars.iter().find(|v| *v != &vp).cloned() else {
            continue;
        };
        let Some(p_vals) = solve_1var_single_exp_poly_eq(eq2, &vp)? else {
            continue;
        };
        let tuples = lift_seq_exp_tuples(items, eq1, &vp, &vx, p_vals)?;
        return Ok(build_tuple_sol(
            input,
            vars.clone(),
            dedup_tuples(&vars, tuples),
            "sys_v43_log_exp_elim",
            Vec::new(),
        ));
    }
    Ok(None)
}

fn lift_seq_exp_tuples(
    items: &[Expr],
    eq1: &Expr,
    vp: &SymbolId,
    vx: &SymbolId,
    p_vals: Vec<Expr>,
) -> Result<Vec<BTreeMap<SymbolId, Expr>>, Unsupported> {
    let mut tuples = Vec::new();
    for pv in p_vals {
        let Expr::Rel(RelOp::Eq, l, r) = sub_one(eq1, vp, &pv) else {
            continue;
        };
        let Some(qp) = UniPoly::from_expr(&clean(&diff_expr(&l, &r)), vx)? else {
            continue;
        };
        let ext = real_roots(&qp)?;
        if ext.unresolved_real {
            continue;
        }
        for (xv, _) in ext.roots {
            let t = BTreeMap::from([(vp.clone(), pv.clone()), (vx.clone(), clean(&xv))]);
            if tuple_ok(items, &t) {
                tuples.push(t);
            }
        }
    }
    Ok(tuples)
}

fn solve_1var_single_exp_poly_eq(
    eq: &Expr,
    var: &SymbolId,
) -> Result<Option<Vec<Expr>>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
    };
    let Some(atom) = find_first_pow_var(eq, var) else {
        return Ok(None);
    };
    let Expr::Pow(be, ee) = &atom else {
        return Ok(None);
    };
    let Some(base) = const_rat(be).filter(|b| b.is_positive() && !b.is_one()) else {
        return Ok(None);
    };
    let u = SymbolId::new("__u_se");
    let rw = replace_exact_expr(&diff_expr(l, r), &atom, &Expr::Symbol(u.clone()));
    let Some(poly) = UniPoly::from_expr(&rw, &u)? else {
        return Ok(None);
    };
    if poly.is_zero() || poly.degree().is_none_or(|d| d == 0) {
        return Ok(None);
    }
    let ext = real_roots(&poly)?;
    if ext.unresolved_real {
        return Ok(None);
    }
    let mut out = Vec::new();
    for (u_rt, _) in ext.roots {
        let Some(k_exp) = const_rat(&u_rt)
            .filter(Rat::is_positive)
            .and_then(|ur| exact_int_log(&ur, &base))
        else {
            continue;
        };
        collect_rat_eq_roots(ee, k_exp, var, &mut out)?;
    }
    Ok(Some(dedup_exprs(out)))
}

fn collect_rat_eq_roots(
    ee: &Expr,
    k_exp: i64,
    var: &SymbolId,
    out: &mut Vec<Expr>,
) -> Result<(), Unsupported> {
    if let Some(rf) =
        crate::poly::rational::extract_rational(&diff_expr(ee, &Expr::int(k_exp)), var)?
        && !rf.numer.is_zero()
    {
        let ex2 = real_roots(&rf.numer)?;
        if !ex2.unresolved_real {
            for (rt, _) in ex2.roots {
                if !rf
                    .guards
                    .iter()
                    .any(|g| exact_eq(&sub_one(g, var, &rt), &Expr::int(0)))
                {
                    out.push(clean(&rt));
                }
            }
        }
    }
    Ok(())
}

fn find_first_pow_var(e: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Expr::Pow(b, ex) = e
        && const_rat(b).is_some()
        && ex.free_symbols().contains(var)
    {
        return Some(e.clone());
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_first_pow_var(x, var))
        }
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
            find_first_pow_var(b, var).or_else(|| find_first_pow_var(ex, var))
        }
        _ => None,
    }
}

pub(super) fn exact_int_log(val: &Rat, base: &Rat) -> Option<i64> {
    for k in -8i64..=8i64 {
        if let Ok(pw) = base.checked_pow(i32::try_from(k).ok()?)
            && pw == *val
        {
            return Some(k);
        }
    }
    None
}

/// LE6a: `{x - c < log_b(x + d), x in Z}` (`[75]`).
pub(super) fn try_solve_int_log_ineq(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((var, lp, ap, base, eff)) = parse_int_log_ineq(items, opts)? else {
        return Ok(None);
    };
    let Some(roots) = enum_int_log_roots(&lp, &ap, &base, eff)? else {
        return Ok(None);
    };
    Ok(build_root_sol(
        input,
        var,
        roots,
        "dioph_finite_enumeration",
        MethodId::ArithmeticStandard,
    ))
}

type IntLogIneq = (SymbolId, UniPoly, UniPoly, Rat, RelOp);

fn parse_int_log_ineq(items: &[Expr], opts: &Opts) -> Result<Option<IntLogIneq>, Unsupported> {
    if items.len() != 2 {
        return Ok(None);
    }
    let (mut var, mut rel) = (None, None);
    for it in items {
        if let Some([Expr::Symbol(v), s]) = func_args(it, "set_in", 2)
            && func_args(s, "set_Z", 1).is_some()
        {
            var = Some(v.clone());
        } else if matches!(
            it,
            Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _)
        ) {
            rel = Some(it);
        }
    }
    let (Some(var), Some(Expr::Rel(op, l, r))) = (var, rel) else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|tv| tv != &var) {
        return Ok(None);
    }
    let (lin_e, log_e, eff) = match (l.as_ref(), r.as_ref()) {
        (lin, Expr::Func(FuncKind::Log, a)) if a.len() == 2 => (lin, a, *op),
        (Expr::Func(FuncKind::Log, a), lin) if a.len() == 2 => (lin, a, flip_rel(*op)),
        _ => return Ok(None),
    };
    if !matches!(eff, RelOp::Lt | RelOp::Le) {
        return Ok(None);
    }
    let Some(base) = const_rat(&log_e[1]).filter(|b| b.is_integer() && *b > Rat::one()) else {
        return Ok(None);
    };
    let (Some(lp), Some(ap)) = (
        UniPoly::from_expr(lin_e, &var)?,
        UniPoly::from_expr(&log_e[0], &var)?,
    ) else {
        return Ok(None);
    };
    let ok = lp.degree() == Some(1)
        && ap.degree() == Some(1)
        && lp.coeff(1).is_positive()
        && ap.coeff(1).is_positive();
    Ok(ok.then_some((var, lp, ap, base, eff)))
}

fn enum_int_log_roots(
    lp: &UniPoly,
    ap: &UniPoly,
    base: &Rat,
    eff: RelOp,
) -> Result<Option<Vec<Expr>>, Unsupported> {
    let Some(b_int) = base.numer().to_i64() else {
        return Ok(None);
    };
    let (a1, a0) = (ap.coeff(1), ap.coeff(0));
    let Ok(min_x_r) = a0.neg_val().checked_div(&a1) else {
        return Ok(None);
    };
    let min_x = floor_rat(&min_x_r)? + 1;
    let mut roots = Vec::new();
    for x in (min_x..).take(64) {
        let xr = Rat::from_i64(x);
        let (lin_v, arg_v) = (lp.eval_rat(&xr)?, ap.eval_rat(&xr)?);
        if arg_v.is_positive() && lin_v.is_integer() {
            let Some(li) = lin_v.numer().to_i64() else {
                return Ok(None);
            };
            let Ok(lhs) = base.checked_pow(i32::try_from(li).unwrap_or(0)) else {
                return Ok(None);
            };
            let holds = if eff == RelOp::Lt {
                lhs < arg_v
            } else {
                lhs <= arg_v
            };
            if holds {
                roots.push(Expr::int(x));
            } else if x > min_x + 2 && lhs > arg_v && li >= 1 && Rat::from_i64(b_int - 1) >= a1 {
                break;
            }
        }
    }
    Ok(Some(roots))
}

fn floor_rat(r: &Rat) -> Result<i64, Unsupported> {
    let n = r
        .numer()
        .to_i64()
        .ok_or(Unsupported::OutOfScope("overflow"))?;
    let d = r
        .denom()
        .to_i64()
        .ok_or(Unsupported::OutOfScope("overflow"))?;
    Ok(n.div_euclid(d))
}
