//! Independent TCB verifier for Family C2-logexp (LE1–LE6).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Confidence, Expr, FuncKind, Interval, Obligation, RelOp,
    Step, StepKind, SymbolId, VerifyFailure,
};
use crate::num::{Int, Rat};

use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;

use super::common::{
    VTuple, v_cmp, v_const_eq, v_const_rat, v_diff, v_eval_rel, v_flip_rel, v_intervals_equal,
    v_rat_expr, v_rootset_matches, v_sub_one, v_tuple_satisfies,
};

/// Verifies monotone log-product interval conclusions (`[229]`).
pub(super) fn check_interval(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.obligation != Obligation::IntervalSignProof
        || step.kind != StepKind::Conclusion
    {
        return None;
    }
    let Expr::System(items) = ctx.original_problem else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    check_monotone_log_prod_v(ctx, items).then_some(Ok(Confidence::Proved))
}

/// Verifies 1-var log/exp+side and integer-log root-set conclusions (`[75]`, `[78]`, `[216]`).
pub(super) fn check_roots(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real || step.kind != StepKind::Conclusion {
        return false;
    }
    let Expr::System(items) = ctx.original_problem else {
        return false;
    };
    if items.len() != 2 {
        return false;
    }
    check_1var_log_poly_side_v(ctx, items)
        || super::logexp_1var_v::check_1var_exp_side_v(ctx, items)
        || super::logexp_1var_v::check_int_log_ineq_v(ctx, items)
}

/// Verifies 2-var log/exp `NonlinearSystemProof` conclusions (`[15]`, `[16]`, `[72]`,
/// `[77]`, `[80]`, `[82]`, `[83]`, `[99]`, `[111]`, `[121]`, `[139]`, `[151]`,
/// `[154]`, `[164]`, `[170]`, `[187]`, `[202]`, `[225]`, `[234]`).
pub(super) fn check_system(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real || step.kind != StepKind::Conclusion {
        return None;
    }
    let Expr::System(items) = ctx.original_problem else {
        return None;
    };
    let vars: Vec<SymbolId> = items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.len() != 2 {
        return None;
    }
    let Some(Answer::SolutionTuples {
        vars: av,
        tuples,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return None;
    };
    if av != &vars || tuples.is_empty() {
        return None;
    }
    if !all_tuples_distinct_and_valid(items, &vars, tuples) {
        return None;
    }
    if super::logexp_poly_v::check_log_lift_complete(items, &vars, tuples)
        || super::logexp_exp_v::check_linear_exp_complete(items, &vars, tuples)
        || super::logexp_exp_v::check_sym_prod_exp_complete(items, &vars, tuples)
        || super::logexp_exp_v::check_sym_const_log_complete(items, &vars, tuples)
        || super::logexp_sqz_v::check_exp_abs_squeeze_complete(items, &vars, tuples)
        || super::logexp_sqz_v::check_exp_sq_bound_complete(items, &vars, tuples)
        || super::logexp_comp_v::check_composite_or_varbase_complete(items, &vars, tuples)
        || super::logexp_exp_v::check_frac_pow_sym_complete(items, &vars, tuples)
    {
        return Some(Ok(Confidence::Proved));
    }
    None
}

fn all_tuples_distinct_and_valid(items: &[Expr], vars: &[SymbolId], tuples: &[VTuple]) -> bool {
    for (i, t) in tuples.iter().enumerate() {
        if t.len() != vars.len() || !v_tuple_satisfies(items, t) {
            return false;
        }
        let dup = tuples[i + 1..].iter().any(|o| {
            vars.iter().all(|v| {
                t.get(v)
                    .zip(o.get(v))
                    .is_some_and(|(a, b)| v_const_eq(a, b))
            })
        });
        if dup {
            return false;
        }
    }
    true
}

pub(super) fn v_prime_pow(b: &Rat) -> Option<(Rat, i64)> {
    for p in [2i64, 3, 5, 7, 10, 6, 11] {
        let pr = Rat::from_i64(p);
        for k in -6i64..=6i64 {
            if k != 0 && pr.checked_pow(i32::try_from(k).ok()?).ok() == Some(b.clone()) {
                return Some((pr, k));
            }
        }
    }
    None
}

fn check_monotone_log_prod_v(ctx: &VerificationContext<'_>, items: &[Expr]) -> bool {
    let Some((var, lo, lo_cl, pe, rhs, eff)) = parse_monotone_log_v(items) else {
        return false;
    };
    let Some(Answer::IntervalSet { var: av, intervals }) = ctx.answer else {
        return false;
    };
    let [iv] = intervals.as_slice() else {
        return false;
    };
    if av != &var {
        return false;
    }
    let r_ep = match eff {
        RelOp::Le | RelOp::Lt => match iv.upper().endpoint() {
            crate::ast::Endpoint::Finite(e) => e,
            _ => return false,
        },
        RelOp::Ge | RelOp::Gt => match iv.lower().endpoint() {
            crate::ast::Endpoint::Finite(e) => e,
            _ => return false,
        },
        _ => return false,
    };
    if v_cmp(r_ep, &v_rat_expr(&lo)).is_none_or(|o| o == Ordering::Less)
        || !v_const_eq(&v_sub_one(pe, &var, r_ep), &v_rat_expr(&rhs))
    {
        return false;
    }
    let lo_b = if lo_cl {
        Bound::closed(v_rat_expr(&lo))
    } else {
        Bound::open(v_rat_expr(&lo))
    };
    let Ok(exp) = (match eff {
        RelOp::Le => Interval::new(lo_b, Bound::closed(r_ep.clone())),
        RelOp::Lt => Interval::new(lo_b, Bound::open(r_ep.clone())),
        RelOp::Ge => Interval::new(Bound::closed(r_ep.clone()), Bound::pos_inf()),
        RelOp::Gt => Interval::new(Bound::open(r_ep.clone()), Bound::pos_inf()),
        _ => return false,
    }) else {
        return false;
    };
    v_intervals_equal(intervals, &[exp])
}

fn parse_monotone_log_v(items: &[Expr]) -> Option<(SymbolId, Rat, bool, &Expr, Rat, RelOp)> {
    let syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    let (1, Some(var)) = (syms.len(), syms.into_iter().next()) else {
        return None;
    };
    let (mut lower, mut ineq) = (None, None);
    for it in items {
        if let Expr::Rel(op, l, r) = it {
            if l.as_ref() == &Expr::Symbol(var.clone())
                && matches!(op, RelOp::Gt | RelOp::Ge)
                && let Some(c) = v_const_rat(r)
            {
                lower = Some((c, *op == RelOp::Ge));
            } else if r.as_ref() == &Expr::Symbol(var.clone())
                && matches!(op, RelOp::Lt | RelOp::Le)
                && let Some(c) = v_const_rat(l)
            {
                lower = Some((c, *op == RelOp::Le));
            } else {
                ineq = Some(it);
            }
        }
    }
    let ((lo, lo_cl), Expr::Rel(op, l, r)) = (lower?, ineq?) else {
        return None;
    };
    let (pe, rhs, eff) = match (v_const_rat(r), v_const_rat(l)) {
        (Some(c), None) => (l.as_ref(), c, *op),
        (None, Some(c)) => (r.as_ref(), c, v_flip_rel(*op)),
        _ => return None,
    };
    let Expr::Mul(fs) = pe else { return None };
    let [Expr::Func(FuncKind::Log, g1), Expr::Func(FuncKind::Log, g2)] = fs.as_slice() else {
        return None;
    };
    if g1.len() != 2 || g2.len() != 2 {
        return None;
    }
    let (b1, b2) = (v_const_rat(&g1[1])?, v_const_rat(&g2[1])?);
    if b1 <= Rat::one() || b2 <= Rat::one() {
        return None;
    }
    let (p1, p2) = (
        UniPoly::from_expr(&g1[0], &var).ok()??,
        UniPoly::from_expr(&g2[0], &var).ok()??,
    );
    (v_poly_inc_ge1(&p1, &lo) && v_poly_inc_ge1(&p2, &lo)).then_some((var, lo, lo_cl, pe, rhs, eff))
}

fn v_poly_inc_ge1(p: &UniPoly, lo: &Rat) -> bool {
    if p.degree().is_none_or(|d| d == 0 || d > 2) {
        return false;
    }
    let (Ok(v), Ok(dp)) = (p.eval_rat(lo), p.derivative()) else {
        return false;
    };
    v >= Rat::one()
        && if dp.degree() == Some(0) {
            dp.coeff(0).is_positive()
        } else {
            dp.coeff(1).is_positive() && dp.eval_rat(lo).is_ok_and(|x| x.is_positive())
        }
}

fn check_1var_log_poly_side_v(ctx: &VerificationContext<'_>, items: &[Expr]) -> bool {
    let Some((var, eq, side)) = split_1var_eq_side_v(items) else {
        return false;
    };
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    if ctx.target_vars != [var.clone()] || roots.iter().any(|r| r.multiplicity != 1) {
        return false;
    }
    let Some(base) = find_log_b_v(eq) else {
        return false;
    };
    let (pb, _) = v_prime_pow(&base).unwrap_or((base, 1));
    let t = SymbolId::new("__vt");
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return false;
    };
    let Some(rw) = rw_log_mono_v(&v_diff(l, r), &var, &pb, &t) else {
        return false;
    };
    let Ok(Some(poly)) = UniPoly::from_expr(&rw, &t) else {
        return false;
    };
    if poly.degree().is_none_or(|d| d == 0 || d > 2) {
        return false;
    }
    let a = if poly.degree() == Some(2) {
        poly.coeff(2)
    } else {
        Rat::zero()
    };
    let Some(t_rts) = super::common::v_quad_roots_rat(&a, &poly.coeff(1), &poly.coeff(0)) else {
        return false;
    };
    let expected: Vec<Expr> = t_rts
        .into_iter()
        .map(|tr| Expr::pow(v_rat_expr(&pb), tr))
        .filter(|xv| {
            let env = BTreeMap::from([(var.clone(), xv.clone())]);
            v_eval_rel(side, &env) == Some(true) && v_eval_rel(eq, &env) == Some(true)
        })
        .collect();
    v_rootset_matches(roots, &expected)
}

fn split_1var_eq_side_v(items: &[Expr]) -> Option<(SymbolId, &Expr, &Expr)> {
    let syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    let (1, Some(var)) = (syms.len(), syms.into_iter().next()) else {
        return None;
    };
    match (&items[0], &items[1]) {
        (Expr::Rel(RelOp::Eq, _, _), Expr::Rel(op, _, _)) if *op != RelOp::Eq => {
            Some((var, &items[0], &items[1]))
        }
        (Expr::Rel(op, _, _), Expr::Rel(RelOp::Eq, _, _)) if *op != RelOp::Eq => {
            Some((var, &items[1], &items[0]))
        }
        _ => None,
    }
}

pub(super) fn find_log_b_v(e: &Expr) -> Option<Rat> {
    if let Expr::Func(FuncKind::Log, a) = e
        && a.len() == 2
        && let Some(b) = v_const_rat(&a[1])
        && b.is_positive()
        && !b.is_one()
    {
        return Some(b);
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs.iter().find_map(find_log_b_v),
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => find_log_b_v(b).or_else(|| find_log_b_v(ex)),
        _ => None,
    }
}

fn rw_log_mono_v(e: &Expr, var: &SymbolId, base: &Rat, t: &SymbolId) -> Option<Expr> {
    if let Expr::Func(FuncKind::Log, a) = e
        && a.len() == 2
    {
        let (pb, bk) = v_prime_pow(&v_const_rat(&a[1])?)?;
        if pb != *base {
            return None;
        }
        let inv = Rat::new(Int::one(), Int::from_i64(bk)).ok()?;
        let (c, deg) = ext_mono_v(&a[0], var)?;
        if deg <= 0 || !c.is_positive() {
            return None;
        }
        let lc = if c.is_one() {
            Rat::zero()
        } else {
            let (pc, ck) = v_prime_pow(&c)?;
            if pc != *base {
                return None;
            }
            Rat::from_i64(ck)
        };
        return Some(Expr::mul(vec![
            v_rat_expr(&inv),
            Expr::add(vec![
                v_rat_expr(&lc),
                Expr::mul(vec![Expr::int(deg), Expr::Symbol(t.clone())]),
            ]),
        ]));
    }
    match e {
        Expr::Symbol(s) if s == var => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rw_log_mono_v(x, var, base, t))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rw_log_mono_v(x, var, base, t))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, ex) => Some(Expr::pow(
            rw_log_mono_v(b, var, base, t)?,
            rw_log_mono_v(ex, var, base, t)?,
        )),
        _ => Some(e.clone()),
    }
}

fn ext_mono_v(e: &Expr, var: &SymbolId) -> Option<(Rat, i64)> {
    match e {
        Expr::Symbol(s) if s == var => Some((Rat::one(), 1)),
        Expr::Int(_) | Expr::Rat(_) => Some((v_const_rat(e)?, 0)),
        Expr::Mul(xs) => {
            let (mut c, mut d) = (Rat::one(), 0i64);
            for x in xs {
                let (cx, dx) = ext_mono_v(x, var)?;
                c = c.checked_mul(&cx).ok()?;
                d = d.checked_add(dx)?;
            }
            Some((c, d))
        }
        _ => None,
    }
}
