//! Independent TCB verifier for 1-var exponential+side (LE5a) and integer log ineq (LE6a).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Answer, Completeness, Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;

use super::common::{
    v_cmp, v_const_rat, v_diff, v_eval_rel, v_flip_rel, v_func_args, v_rat_expr, v_rootset_matches,
};

pub(super) fn check_1var_exp_side_v(ctx: &VerificationContext<'_>, items: &[Expr]) -> bool {
    let Some((var, base, rhs, q, side)) = parse_1var_exp_side_v(items) else {
        return false;
    };
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    if ctx.target_vars != [var.clone()] {
        return false;
    }
    let Some(cands) = v_quad_exp_roots(&q, &base, &rhs) else {
        return false;
    };
    let expected: Vec<Expr> = cands
        .into_iter()
        .filter(|rt| v_eval_rel(side, &BTreeMap::from([(var.clone(), rt.clone())])) == Some(true))
        .collect();
    v_rootset_matches(roots, &expected)
}

fn parse_1var_exp_side_v(items: &[Expr]) -> Option<(SymbolId, Rat, Rat, UniPoly, &Expr)> {
    let syms: BTreeSet<SymbolId> = items.iter().flat_map(Expr::free_symbols).collect();
    let (1, Some(var)) = (syms.len(), syms.into_iter().next()) else {
        return None;
    };
    let (eq, side) = match (&items[0], &items[1]) {
        (Expr::Rel(RelOp::Eq, _, _), Expr::Rel(op, _, _)) if *op != RelOp::Eq => {
            (&items[0], &items[1])
        }
        (Expr::Rel(op, _, _), Expr::Rel(RelOp::Eq, _, _)) if *op != RelOp::Eq => {
            (&items[1], &items[0])
        }
        _ => return None,
    };
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (Expr::Pow(be, ee), Some(rhs)) = (l.as_ref(), v_const_rat(r)) else {
        return None;
    };
    let base = v_const_rat(be).filter(|b| b.is_positive() && !b.is_one())?;
    if !rhs.is_positive() {
        return None;
    }
    let q = UniPoly::from_expr(ee, &var).ok()??;
    (q.degree() == Some(2)).then_some((var, base, rhs, q, side))
}

fn v_quad_exp_roots(q: &UniPoly, base: &Rat, rhs: &Rat) -> Option<Vec<Expr>> {
    let (a, b, c) = (q.coeff(2), q.coeff(1), q.coeff(0));
    let log_r = Expr::log(v_rat_expr(rhs), v_rat_expr(base));
    let b2 = b.checked_mul(&b).ok()?;
    let neg4a = Rat::from_i64(-4).checked_mul(&a).ok()?;
    let disc = Expr::add(vec![
        v_rat_expr(&b2),
        Expr::mul(vec![v_rat_expr(&neg4a), v_diff(&v_rat_expr(&c), &log_r)]),
    ]);
    let ord = v_cmp(&disc, &Expr::int(0))?;
    if ord == Ordering::Less {
        return Some(Vec::new());
    }
    let two_a = v_rat_expr(&Rat::from_i64(2).checked_mul(&a).ok()?);
    let neg_b = v_rat_expr(&b.neg_val());
    if ord == Ordering::Equal {
        return Some(vec![Expr::mul(vec![
            neg_b,
            Expr::pow(two_a, Expr::int(-1)),
        ])]);
    }
    let sd = Expr::func(FuncKind::Sqrt, vec![disc]);
    Some(vec![
        Expr::mul(vec![
            v_diff(&neg_b, &sd),
            Expr::pow(two_a.clone(), Expr::int(-1)),
        ]),
        Expr::mul(vec![
            Expr::add(vec![neg_b, sd]),
            Expr::pow(two_a, Expr::int(-1)),
        ]),
    ])
}

pub(super) fn check_int_log_ineq_v(ctx: &VerificationContext<'_>, items: &[Expr]) -> bool {
    let Some((var, lp, ap, base, eff)) = parse_int_log_v(items) else {
        return false;
    };
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    if ctx.target_vars != [var] {
        return false;
    }
    let Some(expected) = enum_int_log_v(&lp, &ap, &base, eff) else {
        return false;
    };
    v_rootset_matches(roots, &expected)
}

fn parse_int_log_v(items: &[Expr]) -> Option<(SymbolId, UniPoly, UniPoly, Rat, RelOp)> {
    let (mut var, mut rel) = (None, None);
    for it in items {
        if let Some([Expr::Symbol(v), s]) = v_func_args(it, "set_in", 2)
            && v_func_args(s, "set_Z", 1).is_some()
        {
            var = Some(v.clone());
        } else if matches!(
            it,
            Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _)
        ) {
            rel = Some(it);
        }
    }
    let (var, Expr::Rel(op, l, r)) = (var?, rel?) else {
        return None;
    };
    let (lin_e, log_e, eff) = match (l.as_ref(), r.as_ref()) {
        (lin, Expr::Func(FuncKind::Log, a)) if a.len() == 2 => (lin, a, *op),
        (Expr::Func(FuncKind::Log, a), lin) if a.len() == 2 => (lin, a, v_flip_rel(*op)),
        _ => return None,
    };
    if !matches!(eff, RelOp::Lt | RelOp::Le) {
        return None;
    }
    let base = v_const_rat(&log_e[1]).filter(|b| b.is_integer() && *b > Rat::one())?;
    let (lp, ap) = (
        UniPoly::from_expr(lin_e, &var).ok()??,
        UniPoly::from_expr(&log_e[0], &var).ok()??,
    );
    let ok = lp.degree() == Some(1)
        && ap.degree() == Some(1)
        && lp.coeff(1).is_positive()
        && ap.coeff(1).is_positive();
    ok.then_some((var, lp, ap, base, eff))
}

fn enum_int_log_v(lp: &UniPoly, ap: &UniPoly, base: &Rat, eff: RelOp) -> Option<Vec<Expr>> {
    let bi = base.numer().to_i64()?;
    let min_r = ap.coeff(0).neg_val().checked_div(&ap.coeff(1)).ok()?;
    let min_x = min_r.numer().to_i64()?.div_euclid(min_r.denom().to_i64()?) + 1;
    let mut expected = Vec::new();
    for x in (min_x..).take(64) {
        let xr = Rat::from_i64(x);
        let (lv, av) = (lp.eval_rat(&xr).ok()?, ap.eval_rat(&xr).ok()?);
        if av.is_positive() && lv.is_integer() {
            let li = lv.numer().to_i64()?;
            let lhs = base.checked_pow(i32::try_from(li).unwrap_or(0)).ok()?;
            let holds = if eff == RelOp::Lt {
                lhs < av
            } else {
                lhs <= av
            };
            if holds {
                expected.push(Expr::int(x));
            } else if x > min_x + 2 && lhs > av && li >= 1 && Rat::from_i64(bi - 1) >= ap.coeff(1) {
                break;
            }
        }
    }
    Some(expected)
}
