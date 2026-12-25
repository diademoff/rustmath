//! Independent TCB verifier for triangular formula-evaluation systems.
//!
//! Zero solver imports: independently re-extracts constant assignments (including
//! formula-assigned `e` / `\pi`), substitutes into every original equation, checks
//! exact equality via `trans_const_eq_holds`, and confirms unique linear solvability.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Answer, BaseSet, Completeness, Expr, MathConst, RelOp, Step, SymbolId};

use super::obligations::VerificationContext;

/// Verifies a triangular formula-evaluation `NonlinearSystemProof` step.
pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    let Expr::System(raw_eqs) = ctx.original_problem else {
        return None;
    };
    if !(2..=5).contains(&raw_eqs.len())
        || !raw_eqs
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return None;
    }
    let eqs = normalize_rebound_eqs(raw_eqs);
    let expected_vars: BTreeSet<SymbolId> = eqs.iter().flat_map(Expr::free_symbols).collect();
    if expected_vars.len() != eqs.len() || !expected_vars.iter().eq(ctx.target_vars.iter()) {
        return None;
    }
    let (known, main_eq) = split_assigns_and_main(&eqs)?;
    let remaining: Vec<&SymbolId> = expected_vars
        .iter()
        .filter(|s| !known.contains_key(*s))
        .collect();
    if remaining.len() != 1 {
        return None;
    }
    let target = remaining[0];
    if !is_uniquely_linear(&sub_map(main_eq, &known), target) {
        return None;
    }
    verify_formula_tuple(ctx, step, &eqs, &expected_vars, target)
}

fn normalize_rebound_eqs(raw_eqs: &[Expr]) -> Vec<Expr> {
    let rebind_e = raw_eqs.iter().any(|e| {
        matches!(
            e,
            Expr::Rel(RelOp::Eq, l, r)
                if **l == Expr::Const(MathConst::E) || **r == Expr::Const(MathConst::E)
        )
    });
    let rebind_pi = raw_eqs.iter().any(|e| {
        matches!(
            e,
            Expr::Rel(RelOp::Eq, l, r)
                if (**l == Expr::Const(MathConst::Pi) && r.free_symbols().is_empty())
                    || (**r == Expr::Const(MathConst::Pi) && l.free_symbols().is_empty())
        )
    });
    raw_eqs
        .iter()
        .map(|e| rewrite_consts(e, rebind_e, rebind_pi))
        .collect()
}

fn split_assigns_and_main(eqs: &[Expr]) -> Option<(BTreeMap<SymbolId, Expr>, &Expr)> {
    let mut known = BTreeMap::new();
    let mut main_eq = None;
    for eq in eqs {
        if let Some((s, v)) = parse_assign(eq) {
            if known.insert(s, v).is_some() {
                return None;
            }
        } else if main_eq.replace(eq).is_some() {
            return None;
        }
    }
    Some((known, main_eq?))
}

fn verify_formula_tuple(
    ctx: &VerificationContext<'_>,
    step: &Step,
    eqs: &[Expr],
    expected_vars: &BTreeSet<SymbolId>,
    target: &SymbolId,
) -> Option<()> {
    let Some(Answer::SolutionTuples {
        vars,
        tuples,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return None;
    };
    if vars != ctx.target_vars || tuples.len() != 1 {
        return None;
    }
    let tuple = &tuples[0];
    if tuple.len() != expected_vars.len()
        || !tuple.keys().eq(expected_vars.iter())
        || tuple.values().any(|v| !v.free_symbols().is_empty())
    {
        return None;
    }
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        if !super::trans_const_eq_holds(&sub_map(l, tuple), &sub_map(r, tuple)) {
            return None;
        }
    }
    let expected_after = Expr::rel(
        RelOp::Eq,
        Expr::Symbol(target.clone()),
        tuple.get(target)?.clone(),
    );
    (step.after == expected_after).then_some(())
}

fn rewrite_consts(expr: &Expr, rebind_e: bool, rebind_pi: bool) -> Expr {
    match expr {
        Expr::Const(MathConst::E) if rebind_e => Expr::sym("e"),
        Expr::Const(MathConst::Pi) if rebind_pi => Expr::sym("pi"),
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| rewrite_consts(x, rebind_e, rebind_pi))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| rewrite_consts(x, rebind_e, rebind_pi))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            rewrite_consts(b, rebind_e, rebind_pi),
            rewrite_consts(e, rebind_e, rebind_pi),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter()
                .map(|a| rewrite_consts(a, rebind_e, rebind_pi))
                .collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            rewrite_consts(l, rebind_e, rebind_pi),
            rewrite_consts(r, rebind_e, rebind_pi),
        ),
        other => other.clone(),
    }
}

fn parse_assign(eq: &Expr) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Expr::Symbol(s) = l.as_ref()
        && r.free_symbols().is_empty()
    {
        return Some((s.clone(), r.as_ref().clone()));
    }
    if let Expr::Symbol(s) = r.as_ref()
        && l.free_symbols().is_empty()
    {
        return Some((s.clone(), l.as_ref().clone()));
    }
    None
}

fn sub_map(expr: &Expr, map: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(s) => map.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|e| sub_map(e, map)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|e| sub_map(e, map)).collect()),
        Expr::Pow(b, e) => Expr::pow(sub_map(b, map), sub_map(e, map)),
        Expr::Func(k, args) => Expr::func(*k, args.iter().map(|a| sub_map(a, map)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, sub_map(l, map), sub_map(r, map)),
        other => other.clone(),
    }
}

fn is_uniquely_linear(eq: &Expr, var: &SymbolId) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return false;
    };
    let mut coeff = Vec::new();
    if !collect_coeff(l, var, 1, &mut coeff) || !collect_coeff(r, var, -1, &mut coeff) {
        return false;
    }
    if coeff.is_empty() {
        return false;
    }
    let c_expr = if coeff.len() == 1 {
        coeff.remove(0)
    } else {
        Expr::add(coeff)
    };
    !super::trans_const_eq_holds(&c_expr, &Expr::int(0))
}

fn collect_coeff(expr: &Expr, var: &SymbolId, sign: i64, out: &mut Vec<Expr>) -> bool {
    if !expr.free_symbols().contains(var) {
        return true;
    }
    match expr {
        Expr::Symbol(s) if s == var => {
            out.push(Expr::int(sign));
            true
        }
        Expr::Add(xs) => xs.iter().all(|x| collect_coeff(x, var, sign, out)),
        Expr::Mul(xs) => {
            let mut seen = false;
            let mut others = Vec::new();
            for x in xs {
                if matches!(x, Expr::Symbol(s) if s == var) {
                    if seen {
                        return false;
                    }
                    seen = true;
                } else if !x.free_symbols().contains(var) {
                    others.push(x.clone());
                } else {
                    return false;
                }
            }
            if !seen {
                return false;
            }
            let prod = match others.len() {
                0 => Expr::int(sign),
                1 if sign == 1 => others.remove(0),
                _ => {
                    if sign == -1 {
                        others.push(Expr::int(-1));
                    }
                    Expr::mul(others)
                }
            };
            out.push(prod);
            true
        }
        _ => false,
    }
}

/// Independent TCB verifier for parametric Vieta 2x2 symmetric systems
/// `{x + y = S(p), x*y = P(p)}`.
pub(super) fn check_vieta_sym_2x2(ctx: &VerificationContext<'_>, eqs: &[Expr]) -> Option<()> {
    if eqs.len() != 2 || ctx.target_vars.len() != 2 {
        return None;
    }
    let (x, y) = (&ctx.target_vars[0], &ctx.target_vars[1]);
    let (s_poly, p_poly) = match (
        parse_sym_target_tcb(&eqs[0], x, y, true),
        parse_sym_target_tcb(&eqs[1], x, y, false),
    ) {
        (Some(s), Some(p)) => (s, p),
        _ => (
            parse_sym_target_tcb(&eqs[1], x, y, true)?,
            parse_sym_target_tcb(&eqs[0], x, y, false)?,
        ),
    };
    let Some(Answer::SolutionTuples {
        vars,
        tuples,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return None;
    };
    if vars != ctx.target_vars || !(1..=2).contains(&tuples.len()) {
        return None;
    }
    let (u, v) = (tuples[0].get(x)?, tuples[0].get(y)?);
    let order_ok = if tuples.len() == 1 {
        super::eval::eval_diff_is_zero(u, v)
    } else {
        let (u2, v2) = (tuples[1].get(x)?, tuples[1].get(y)?);
        super::eval::eval_diff_is_zero(u, v2) && super::eval::eval_diff_is_zero(v, u2)
    };
    if !order_ok {
        return None;
    }
    let sum_uv = Expr::add(vec![u.clone(), v.clone()]);
    let prod_uv = Expr::mul(vec![u.clone(), v.clone()]);
    (super::eval::eval_diff_is_zero(&sum_uv, &s_poly.to_expr())
        && super::eval::eval_diff_is_zero(&prod_uv, &p_poly.to_expr()))
    .then_some(())
}

fn parse_sym_target_tcb(
    eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    is_sum: bool,
) -> Option<crate::poly::MultiPoly> {
    use crate::num::Rat;
    use crate::poly::MultiPoly;
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let poly = MultiPoly::from_expr(&Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]))
    .ok()??;
    let (px, py) = (MultiPoly::var(x.clone()), MultiPoly::var(y.clone()));
    let target = if is_sum {
        px.checked_add(&py).ok()?
    } else {
        px.checked_mul(&py).ok()?
    };
    for sign in [Rat::one(), Rat::from_i64(-1)] {
        let rem = poly.checked_sub(&target.checked_scale(&sign).ok()?).ok()?;
        if rem
            .terms()
            .keys()
            .all(|m| !m.contains_key(x) && !m.contains_key(y))
        {
            return rem.checked_scale(&sign.neg_val()).ok();
        }
    }
    None
}
