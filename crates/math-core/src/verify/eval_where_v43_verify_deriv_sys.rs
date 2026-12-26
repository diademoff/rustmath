//! Independent TCB verification for post-expansion 2x2 constant-coefficient
//! linear systems and triangular systems (with exact `SolutionTuples` completeness).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, MathConst, RelOp, Step, SymbolId,
    VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::MultiPoly;
use crate::poly::rational::extract_multivar_rational;

use super::super::super::obligations::VerificationContext;
use super::super::super::{domain_check, domain_check_const, exact_eval};
use super::super::{eval_const_tcb, rat_to_expr_tcb, sub_map_tcb, val_equiv_tcb};
use super::expected_expanded_problem;

/// Verifies `Answer::SolutionTuples` on an expanded derivative `Expr::System`.
pub(super) fn check_post_deriv_system(
    ctx: &VerificationContext<'_>,
    _step: &Step,
) -> Result<Confidence, VerifyFailure> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    let Some(Answer::SolutionTuples {
        vars,
        tuples,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    };
    let Some(Expr::System(exp_eqs)) = expected_expanded_problem(ctx.original_problem) else {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    };
    if vars != ctx.target_vars || tuples.is_empty() || !all_tuples_satisfy(&exp_eqs, vars, tuples) {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    if verify_const_linear_2x2_unique(&exp_eqs, vars, tuples.len())
        || verify_triangular_complete(&exp_eqs, vars, tuples)
    {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NonlinearTupleMismatch)
    }
}

fn all_tuples_satisfy(
    eqs: &[Expr],
    vars: &[SymbolId],
    tuples: &[BTreeMap<SymbolId, Expr>],
) -> bool {
    for tuple in tuples {
        if tuple.len() != vars.len()
            || !vars.iter().all(|v| tuple.contains_key(v))
            || tuple.values().any(|v| !v.free_symbols().is_empty())
        {
            return false;
        }
        for eq in eqs {
            let Expr::Rel(RelOp::Eq, l, r) = eq else {
                return false;
            };
            let sl = eval_const_tcb(&sub_map_tcb(l, tuple));
            let sr = eval_const_tcb(&sub_map_tcb(r, tuple));
            if domain_check_const::reject_unsatisfiable_const(&sl, BaseSet::Real).is_err()
                || domain_check_const::reject_unsatisfiable_const(&sr, BaseSet::Real).is_err()
                || !val_equiv_tcb(&sl, &sr)
            {
                return false;
            }
        }
    }
    true
}

fn verify_const_linear_2x2_unique(eqs: &[Expr], vars: &[SymbolId], tuple_count: usize) -> bool {
    if eqs.len() != 2 || vars.len() != 2 || tuple_count != 1 {
        return false;
    }
    let (v0, v1) = (&vars[0], &vars[1]);
    let (Some((a1, b1)), Some((a2, b2))) = (
        extract_2var_coeffs(&eqs[0], v0, v1),
        extract_2var_coeffs(&eqs[1], v0, v1),
    ) else {
        return false;
    };
    let det = Expr::add(vec![
        Expr::mul(vec![a1, b2]),
        Expr::mul(vec![Expr::int(-1), a2, b1]),
    ]);
    is_const_nonzero_tcb(&det)
}

fn extract_2var_coeffs(eq: &Expr, v0: &SymbolId, v1: &SymbolId) -> Option<(Expr, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let (mut a0, mut a1) = (Vec::new(), Vec::new());
    collect_linear_terms(&diff, v0, v1, &Expr::int(1), &mut a0, &mut a1, 0)?;
    Some((sum_or_zero(a0), sum_or_zero(a1)))
}

fn collect_linear_terms(
    expr: &Expr,
    v0: &SymbolId,
    v1: &SymbolId,
    scale: &Expr,
    a0: &mut Vec<Expr>,
    a1: &mut Vec<Expr>,
    depth: usize,
) -> Option<()> {
    if depth > 32 {
        return None;
    }
    let syms = expr.free_symbols();
    if syms.is_empty() {
        return Some(());
    }
    match expr {
        Expr::Symbol(s) if s == v0 => {
            a0.push(scale.clone());
            Some(())
        }
        Expr::Symbol(s) if s == v1 => {
            a1.push(scale.clone());
            Some(())
        }
        Expr::Add(xs) => {
            for x in xs {
                collect_linear_terms(x, v0, v1, scale, a0, a1, depth + 1)?;
            }
            Some(())
        }
        Expr::Mul(xs) => {
            let mut var_idx = None;
            let mut const_factors = vec![scale.clone()];
            for (i, x) in xs.iter().enumerate() {
                if x.free_symbols().is_empty() {
                    const_factors.push(x.clone());
                } else if var_idx.replace(i).is_some() {
                    return None;
                }
            }
            let idx = var_idx?;
            let next_scale = Expr::mul(const_factors);
            collect_linear_terms(&xs[idx], v0, v1, &next_scale, a0, a1, depth + 1)
        }
        _ => None,
    }
}

fn is_const_nonzero_tcb(expr: &Expr) -> bool {
    let red = eval_const_tcb(expr);
    if !red.free_symbols().is_empty() {
        return false;
    }
    if let Some(s) = exact_eval::constant_expr_value(&red) {
        return !s.is_zero();
    }
    if let Some(pi_r) = super::super::pi_multiple_rat_tcb(&red) {
        return !pi_r.is_zero();
    }
    matches!(red, Expr::Const(MathConst::Pi | MathConst::E))
}

fn verify_triangular_complete(
    eqs: &[Expr],
    vars: &[SymbolId],
    claimed: &[BTreeMap<SymbolId, Expr>],
) -> bool {
    if eqs.len() != vars.len() || !(2..=5).contains(&eqs.len()) {
        return false;
    }
    let mut expected = vec![BTreeMap::new()];
    let mut used = vec![false; eqs.len()];
    for _ in 0..eqs.len() {
        let Some((idx, var)) = pick_univar_tcb(eqs, &used, &expected[0]) else {
            return false;
        };
        used[idx] = true;
        let mut next = Vec::new();
        for env in &expected {
            let sub_eq = sub_map_tcb(&eqs[idx], env);
            let Some(roots) = solve_univar_tcb(&sub_eq, &var) else {
                return false;
            };
            for r in roots {
                let mut m = env.clone();
                m.insert(var.clone(), r);
                next.push(m);
            }
            if next.len() > 16 {
                return false;
            }
        }
        expected = next;
        if expected.is_empty() {
            return false;
        }
    }
    tuples_bijective(&expected, claimed, vars)
}

fn pick_univar_tcb(
    eqs: &[Expr],
    used: &[bool],
    env: &BTreeMap<SymbolId, Expr>,
) -> Option<(usize, SymbolId)> {
    for (idx, eq) in eqs.iter().enumerate() {
        if used[idx] {
            continue;
        }
        let rem: BTreeSet<SymbolId> = eq
            .free_symbols()
            .into_iter()
            .filter(|s| !env.contains_key(s))
            .collect();
        if rem.len() == 1 {
            return Some((idx, rem.into_iter().next()?));
        }
    }
    None
}

fn solve_univar_tcb(eq: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let nl = eval_const_tcb(l);
    let nr = eval_const_tcb(r);
    let diff = Expr::add(vec![nl, Expr::mul(vec![Expr::int(-1), nr])]);
    let (num, den) = extract_multivar_rational(&diff).ok()??;
    let deg = num.degree_in(var);
    if deg == 0 || deg > 2 {
        return None;
    }
    let coeffs = num.coeffs_in(var);
    let c0 = poly_rat_tcb(coeffs.get(&0))?;
    let c1 = poly_rat_tcb(coeffs.get(&1))?;
    let cands = if deg == 1 {
        vec![rat_to_expr_tcb(&c0.neg_val().checked_div(&c1).ok()?)]
    } else {
        let c2 = poly_rat_tcb(coeffs.get(&2))?;
        quad_roots_tcb(&c2, &c1, &c0)?
    };
    let mut kept = Vec::new();
    for cand in cands {
        let den_at = eval_const_tcb(&domain_check::substitute_expr(&den.to_expr(), var, &cand));
        if is_const_nonzero_tcb(&den_at) {
            kept.push(cand);
        }
    }
    Some(kept)
}

fn quad_roots_tcb(a: &Rat, b: &Rat, c: &Rat) -> Option<Vec<Expr>> {
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&a.checked_mul(c).ok()?.checked_mul(&Rat::from_i64(4)).ok()?)
        .ok()?;
    if disc.is_negative() {
        return Some(Vec::new());
    }
    let two_a = QuadSurd::from_rat(&a.checked_mul(&Rat::from_i64(2)).ok()?);
    let neg_b = QuadSurd::from_rat(&b.neg_val());
    let sd = QuadSurd::from_sqrt_rat(&disc).ok()?;
    if sd.is_zero() {
        return Some(vec![neg_b.checked_div(&two_a).ok()?.to_expr()]);
    }
    Some(vec![
        neg_b
            .checked_sub(&sd)
            .ok()?
            .checked_div(&two_a)
            .ok()?
            .to_expr(),
        neg_b
            .checked_add(&sd)
            .ok()?
            .checked_div(&two_a)
            .ok()?
            .to_expr(),
    ])
}

fn tuples_bijective(
    expected: &[BTreeMap<SymbolId, Expr>],
    claimed: &[BTreeMap<SymbolId, Expr>],
    vars: &[SymbolId],
) -> bool {
    let eq_tuple = |a: &BTreeMap<SymbolId, Expr>, b: &BTreeMap<SymbolId, Expr>| {
        vars.iter()
            .all(|v| matches!((a.get(v), b.get(v)), (Some(x), Some(y)) if val_equiv_tcb(x, y)))
    };
    let mut uniq_exp: Vec<&BTreeMap<SymbolId, Expr>> = Vec::new();
    for t in expected {
        if !uniq_exp.iter().any(|p| eq_tuple(p, t)) {
            uniq_exp.push(t);
        }
    }
    uniq_exp.len() == claimed.len()
        && uniq_exp
            .iter()
            .all(|e| claimed.iter().any(|c| eq_tuple(e, c)))
        && claimed
            .iter()
            .all(|c| uniq_exp.iter().any(|e| eq_tuple(e, c)))
}

fn poly_rat_tcb(p: Option<&MultiPoly>) -> Option<Rat> {
    match p {
        None => Some(Rat::zero()),
        Some(poly) if poly.is_zero() => Some(Rat::zero()),
        Some(poly) => poly.as_constant().cloned(),
    }
}

fn sum_or_zero(xs: Vec<Expr>) -> Expr {
    if xs.is_empty() {
        Expr::int(0)
    } else {
        Expr::add(xs)
    }
}
