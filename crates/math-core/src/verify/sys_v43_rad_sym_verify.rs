//! Independent TCB verifiers for univariate radical substitution, isolated
//! radical raising, and product-with-radical branching (`sys_v43_rad_univar`,
//! `sys_v43_rad_iso`, `sys_v43_rad_product`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    CaseItem, Confidence, Expr, FuncKind, RelOp, Step, StepDetail, SubProof, SubProofRole, SymbolId,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{exact_eval, sturm};
use super::eval_v::{Tuple, diff_expr, eq_holds, rat_expr, real_vars_tcb, tuple_valid};
use super::match_v::{eq_rows_equiv, extract_answer_tuples, verify_expected_tuples};

/// Verifies `sys_v43_rad_univar`: Sturm-certified non-negative roots of `P(u^2, u) = 0`.
pub(super) fn verify_rad_univar(
    ctx: &VerificationContext<'_>,
    step: &Step,
    items: &[Expr],
) -> bool {
    let vars = real_vars_tcb(items);
    if items.len() != 2
        || vars.len() != 2
        || ctx.target_vars != vars.as_slice()
        || step.args.len() != 2
    {
        return false;
    }
    let Some(rad_idx) = exact_eval::as_int(&step.args[0])
        .and_then(|v| v.to_i64())
        .and_then(|i| usize::try_from(i).ok())
        .filter(|&i| i < 2)
    else {
        return false;
    };
    let radicand = &step.args[1];
    let u = SymbolId::new("__tcb_urad");
    let Some(poly) = rewrite_row_in_u_tcb(&items[rad_idx], radicand, &u) else {
        return false;
    };
    let Ok(mut nonneg_count) = sturm::real_root_count_above(&poly, &Rat::zero()) else {
        return false;
    };
    if poly.eval_rat(&Rat::zero()).is_ok_and(|v| v.is_zero()) {
        nonneg_count += 1;
    }
    let proofs = collect_branch_subproofs(&step.detail);
    if proofs.len() != nonneg_count {
        return false;
    }
    let Some(expected) = check_rad_univar_proofs(
        ctx.original_problem,
        items,
        &items[1 - rad_idx],
        &vars,
        radicand,
        &poly,
        &proofs,
    ) else {
        return false;
    };
    verify_expected_tuples(ctx, &vars, expected)
}

fn collect_branch_subproofs(detail: &Option<StepDetail>) -> Vec<&SubProof> {
    match detail {
        Some(StepDetail::SubProof(p)) => vec![p.as_ref()],
        Some(StepDetail::CaseSplit { items, .. }) => items
            .iter()
            .filter_map(|it| match it {
                CaseItem::Branch { subproof, .. } => Some(subproof.as_ref()),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn check_rad_univar_proofs(
    problem: &Expr,
    items: &[Expr],
    other: &Expr,
    vars: &[SymbolId],
    radicand: &Expr,
    poly: &UniPoly,
    proofs: &[&SubProof],
) -> Option<Vec<Tuple>> {
    let (mut seen_u, mut out) = (Vec::new(), Vec::new());
    for proof in proofs {
        if proof.role != SubProofRole::SystemEliminated || proof.confidence != Confidence::Proved {
            return None;
        }
        let Expr::System(b_rows) = &proof.problem else {
            return None;
        };
        if b_rows.len() != 2 || !eq_rows_equiv(&b_rows[1], other) {
            return None;
        }
        let u_sq = extract_radicand_eq_rhs(&b_rows[0], radicand)?;
        let u_val = exact_eval::constant_expr_value(&Expr::func(FuncKind::Sqrt, vec![u_sq]))?;
        if u_val.sign_real().ok()? == Ordering::Less
            || seen_u.contains(&u_val)
            || !poly.eval_surd(&u_val).ok()?.is_zero()
        {
            return None;
        }
        seen_u.push(u_val);
        for tup in extract_answer_tuples(&proof.answer, vars)? {
            if tuple_valid(problem, items, &tup) {
                out.push(tup);
            }
        }
    }
    Some(out)
}

fn extract_radicand_eq_rhs(eq: &Expr, radicand: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if **l == *radicand && r.free_symbols().is_empty() {
        return Some(r.as_ref().clone());
    }
    if **r == *radicand && l.free_symbols().is_empty() {
        return Some(l.as_ref().clone());
    }
    None
}

fn rewrite_row_in_u_tcb(row: &Expr, radicand: &Expr, u: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let sqrt_node = Expr::func(FuncKind::Sqrt, vec![radicand.clone()]);
    let s1 = replace_node_tcb(&diff_expr(l, r), &sqrt_node, &Expr::Symbol(u.clone()));
    let r_poly = MultiPoly::from_expr(radicand).ok()??;
    let e_poly = MultiPoly::from_expr(&s1).ok()??;
    let (mut rem_terms, mut u_terms) = (BTreeMap::new(), Vec::new());
    for (mono, coeff) in e_poly.terms() {
        if mono.contains_key(u) {
            if mono.len() != 1 {
                return None;
            }
            u_terms.push(Expr::mul(vec![
                rat_expr(coeff),
                Expr::pow(Expr::Symbol(u.clone()), Expr::int(i64::from(*mono.get(u)?))),
            ]));
        } else {
            rem_terms.insert(mono.clone(), coeff.clone());
        }
    }
    let rem = MultiPoly::from_terms(rem_terms).ok()?;
    let (scale, shift) = poly_affine_tcb(&rem, &r_poly)?;
    u_terms.push(Expr::mul(vec![
        rat_expr(&scale),
        Expr::pow(Expr::Symbol(u.clone()), Expr::int(2)),
    ]));
    if !shift.is_zero() {
        u_terms.push(rat_expr(&shift));
    }
    UniPoly::from_expr(&Expr::add(u_terms), u)
        .ok()?
        .filter(|p| p.degree().is_some_and(|d| d >= 1))
}

pub(super) fn poly_affine_tcb(target: &MultiPoly, base: &MultiPoly) -> Option<(Rat, Rat)> {
    let tc = target
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    let bc = base
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    let t_lin = target.checked_sub(&MultiPoly::constant(tc.clone())).ok()?;
    let b_lin = base.checked_sub(&MultiPoly::constant(bc.clone())).ok()?;
    let (m0, bc0) = b_lin.terms().iter().next()?;
    let scale = t_lin.terms().get(m0)?.checked_div(bc0).ok()?;
    if b_lin.checked_scale(&scale).ok()? != t_lin {
        return None;
    }
    let offset = tc.checked_sub(&scale.checked_mul(&bc).ok()?).ok()?;
    Some((scale, offset))
}

/// Verifies `sys_v43_rad_iso`: squaring/cubing isolated radical rows implies `SubProof`.
pub(super) fn verify_rad_iso(ctx: &VerificationContext<'_>, step: &Step, items: &[Expr]) -> bool {
    let vars = real_vars_tcb(items);
    if items.len() != 2 || vars.len() != 2 || ctx.target_vars != vars.as_slice() {
        return false;
    }
    let Some(StepDetail::SubProof(proof)) = &step.detail else {
        return false;
    };
    let Expr::System(alg_rows) = &proof.problem else {
        return false;
    };
    if alg_rows.len() != 2
        || proof.role != SubProofRole::SystemEliminated
        || proof.confidence != Confidence::Proved
    {
        return false;
    }
    for (orig, alg) in items.iter().zip(alg_rows.iter()) {
        let ok = eq_rows_equiv(orig, alg)
            || raised_radical_tcb(orig).is_some_and(|sq| eq_rows_equiv(&sq, alg));
        if !ok {
            return false;
        }
    }
    let Some(raw) = extract_answer_tuples(&proof.answer, &vars) else {
        return false;
    };
    let expected: Vec<Tuple> = raw
        .into_iter()
        .filter(|t| tuple_valid(ctx.original_problem, items, t))
        .collect();
    verify_expected_tuples(ctx, &vars, expected)
}

fn raised_radical_tcb(row: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    for (a, b) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        if let Expr::Func(FuncKind::Sqrt, xs) = a
            && xs.len() == 1
        {
            return Some(Expr::rel(
                RelOp::Eq,
                xs[0].clone(),
                Expr::pow(b.clone(), Expr::int(2)),
            ));
        }
        if let Expr::Func(FuncKind::Root, xs) = a
            && xs.len() == 2
            && let Some(n) = exact_eval::as_int(&xs[0])?
                .to_i64()
                .filter(|&k| (2..=4).contains(&k))
        {
            return Some(Expr::rel(
                RelOp::Eq,
                xs[1].clone(),
                Expr::pow(b.clone(), Expr::int(n)),
            ));
        }
    }
    None
}

/// Verifies `sys_v43_rad_product`: product of branch factors equals original zero-product row.
pub(super) fn verify_rad_product(
    ctx: &VerificationContext<'_>,
    step: &Step,
    items: &[Expr],
) -> bool {
    let vars = real_vars_tcb(items);
    if items.len() != 2 || vars.len() != 2 || ctx.target_vars != vars.as_slice() {
        return false;
    }
    let Some(prod_idx) = step
        .args
        .first()
        .and_then(|e| exact_eval::as_int(e)?.to_i64())
        .and_then(|i| usize::try_from(i).ok())
        .filter(|&i| i < 2)
    else {
        return false;
    };
    let Some(factors) = extract_zero_factors_tcb(&items[prod_idx]) else {
        return false;
    };
    let Some(StepDetail::CaseSplit {
        items: branches, ..
    }) = &step.detail
    else {
        return false;
    };
    if branches.len() != factors.len() {
        return false;
    }
    let other = &items[1 - prod_idx];
    let mut expected = Vec::new();
    for (f, b_item) in factors.iter().zip(branches.iter()) {
        let Some(ts) = check_product_branch(ctx.original_problem, items, &vars, f, other, b_item)
        else {
            return false;
        };
        expected.extend(ts);
    }
    verify_expected_tuples(ctx, &vars, expected)
}

fn check_product_branch(
    problem: &Expr,
    items: &[Expr],
    vars: &[SymbolId],
    factor: &Expr,
    other: &Expr,
    b_item: &CaseItem,
) -> Option<Vec<Tuple>> {
    let CaseItem::Branch { subproof, .. } = b_item else {
        return None;
    };
    let Expr::System(b_rows) = &subproof.problem else {
        return None;
    };
    let want = Expr::rel(RelOp::Eq, unwrap_factor_tcb(factor), Expr::int(0));
    if subproof.role != SubProofRole::SystemEliminated
        || subproof.confidence != Confidence::Proved
        || b_rows.len() != 2
        || !eq_rows_equiv(&b_rows[0], &want)
        || !eq_rows_equiv(&b_rows[1], other)
    {
        return None;
    }
    let ts = extract_answer_tuples(&subproof.answer, vars)?;
    Some(
        ts.into_iter()
            .filter(|t| tuple_valid(problem, items, t))
            .collect(),
    )
}

fn extract_zero_factors_tcb(eq: &Expr) -> Option<Vec<Expr>> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let side = if eq_holds(r, &Expr::int(0)) {
        l.as_ref()
    } else if eq_holds(l, &Expr::int(0)) {
        r.as_ref()
    } else {
        return None;
    };
    let Expr::Mul(xs) = side else { return None };
    let syms: Vec<Expr> = xs
        .iter()
        .filter(|x| !x.free_symbols().is_empty())
        .cloned()
        .collect();
    (syms.len() >= 2).then_some(syms)
}

fn unwrap_factor_tcb(f: &Expr) -> Expr {
    match f {
        Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 => xs[0].clone(),
        Expr::Pow(b, ex) if exact_eval::constant_rational(ex).is_some_and(|r| r.is_positive()) => {
            b.as_ref().clone()
        }
        _ => f.clone(),
    }
}

fn replace_node_tcb(e: &Expr, target: &Expr, repl: &Expr) -> Expr {
    if e == target {
        return repl.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|c| replace_node_tcb(c, target, repl))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|c| replace_node_tcb(c, target, repl))
                .collect(),
        ),
        Expr::Pow(b, ex) => Expr::pow(
            replace_node_tcb(b, target, repl),
            replace_node_tcb(ex, target, repl),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|c| replace_node_tcb(c, target, repl))
                .collect(),
        ),
        _ => e.clone(),
    }
}
