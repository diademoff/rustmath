//! Independent TCB verifiers for symmetric/cyclic pairwise-difference
//! polynomial systems and cyclic monotone cubic systems (`sys_v43_sym_diff`,
//! `sys_v43_sym_cyclic_cubic`).
#![forbid(unsafe_code)]

use crate::ast::{
    CaseItem, Confidence, Expr, RelOp, Step, StepDetail, SubProof, SubProofRole, SymbolId,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::exact_eval;
use super::super::obligations::VerificationContext;
use super::eval_v::{Tuple, diff_expr, rat_expr, real_vars_tcb, sub_map, sub_one, tuple_valid};
use super::match_v::{
    eq_rows_equiv, extract_answer_tuples, simplify_const_trans, verify_expected_tuples,
};

/// Verifies `sys_v43_sym_diff`: exact polynomial divisibility certifies that
/// `P_i - P_j = 0 => union(F_k = 0)` without importing any polynomial factorizer.
pub(super) fn verify_sym_diff(ctx: &VerificationContext<'_>, step: &Step, items: &[Expr]) -> bool {
    let vars = real_vars_tcb(items);
    if !(2..=3).contains(&vars.len())
        || items.len() != vars.len()
        || ctx.target_vars != vars.as_slice()
    {
        return false;
    }
    let Some((polys, diff, drop_idx)) = extract_sym_diff_poly(items, &step.args) else {
        return false;
    };
    let Some(StepDetail::CaseSplit {
        items: branches, ..
    }) = &step.detail
    else {
        return false;
    };
    let Some(parsed) = parse_factor_branches(branches) else {
        return false;
    };
    if !diff_divides_into_factors(&diff, &parsed) {
        return false;
    }
    let mut expected = Vec::new();
    for (fp, subproof) in &parsed {
        let Some(ts) = verify_one_diff_branch(
            ctx.original_problem,
            items,
            &polys,
            &vars,
            fp,
            drop_idx,
            subproof,
        ) else {
            return false;
        };
        expected.extend(ts);
    }
    verify_expected_tuples(ctx, &vars, expected)
}

fn extract_sym_diff_poly(
    items: &[Expr],
    args: &[Expr],
) -> Option<(Vec<MultiPoly>, MultiPoly, usize)> {
    if args.len() != 2 {
        return None;
    }
    let (i, j) = (
        arg_idx(&args[0], items.len())?,
        arg_idx(&args[1], items.len())?,
    );
    if i == j {
        return None;
    }
    let polys = items
        .iter()
        .map(eq_to_multipoly_tcb)
        .collect::<Option<Vec<_>>>()?;
    let diff = polys[i].checked_sub(&polys[j]).ok()?;
    (!diff.is_zero()).then_some((polys, diff, j))
}

fn parse_factor_branches(branches: &[CaseItem]) -> Option<Vec<(MultiPoly, &SubProof)>> {
    if !(2..=4).contains(&branches.len()) {
        return None;
    }
    let mut out = Vec::with_capacity(branches.len());
    for item in branches {
        let CaseItem::Branch {
            guard: Some(guard),
            subproof,
        } = item
        else {
            return None;
        };
        if subproof.role != SubProofRole::SystemEliminated
            || subproof.confidence != Confidence::Proved
        {
            return None;
        }
        let fp = eq_to_multipoly_tcb(guard)?;
        if fp.as_constant().is_some() {
            return None;
        }
        out.push((fp, subproof.as_ref()));
    }
    Some(out)
}

fn diff_divides_into_factors(diff: &MultiPoly, parsed: &[(MultiPoly, &SubProof)]) -> bool {
    let mut rem = diff.clone();
    for (fp, _) in parsed {
        let mut divided = false;
        while let Ok(Some(q)) = rem.exact_div_by(fp) {
            rem = q;
            divided = true;
        }
        if !divided {
            return false;
        }
    }
    rem.as_constant().is_some()
}

fn verify_one_diff_branch(
    problem: &Expr,
    items: &[Expr],
    polys: &[MultiPoly],
    vars: &[SymbolId],
    factor: &MultiPoly,
    drop_idx: usize,
    subproof: &SubProof,
) -> Option<Vec<Tuple>> {
    for (elim_var, elim_expr) in all_linear_isolations(factor, vars) {
        let rem_vars: Vec<SymbolId> = vars.iter().filter(|v| *v != &elim_var).cloned().collect();
        let expected_rows: Vec<Expr> = polys
            .iter()
            .enumerate()
            .filter(|(idx, _)| *idx != drop_idx)
            .map(|(_, p)| {
                Expr::rel(
                    RelOp::Eq,
                    sub_one(&p.to_expr(), &elim_var, &elim_expr),
                    Expr::int(0),
                )
            })
            .collect();
        if !sub_problem_matches_eqs(&subproof.problem, &expected_rows) {
            continue;
        }
        let ts = extract_answer_tuples(&subproof.answer, &rem_vars)?;
        let mut kept = Vec::new();
        for mut t in ts {
            let val = simplify_const_trans(&sub_map(&elim_expr, &t), 0);
            t.insert(elim_var.clone(), val);
            if tuple_valid(problem, items, &t) {
                kept.push(t);
            }
        }
        return Some(kept);
    }
    None
}

fn sub_problem_matches_eqs(problem: &Expr, expected: &[Expr]) -> bool {
    if expected.len() == 1 {
        return eq_rows_equiv(&expected[0], problem);
    }
    let Expr::System(rows) = problem else {
        return false;
    };
    rows.len() == expected.len()
        && rows
            .iter()
            .zip(expected.iter())
            .all(|(a, b)| eq_rows_equiv(a, b))
}

/// Verifies `sys_v43_sym_cyclic_cubic`: cyclic `v_{i+1}^3 = 3r*v_i^2 - 3r^2*v_i + r^3` (`r > 0`).
pub(super) fn verify_cyclic_cubic(
    ctx: &VerificationContext<'_>,
    _step: &Step,
    items: &[Expr],
) -> bool {
    let vars = real_vars_tcb(items);
    if items.len() != 3 || vars.len() != 3 || ctx.target_vars != vars.as_slice() {
        return false;
    }
    let Some(polys) = items
        .iter()
        .map(eq_to_multipoly_tcb)
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    for order in [
        [&vars[0], &vars[1], &vars[2]],
        [&vars[0], &vars[2], &vars[1]],
    ] {
        let Some(p_uni) = match_cyclic_cubic_tcb(&polys, order) else {
            continue;
        };
        let Some(r) = match_pos_shifted_cube(&p_uni) else {
            continue;
        };
        let tuple: Tuple = vars.iter().map(|v| (v.clone(), rat_expr(&r))).collect();
        if tuple_valid(ctx.original_problem, items, &tuple) {
            return verify_expected_tuples(ctx, &vars, vec![tuple]);
        }
    }
    false
}

fn match_cyclic_cubic_tcb(polys: &[MultiPoly], order: [&SymbolId; 3]) -> Option<UniPoly> {
    let mut matched: Option<UniPoly> = None;
    for k in 0..3 {
        let found = polys
            .iter()
            .find_map(|p| extract_cube_eq_tcb(p, order[(k + 1) % 3], order[k]))?;
        match &matched {
            None => matched = Some(found),
            Some(prev) if *prev != found => return None,
            _ => {}
        }
    }
    matched
}

fn extract_cube_eq_tcb(poly: &MultiPoly, lhs_v: &SymbolId, rhs_v: &SymbolId) -> Option<UniPoly> {
    let cs = poly.coeffs_in(lhs_v);
    let c3 = cs.get(&3)?.as_constant()?.clone();
    if c3.is_zero() || cs.keys().any(|&d| d != 0 && d != 3) {
        return None;
    }
    let rhs = cs
        .get(&0)?
        .checked_scale(&c3.checked_recip().ok()?.neg_val())
        .ok()?;
    UniPoly::from_expr(&rhs.to_expr(), rhs_v)
        .ok()?
        .filter(|u| u.degree() == Some(2))
}

fn match_pos_shifted_cube(p: &UniPoly) -> Option<Rat> {
    let (a, b, c) = (p.coeff(2), p.coeff(1), p.coeff(0));
    if !a.is_positive() {
        return None;
    }
    let four_ac = Rat::from_i64(4)
        .checked_mul(&a)
        .ok()?
        .checked_mul(&c)
        .ok()?;
    if !b
        .checked_mul(&b)
        .ok()?
        .checked_sub(&four_ac)
        .ok()?
        .is_negative()
    {
        return None;
    }
    let r = a.checked_div(&Rat::from_i64(3)).ok()?;
    let eb = r
        .checked_mul(&r)
        .ok()?
        .checked_mul(&Rat::from_i64(-3))
        .ok()?;
    let ec = r.checked_pow(3).ok()?;
    (b == eb && c == ec).then_some(r)
}

pub(super) fn all_linear_isolations(poly: &MultiPoly, vars: &[SymbolId]) -> Vec<(SymbolId, Expr)> {
    let mut out = Vec::new();
    for v in vars {
        let cs = poly.coeffs_in(v);
        if cs.keys().any(|&d| d > 1) {
            continue;
        }
        let Some(c1) = cs.get(&1).and_then(MultiPoly::as_constant) else {
            continue;
        };
        if c1.is_zero() {
            continue;
        }
        let c0 = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        if let Ok(scale) = c1.checked_recip().map(|r| r.neg_val())
            && let Ok(rhs) = c0.checked_scale(&scale)
        {
            out.push((v.clone(), rhs.to_expr()));
        }
    }
    out
}

pub(super) fn eq_to_multipoly_tcb(eq: &Expr) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    MultiPoly::from_expr(&diff_expr(l, r)).ok().flatten()
}

fn arg_idx(e: &Expr, len: usize) -> Option<usize> {
    exact_eval::as_int(e)?
        .to_i64()
        .and_then(|v| usize::try_from(v).ok())
        .filter(|&i| i < len)
}
