//! Independent TCB verifiers for power-over-log (`y = f(x)/log_b(x)` into `x^y`)
//! and composite 2-atom transcendental systems (`sys_v43_log_exp_powlog`,
//! `sys_v43_log_exp_composite`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    CaseItem, Confidence, Expr, FuncKind, RelOp, Step, StepDetail, SubProofRole, SymbolId,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{exact_eval, sturm};
use super::eval_v::{
    Tuple, cmp_real_exact, diff_expr, eq_holds, pow_rat_expr_tcb, rat_expr, rat_log_tcb,
    real_vars_tcb, sub_map, sub_one, tuple_valid,
};
use super::log_exp_ext_v::mul_one;
use super::match_v::{
    eq_rows_equiv, extract_answer_tuples, simplify_const_trans, verify_expected_tuples,
};

/// Verifies `sys_v43_log_exp_powlog`: `y = f(x)/log_b(x)` substituted into `x^y`.
pub(super) fn verify_powlog(ctx: &VerificationContext<'_>, step: &Step, items: &[Expr]) -> bool {
    let vars = real_vars_tcb(items);
    let Some(Expr::Symbol(y_var)) = step.args.first() else {
        return false;
    };
    let Some(x_var) = vars.iter().find(|v| *v != y_var) else {
        return false;
    };
    if items.len() != 2 || vars.len() != 2 || ctx.target_vars != vars.as_slice() {
        return false;
    }
    let Some(StepDetail::SubProof(proof)) = &step.detail else {
        return false;
    };
    if proof.role != SubProofRole::SystemEliminated || proof.confidence != Confidence::Proved {
        return false;
    }
    let found = [(0, 1), (1, 0)].into_iter().find_map(|(i, o)| {
        let rhs = var_def_tcb(&items[i], y_var)?;
        let (f, b) = div_by_log_tcb(&rhs, x_var)?;
        let expected_eq = replace_x_pow_y_tcb(&items[o], x_var, y_var, &b, &f);
        eq_rows_equiv(&expected_eq, &proof.problem).then_some(rhs)
    });
    let Some(y_rhs) = found else { return false };
    let Some(x_ts) = extract_answer_tuples(&proof.answer, std::slice::from_ref(x_var)) else {
        return false;
    };
    let mut expected = Vec::new();
    for xt in x_ts {
        let Some(xv) = xt.get(x_var) else { continue };
        let yv = simplify_const_trans(&sub_one(&y_rhs, x_var, xv), 0);
        let xy = BTreeMap::from([(x_var.clone(), xv.clone()), (y_var.clone(), yv)]);
        if tuple_valid(ctx.original_problem, items, &xy) {
            expected.push(xy);
        }
    }
    verify_expected_tuples(ctx, &vars, expected)
}

fn var_def_tcb(eq: &Expr, v: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if **l == Expr::Symbol(v.clone()) && !r.free_symbols().contains(v) {
        return Some(r.as_ref().clone());
    }
    if **r == Expr::Symbol(v.clone()) && !l.free_symbols().contains(v) {
        return Some(l.as_ref().clone());
    }
    None
}

fn div_by_log_tcb(e: &Expr, x: &SymbolId) -> Option<(Expr, Expr)> {
    let Expr::Mul(xs) = e else { return None };
    let (mut base, mut rest) = (None, Vec::new());
    for item in xs {
        if base.is_none()
            && let Expr::Pow(inner, exp) = item
            && eq_holds(exp, &Expr::int(-1))
            && let Expr::Func(FuncKind::Log, a) = inner.as_ref()
            && a.len() == 2
            && a[0] == Expr::Symbol(x.clone())
            && a[1].free_symbols().is_empty()
        {
            base = Some(a[1].clone());
        } else {
            rest.push(item.clone());
        }
    }
    Some((mul_one(rest), base?))
}

fn replace_x_pow_y_tcb(e: &Expr, x: &SymbolId, y: &SymbolId, b: &Expr, f: &Expr) -> Expr {
    if let Expr::Pow(base, exp) = e
        && **base == Expr::Symbol(x.clone())
        && **exp == Expr::Symbol(y.clone())
    {
        return Expr::pow(b.clone(), f.clone());
    }
    match e {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|c| replace_x_pow_y_tcb(c, x, y, b, f))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|c| replace_x_pow_y_tcb(c, x, y, b, f))
                .collect(),
        ),
        Expr::Pow(base, exp) => Expr::pow(
            replace_x_pow_y_tcb(base, x, y, b, f),
            replace_x_pow_y_tcb(exp, x, y, b, f),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            replace_x_pow_y_tcb(l, x, y, b, f),
            replace_x_pow_y_tcb(r, x, y, b, f),
        ),
        _ => e.clone(),
    }
}

/// Verifies `sys_v43_log_exp_composite`: certifies all `(u, v)` roots (2x2 linear or
/// Sturm-certified linear+polynomial) and verifies each inverted inner `SubProof`.
pub(super) fn verify_composite(ctx: &VerificationContext<'_>, step: &Step, items: &[Expr]) -> bool {
    let vars = real_vars_tcb(items);
    if items.len() != 2
        || vars.len() != 2
        || ctx.target_vars != vars.as_slice()
        || step.args.len() != 2
    {
        return false;
    }
    let (a0, a1) = (&step.args[0], &step.args[1]);
    let (u, v) = (SymbolId::new("__tcb_u"), SymbolId::new("__tcb_v"));
    let uv_rows: Vec<Expr> = items
        .iter()
        .map(|r| {
            replace_exact_tcb(
                &replace_exact_tcb(r, a0, &Expr::Symbol(u.clone())),
                a1,
                &Expr::Symbol(v.clone()),
            )
        })
        .collect();
    if uv_rows
        .iter()
        .any(|r| r.free_symbols().iter().any(|s| s != &u && s != &v))
    {
        return false;
    }
    let Some(StepDetail::CaseSplit {
        items: branches, ..
    }) = &step.detail
    else {
        return false;
    };
    let Some(expected) = verify_comp_branches(
        ctx.original_problem,
        items,
        &uv_rows,
        &vars,
        (a0, a1),
        (&u, &v),
        branches,
    ) else {
        return false;
    };
    verify_expected_tuples(ctx, &vars, expected)
}

fn verify_comp_branches(
    problem: &Expr,
    items: &[Expr],
    uv_rows: &[Expr],
    vars: &[SymbolId],
    atoms: (&Expr, &Expr),
    uv: (&SymbolId, &SymbolId),
    branches: &[CaseItem],
) -> Option<Vec<Tuple>> {
    let mut parsed_uv = Vec::with_capacity(branches.len());
    let mut expected = Vec::new();
    for item in branches {
        let CaseItem::Branch {
            guard: Some(Expr::System(gs)),
            subproof,
        } = item
        else {
            return None;
        };
        if gs.len() != 2
            || subproof.role != SubProofRole::SystemEliminated
            || subproof.confidence != Confidence::Proved
        {
            return None;
        }
        let (uval, vval) = (
            extract_atom_rhs(&gs[0], atoms.0)?,
            extract_atom_rhs(&gs[1], atoms.1)?,
        );
        let (eq0, eq1) = (
            invert_trans_tcb(atoms.0, &uval)?,
            invert_trans_tcb(atoms.1, &vval)?,
        );
        let Expr::System(b_rows) = &subproof.problem else {
            return None;
        };
        if b_rows.len() != 2 || !eq_rows_equiv(&b_rows[0], &eq0) || !eq_rows_equiv(&b_rows[1], &eq1)
        {
            return None;
        }
        if parsed_uv
            .iter()
            .any(|(pu, pv)| eq_holds(pu, &uval) && eq_holds(pv, &vval))
        {
            return None;
        }
        parsed_uv.push((uval, vval));
        for t in extract_answer_tuples(&subproof.answer, vars)? {
            if tuple_valid(problem, items, &t) {
                expected.push(t);
            }
        }
    }
    certify_uv_completeness(uv_rows, atoms, uv, &parsed_uv).then_some(expected)
}

fn certify_uv_completeness(
    uv_rows: &[Expr],
    atoms: (&Expr, &Expr),
    uv: (&SymbolId, &SymbolId),
    pairs: &[(Expr, Expr)],
) -> bool {
    for (uval, vval) in pairs {
        let m = BTreeMap::from([(uv.0.clone(), uval.clone()), (uv.1.clone(), vval.clone())]);
        if !uv_rows.iter().all(|r| {
            matches!(r, Expr::Rel(RelOp::Eq, l, rr) if eq_holds(&sub_map(l, &m), &sub_map(rr, &m)))
        }) {
            return false;
        }
    }
    if let Some((u0, v0)) = solve_2x2_linear_tcb(&uv_rows[0], &uv_rows[1], uv.0, uv.1) {
        return pairs.len() == 1
            && eq_holds(&pairs[0].0, &rat_expr(&u0))
            && eq_holds(&pairs[0].1, &rat_expr(&v0));
    }
    certify_lin_poly_uv(uv_rows, atoms, uv, pairs.len())
}

fn certify_lin_poly_uv(
    uv_rows: &[Expr],
    atoms: (&Expr, &Expr),
    uv: (&SymbolId, &SymbolId),
    branch_count: usize,
) -> bool {
    for (li, qi) in [(0, 1), (1, 0)] {
        let Some((a, b, c)) = lin_row_tcb(&uv_rows[li], uv.0, uv.1) else {
            continue;
        };
        let Expr::Rel(RelOp::Eq, ql, qr) = &uv_rows[qi] else {
            continue;
        };
        let qd = diff_expr(ql, qr);
        for (elim, keep, ce, ck, keep_atom, elim_atom) in [
            (uv.1, uv.0, &b, &a, atoms.0, atoms.1),
            (uv.0, uv.1, &a, &b, atoms.1, atoms.0),
        ] {
            if ce.is_zero() {
                continue;
            }
            let Ok(inv) = ce.checked_recip() else {
                continue;
            };
            let Ok(k_coef) = ck.neg_val().checked_mul(&inv) else {
                continue;
            };
            let Ok(c_term) = c.checked_mul(&inv) else {
                continue;
            };
            let repl = Expr::add(vec![
                Expr::mul(vec![rat_expr(&k_coef), Expr::Symbol(keep.clone())]),
                rat_expr(&c_term),
            ]);
            let Ok(Some(uni)) = UniPoly::from_expr(&sub_one(&qd, elim, &repl), keep) else {
                continue;
            };
            if !uni.degree().is_some_and(|d| d >= 1) {
                continue;
            }
            if sturm::real_root_count(&uni).is_ok_and(|n| n == branch_count) {
                return true;
            }
            if matches!(keep_atom, Expr::Pow(_, _))
                && matches!(elim_atom, Expr::Func(FuncKind::Log | FuncKind::Log10, _))
                && sturm::real_root_count_above(&uni, &Rat::zero()).is_ok_and(|n| n == branch_count)
            {
                return true;
            }
        }
    }
    false
}

fn extract_atom_rhs(eq: &Expr, atom: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    (**l == *atom && r.free_symbols().is_empty()).then(|| r.as_ref().clone())
}

fn solve_2x2_linear_tcb(r0: &Expr, r1: &Expr, u: &SymbolId, v: &SymbolId) -> Option<(Rat, Rat)> {
    let (a1, b1, c1) = lin_row_tcb(r0, u, v)?;
    let (a2, b2, c2) = lin_row_tcb(r1, u, v)?;
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let du = c1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&c2.checked_mul(&b1).ok()?)
        .ok()?;
    let dv = a1
        .checked_mul(&c2)
        .ok()?
        .checked_sub(&a2.checked_mul(&c1).ok()?)
        .ok()?;
    Some((du.checked_div(&det).ok()?, dv.checked_div(&det).ok()?))
}

fn lin_row_tcb(eq: &Expr, u: &SymbolId, v: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let p = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    let (mut a, mut b, mut c) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (mono, coeff) in p.terms() {
        match mono.values().copied().sum::<u32>() {
            0 => c = c.checked_add(coeff).ok()?,
            1 if mono.get(u) == Some(&1) => a = a.checked_add(coeff).ok()?,
            1 if mono.get(v) == Some(&1) => b = b.checked_add(coeff).ok()?,
            _ => return None,
        }
    }
    Some((a, b, c.neg_val()))
}

fn invert_trans_tcb(atom: &Expr, val: &Expr) -> Option<Expr> {
    match atom {
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => {
            let rhs = pow_rat_expr_tcb(
                &exact_eval::constant_rational(&xs[1])?,
                &exact_eval::constant_rational(val)?,
            )?;
            Some(Expr::rel(RelOp::Eq, xs[0].clone(), rhs))
        }
        Expr::Func(FuncKind::Log10, xs) if xs.len() == 1 => {
            let rhs = pow_rat_expr_tcb(&Rat::from_i64(10), &exact_eval::constant_rational(val)?)?;
            Some(Expr::rel(RelOp::Eq, xs[0].clone(), rhs))
        }
        Expr::Pow(b, exp) if b.free_symbols().is_empty() => {
            if cmp_real_exact(val, &Expr::int(0)) != Some(Ordering::Greater) {
                return None;
            }
            let br = exact_eval::constant_rational(b)?;
            let rhs = exact_eval::constant_rational(val)
                .and_then(|vr| rat_log_tcb(&vr, &br))
                .map(|r| rat_expr(&r))
                .unwrap_or_else(|| Expr::log(val.clone(), rat_expr(&br)));
            Some(Expr::rel(RelOp::Eq, exp.as_ref().clone(), rhs))
        }
        _ => None,
    }
}

fn replace_exact_tcb(e: &Expr, target: &Expr, repl: &Expr) -> Expr {
    if e == target {
        return repl.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|c| replace_exact_tcb(c, target, repl))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|c| replace_exact_tcb(c, target, repl))
                .collect(),
        ),
        Expr::Pow(b, ex) => Expr::pow(
            replace_exact_tcb(b, target, repl),
            replace_exact_tcb(ex, target, repl),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|c| replace_exact_tcb(c, target, repl))
                .collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            replace_exact_tcb(l, target, repl),
            replace_exact_tcb(r, target, repl),
        ),
        _ => e.clone(),
    }
}
