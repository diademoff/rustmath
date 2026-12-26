//! Mixed log-algebraic row elimination and composite 2-atom transcendental
//! 2x2 system routes for `sys_v43_log_exp`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{
    BranchConnector, CaseItem, CaseSplitKind, Domain, Expr, FuncKind, Opts, RelOp, Solution,
    StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;

use super::eval::{
    exact_cmp_real, expr_from_rat, pow_expr_exact, primitive_base, rat_from_expr, rat_log_exact,
    tuple_satisfies_all,
};
use super::guards::collect_intrinsic_guards;
use super::helpers::{
    Tuple, build_tuple_solution, diff_expr, extract_tuples, gcd_i64, mul_or_one, replace_exact,
    solve_sub_clean, subproof_from,
};
use super::log_exp::has_log_or_var_exp;

/// Attempts mixed log-algebraic elimination, variable-base log, and composite 2-atom routes.
pub(super) fn try_solve_ext(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if let Some(sol) = solve_mixed_log_elim(input, rows, vars, opts)? {
        return Ok(Some(sol));
    }
    if let Some(sol) = super::log_exp_varbase::try_solve_varbase(input, rows, vars, opts)? {
        return Ok(Some(sol));
    }
    solve_composite_2atom(input, rows, vars, opts)
}

/// Route L2: Row-wise log-linear elimination over commensurable constant bases.
fn solve_mixed_log_elim(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    let (mut alg_rows, mut reduced_any) = (Vec::with_capacity(2), false);
    for row in rows {
        if has_log_or_var_exp(row) {
            let Some(alg) = reduce_log_linear_row(row) else {
                return Ok(None);
            };
            alg_rows.push(canon(&alg)?);
            reduced_any = true;
        } else {
            alg_rows.push(row.clone());
        }
    }
    if !reduced_any {
        return Ok(None);
    }
    let Some(sub_sol) = solve_sub_clean(&Expr::system(alg_rows), opts) else {
        return Ok(None);
    };
    let Some(raw) = extract_tuples(&sub_sol.answer, vars) else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    collect_intrinsic_guards(input, &mut domain);
    let kept: Vec<Tuple> = raw
        .into_iter()
        .filter(|t| tuple_satisfies_all(rows, t, &domain))
        .collect();
    let detail = Some(StepDetail::SubProof(Box::new(subproof_from(sub_sol))));
    Ok(Some(build_tuple_solution(
        input,
        vars.to_vec(),
        kept,
        domain,
        "sys_v43_log_exp_elim",
        Vec::new(),
        detail,
    )))
}

fn reduce_log_linear_row(row: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let (mut base, mut const_sum, mut log_terms) = (None, Rat::zero(), Vec::new());
    collect_log_linear(
        &diff_expr(l, r),
        &Rat::one(),
        &mut base,
        &mut const_sum,
        &mut log_terms,
    )?;
    let base = base?;
    let lcm_den = log_terms
        .iter()
        .try_fold(1i64, |acc, (c, _)| lcm_small(acc, c.denom().to_i64()?))?;
    if log_terms.is_empty() || lcm_den > 8 {
        return None;
    }
    build_log_eliminated_eq(&base, &const_sum, lcm_den, log_terms)
}

fn build_log_eliminated_eq(
    base: &Rat,
    const_sum: &Rat,
    lcm_den: i64,
    log_terms: Vec<(Rat, Expr)>,
) -> Option<Expr> {
    let scale = Rat::from_i64(lcm_den);
    let rhs_val = pow_expr_exact(base, &const_sum.neg_val().checked_mul(&scale).ok()?)?;
    let (mut num_f, mut den_f) = (Vec::new(), Vec::new());
    for (c, arg) in log_terms {
        let p = c.checked_mul(&scale).ok()?.numer().to_i64()?;
        if p == 0 || p.abs() > 6 {
            return None;
        }
        let fac = if p.abs() == 1 {
            arg
        } else {
            Expr::pow(arg, Expr::int(p.abs()))
        };
        if p > 0 {
            num_f.push(fac);
        } else {
            den_f.push(fac);
        }
    }
    let lhs = mul_or_one(num_f);
    let rhs = if den_f.is_empty() {
        rhs_val
    } else {
        Expr::mul(vec![rhs_val, mul_or_one(den_f)])
    };
    Some(Expr::rel(RelOp::Eq, lhs, rhs))
}

fn collect_log_linear(
    e: &Expr,
    sign: &Rat,
    base: &mut Option<Rat>,
    const_sum: &mut Rat,
    terms: &mut Vec<(Rat, Expr)>,
) -> Option<()> {
    if let Some(r) = rat_from_expr(e) {
        *const_sum = const_sum.checked_add(&r.checked_mul(sign).ok()?).ok()?;
        return Some(());
    }
    if let Expr::Add(xs) = e {
        for x in xs {
            collect_log_linear(x, sign, base, const_sum, terms)?;
        }
        return Some(());
    }
    let (coeff, arg, lb) = extract_rat_scaled_log(e)?;
    let eff = coeff.checked_mul(sign).ok()?;
    let target = match base {
        Some(b) => b.clone(),
        None => {
            let p = primitive_base(&lb).unwrap_or_else(|| lb.clone());
            *base = Some(p.clone());
            p
        }
    };
    let ratio = rat_log_exact(&lb, &target)?;
    terms.push((eff.checked_div(&ratio).ok()?, arg));
    Some(())
}

fn extract_rat_scaled_log(e: &Expr) -> Option<(Rat, Expr, Rat)> {
    match e {
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => {
            let b = rat_from_expr(&xs[1])?;
            (b.is_positive() && !b.is_one()).then(|| (Rat::one(), xs[0].clone(), b))
        }
        Expr::Func(FuncKind::Log10, xs) if xs.len() == 1 => {
            Some((Rat::one(), xs[0].clone(), Rat::from_i64(10)))
        }
        Expr::Mul(xs) => {
            let (mut coeff, mut found) = (Rat::one(), None);
            for x in xs {
                if let Some(r) = rat_from_expr(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if found.is_none() {
                    let (c, a, b) = extract_rat_scaled_log(x)?;
                    coeff = coeff.checked_mul(&c).ok()?;
                    found = Some((a, b));
                } else {
                    return None;
                }
            }
            let (a, b) = found?;
            Some((coeff, a, b))
        }
        _ => None,
    }
}

/// Route L5: Composite 2-atom systems `(u, v) = (F1(G1(x,y)), F2(G2(x,y)))`.
fn solve_composite_2atom(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    let Some((a0, a1, uv_sys, uv)) = extract_composite_uv(rows) else {
        return Ok(None);
    };
    let Some(uv_sol) = solve_sub_clean(&uv_sys, opts) else {
        return Ok(None);
    };
    let Some(uv_tuples) = extract_tuples(&uv_sol.answer, &[uv.0.clone(), uv.1.clone()]) else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    collect_intrinsic_guards(input, &mut domain);
    let Some((branches, out)) = run_composite_branches(
        rows,
        vars,
        (&a0, &a1),
        (&uv.0, &uv.1),
        &uv_tuples,
        &domain,
        opts,
    ) else {
        return Ok(None);
    };
    let detail = Some(StepDetail::CaseSplit {
        kind: CaseSplitKind::PiecewiseIntervals,
        connector: BranchConnector::Or,
        items: branches,
    });
    Ok(Some(build_tuple_solution(
        input,
        vars.to_vec(),
        out,
        domain,
        "sys_v43_log_exp_composite",
        vec![a0, a1],
        detail,
    )))
}

fn extract_composite_uv(rows: &[Expr]) -> Option<(Expr, Expr, Expr, (SymbolId, SymbolId))> {
    let mut atoms = BTreeSet::new();
    rows.iter().for_each(|r| collect_trans_atoms(r, &mut atoms));
    if atoms.len() != 2 {
        return None;
    }
    let mut it = atoms.into_iter();
    let (a0, a1) = (it.next()?, it.next()?);
    let (u, v) = (SymbolId::new("__u_sub"), SymbolId::new("__v_sub"));
    let uv_rows: Vec<Expr> = rows
        .iter()
        .map(|r| {
            replace_exact(
                &replace_exact(r, &a0, &Expr::Symbol(u.clone())),
                &a1,
                &Expr::Symbol(v.clone()),
            )
        })
        .collect();
    let uv_sys = Expr::system(uv_rows);
    uv_sys
        .free_symbols()
        .iter()
        .all(|s| s == &u || s == &v)
        .then_some((a0, a1, uv_sys, (u, v)))
}

fn run_composite_branches(
    rows: &[Expr],
    vars: &[SymbolId; 2],
    atoms: (&Expr, &Expr),
    uv: (&SymbolId, &SymbolId),
    uv_tuples: &[Tuple],
    domain: &Domain,
    opts: &Opts,
) -> Option<(Vec<CaseItem>, Vec<Tuple>)> {
    let (mut branches, mut out) = (Vec::new(), Vec::new());
    for t in uv_tuples {
        let (uval, vval) = (t.get(uv.0)?, t.get(uv.1)?);
        let (Some(eq0), Some(eq1)) = (
            invert_trans_atom(atoms.0, uval),
            invert_trans_atom(atoms.1, vval),
        ) else {
            continue;
        };
        let sub_sol = solve_sub_clean(&Expr::system(vec![eq0, eq1]), opts)?;
        for xy in extract_tuples(&sub_sol.answer, vars)? {
            if tuple_satisfies_all(rows, &xy, domain) {
                out.push(xy);
            }
        }
        branches.push(CaseItem::Branch {
            guard: Some(Expr::system(vec![
                Expr::rel(RelOp::Eq, atoms.0.clone(), uval.clone()),
                Expr::rel(RelOp::Eq, atoms.1.clone(), vval.clone()),
            ])),
            subproof: Box::new(subproof_from(sub_sol)),
        });
    }
    (!branches.is_empty()).then_some((branches, out))
}

fn collect_trans_atoms(e: &Expr, out: &mut BTreeSet<Expr>) {
    match e {
        Expr::Func(FuncKind::Log | FuncKind::Log10 | FuncKind::Ln, _)
            if !e.free_symbols().is_empty() =>
        {
            out.insert(e.clone());
        }
        Expr::Pow(b, exp) if b.free_symbols().is_empty() && !exp.free_symbols().is_empty() => {
            out.insert(e.clone());
        }
        _ => {
            let _ = e.any_child(|c| {
                collect_trans_atoms(c, out);
                false
            });
        }
    }
}

fn invert_trans_atom(atom: &Expr, val: &Expr) -> Option<Expr> {
    match atom {
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => {
            let rhs = pow_expr_exact(&rat_from_expr(&xs[1])?, &rat_from_expr(val)?)?;
            Some(Expr::rel(RelOp::Eq, xs[0].clone(), rhs))
        }
        Expr::Func(FuncKind::Log10, xs) if xs.len() == 1 => {
            let rhs = pow_expr_exact(&Rat::from_i64(10), &rat_from_expr(val)?)?;
            Some(Expr::rel(RelOp::Eq, xs[0].clone(), rhs))
        }
        Expr::Pow(b, exp) if b.free_symbols().is_empty() => {
            if exact_cmp_real(val, &Expr::int(0)) != Some(Ordering::Greater) {
                return None;
            }
            let br = rat_from_expr(b)?;
            let rhs = rat_from_expr(val)
                .and_then(|vr| rat_log_exact(&vr, &br))
                .map(|r| expr_from_rat(&r))
                .unwrap_or_else(|| Expr::log(val.clone(), expr_from_rat(&br)));
            Some(Expr::rel(RelOp::Eq, exp.as_ref().clone(), rhs))
        }
        _ => None,
    }
}

fn lcm_small(a: i64, b: i64) -> Option<i64> {
    (a > 0 && b > 0)
        .then(|| a.checked_div(gcd_i64(a, b))?.checked_mul(b))
        .flatten()
}
