//! Independent TCB verifiers for mixed log-algebraic row elimination and
//! Sturm-certified reciprocal variable-base log systems (`sys_v43_log_exp_elim`,
//! `sys_v43_log_exp_varbase`).
#![forbid(unsafe_code)]

use crate::ast::{
    CaseItem, Confidence, Expr, FuncKind, RelOp, Step, StepDetail, SubProofRole, SymbolId,
};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{exact_eval, sturm};
use super::eval_v::{
    Tuple, diff_expr, eq_holds, pow_rat_expr_tcb, rat_log_tcb, real_vars_tcb, tuple_valid,
};
use super::match_v::{eq_rows_equiv, extract_answer_tuples, verify_expected_tuples};

/// Verifies `sys_v43_log_exp_elim`: row-wise log-linear elimination -> algebraic `SubProof`.
pub(super) fn verify_elim(ctx: &VerificationContext<'_>, step: &Step, items: &[Expr]) -> bool {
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
    if proof.role != SubProofRole::SystemEliminated
        || proof.confidence != Confidence::Proved
        || alg_rows.len() != 2
    {
        return false;
    }
    for (orig, alg) in items.iter().zip(alg_rows.iter()) {
        let ok = eq_rows_equiv(orig, alg)
            || reduce_log_linear_tcb(orig).is_some_and(|red| eq_rows_equiv(&red, alg));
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

fn reduce_log_linear_tcb(row: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let (mut base, mut csum, mut terms) = (None, Rat::zero(), Vec::new());
    collect_log_lin_tcb(
        &diff_expr(l, r),
        &Rat::one(),
        &mut base,
        &mut csum,
        &mut terms,
    )?;
    let base = base?;
    let lcm_den = terms
        .iter()
        .try_fold(1i64, |acc, (c, _)| lcm_small(acc, c.denom().to_i64()?))?;
    if terms.is_empty() || lcm_den > 8 {
        return None;
    }
    let scale = Rat::from_i64(lcm_den);
    let rhs_val = pow_rat_expr_tcb(&base, &csum.neg_val().checked_mul(&scale).ok()?)?;
    let (mut nf, mut df) = (Vec::new(), Vec::new());
    for (c, arg) in terms {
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
            nf.push(fac)
        } else {
            df.push(fac)
        };
    }
    let lhs = mul_one(nf);
    let rhs = if df.is_empty() {
        rhs_val
    } else {
        Expr::mul(vec![rhs_val, mul_one(df)])
    };
    Some(Expr::rel(RelOp::Eq, lhs, rhs))
}

fn collect_log_lin_tcb(
    e: &Expr,
    sign: &Rat,
    base: &mut Option<Rat>,
    csum: &mut Rat,
    terms: &mut Vec<(Rat, Expr)>,
) -> Option<()> {
    if let Some(r) = exact_eval::constant_rational(e) {
        *csum = csum.checked_add(&r.checked_mul(sign).ok()?).ok()?;
        return Some(());
    }
    if let Expr::Add(xs) = e {
        for x in xs {
            collect_log_lin_tcb(x, sign, base, csum, terms)?;
        }
        return Some(());
    }
    let (coeff, arg, lb) = extract_scaled_log_tcb(e)?;
    let target = match base {
        Some(b) => b.clone(),
        None => {
            *base = Some(lb.clone());
            lb.clone()
        }
    };
    let ratio = rat_log_tcb(&lb, &target)?;
    let eff = coeff.checked_mul(sign).ok()?.checked_div(&ratio).ok()?;
    terms.push((eff, arg));
    Some(())
}

fn extract_scaled_log_tcb(e: &Expr) -> Option<(Rat, Expr, Rat)> {
    match e {
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => {
            let b = exact_eval::constant_rational(&xs[1])?;
            (b.is_positive() && !b.is_one()).then(|| (Rat::one(), xs[0].clone(), b))
        }
        Expr::Func(FuncKind::Log10, xs) if xs.len() == 1 => {
            Some((Rat::one(), xs[0].clone(), Rat::from_i64(10)))
        }
        Expr::Mul(xs) => {
            let (mut c, mut found) = (Rat::one(), None);
            for x in xs {
                if let Some(r) = exact_eval::constant_rational(x) {
                    c = c.checked_mul(&r).ok()?;
                } else if found.is_none() {
                    let (ic, a, b) = extract_scaled_log_tcb(x)?;
                    c = c.checked_mul(&ic).ok()?;
                    found = Some((a, b));
                } else {
                    return None;
                }
            }
            let (a, b) = found?;
            Some((c, a, b))
        }
        _ => None,
    }
}

/// Verifies `sys_v43_log_exp_varbase`: Sturm-certified reciprocal `P(log_y(x), log_x(y)) = 0`.
pub(super) fn verify_varbase(ctx: &VerificationContext<'_>, step: &Step, items: &[Expr]) -> bool {
    let vars = real_vars_tcb(items);
    if items.len() != 2 || vars.len() != 2 || ctx.target_vars != vars.as_slice() {
        return false;
    }
    let Some(log_idx) = step
        .args
        .first()
        .and_then(|e| exact_eval::as_int(e)?.to_i64())
        .and_then(|i| usize::try_from(i).ok())
        .filter(|&i| i < 2)
    else {
        return false;
    };
    let pair = [vars[0].clone(), vars[1].clone()];
    let t = SymbolId::new("__tcb_t");
    let Some(poly) = parse_recip_varbase_tcb(&items[log_idx], &pair, &t) else {
        return false;
    };
    let Ok(mut expected_roots) = sturm::real_root_count(&poly) else {
        return false;
    };
    if poly.eval_rat(&Rat::zero()).is_ok_and(|v| v.is_zero()) {
        expected_roots = expected_roots.saturating_sub(1);
    }
    let Some(StepDetail::CaseSplit {
        items: branches, ..
    }) = &step.detail
    else {
        return false;
    };
    if branches.len() != expected_roots {
        return false;
    }
    let Some(expected) = check_varbase_branches(
        ctx.original_problem,
        items,
        &items[1 - log_idx],
        &pair,
        &poly,
        branches,
    ) else {
        return false;
    };
    verify_expected_tuples(ctx, &pair, expected)
}

fn check_varbase_branches(
    problem: &Expr,
    items: &[Expr],
    other: &Expr,
    vars: &[SymbolId; 2],
    poly: &UniPoly,
    branches: &[CaseItem],
) -> Option<Vec<Tuple>> {
    let (mut seen_roots, mut out) = (Vec::new(), Vec::new());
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
        let rt = parse_power_rel_rat(guard, &vars[0], &vars[1])?;
        if rt.is_zero() || seen_roots.contains(&rt) || !poly.eval_rat(&rt).ok()?.is_zero() {
            return None;
        }
        seen_roots.push(rt);
        let Expr::System(b_rows) = &subproof.problem else {
            return None;
        };
        if b_rows.len() != 2
            || !eq_rows_equiv(&b_rows[0], guard)
            || !eq_rows_equiv(&b_rows[1], other)
        {
            return None;
        }
        for tup in extract_answer_tuples(&subproof.answer, vars)? {
            if tuple_valid(problem, items, &tup) {
                out.push(tup);
            }
        }
    }
    Some(out)
}

fn parse_recip_varbase_tcb(row: &Expr, vars: &[SymbolId; 2], t: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let rw = rewrite_recip_tcb(&diff_expr(l, r), vars, t)?;
    if rw.free_symbols().iter().any(|s| s != t) {
        return None;
    }
    let form = crate::poly::rational::extract_rational(&rw, t).ok()??;
    (!form.numer.is_zero() && form.numer.degree().is_some_and(|d| d >= 1)).then_some(form.numer)
}

fn rewrite_recip_tcb(e: &Expr, vars: &[SymbolId; 2], t: &SymbolId) -> Option<Expr> {
    if let Expr::Func(FuncKind::Log, xs) = e
        && xs.len() == 2
    {
        if xs[0] == Expr::Symbol(vars[0].clone()) && xs[1] == Expr::Symbol(vars[1].clone()) {
            return Some(Expr::Symbol(t.clone()));
        }
        if xs[0] == Expr::Symbol(vars[1].clone()) && xs[1] == Expr::Symbol(vars[0].clone()) {
            return Some(Expr::pow(Expr::Symbol(t.clone()), Expr::int(-1)));
        }
        return None;
    }
    match e {
        Expr::Symbol(s) if vars.contains(s) => None,
        Expr::Add(xs) => xs
            .iter()
            .map(|x| rewrite_recip_tcb(x, vars, t))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| rewrite_recip_tcb(x, vars, t))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, ex) => Some(Expr::pow(
            rewrite_recip_tcb(b, vars, t)?,
            rewrite_recip_tcb(ex, vars, t)?,
        )),
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        _ => None,
    }
}

fn parse_power_rel_rat(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Rat> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    if let (Some(q), Some(p)) = (var_pos_pow(l, x), var_pos_pow(r, y)) {
        return Rat::new(Int::from_i64(p), Int::from_i64(q)).ok();
    }
    if eq_holds(r, &Expr::int(1))
        && let Expr::Mul(xs) = l.as_ref()
        && xs.len() == 2
        && let (Some(q), Some(p)) = (var_pos_pow(&xs[0], x), var_pos_pow(&xs[1], y))
    {
        return Rat::new(Int::from_i64(-p), Int::from_i64(q)).ok();
    }
    None
}

fn var_pos_pow(e: &Expr, v: &SymbolId) -> Option<i64> {
    if *e == Expr::Symbol(v.clone()) {
        return Some(1);
    }
    if let Expr::Pow(b, ex) = e
        && **b == Expr::Symbol(v.clone())
    {
        return exact_eval::as_int(ex)?
            .to_i64()
            .filter(|&k| (1..=6).contains(&k));
    }
    None
}

pub(super) fn mul_one(mut xs: Vec<Expr>) -> Expr {
    match xs.len() {
        0 => Expr::int(1),
        1 => xs.remove(0),
        _ => Expr::mul(xs),
    }
}

fn lcm_small(a: i64, b: i64) -> Option<i64> {
    if a <= 0 || b <= 0 {
        return None;
    }
    let (mut x, mut y) = (a, b);
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    a.checked_div(x)?.checked_mul(b)
}
