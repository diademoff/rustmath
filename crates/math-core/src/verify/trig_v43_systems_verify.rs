//! Independent TCB verifier for multivariable trigonometric systems.
//!
//! Zero solver/canonicalizer/factorizer imports: independently substitutes
//! every claimed finite or periodic solution tuple back into every equation,
//! inequality, and intrinsic domain constraint of `ctx.original_problem`.

#![forbid(unsafe_code)]

#[path = "trig_v43_systems_verify_ext.rs"]
mod ext;
#[path = "trig_v43_systems_verify_nosol.rs"]
mod nosol;

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, Domain, Expr, FuncKind, RelOp, Step, StepKind,
    SymbolId, VerifyFailure,
};

use super::obligations::VerificationContext;
use super::{chain_equiv, domain_check, eval, numeric_eval, trig_equiv, trig_equiv_radicals};

use ext::{compare_const, fold_pi_sums, has_closed_pole, simplify_trig_point, sub_map};
use nosol::prove_no_solution;

const NUM_TOL: f64 = 1e-8;
const MAX_TUPLES: usize = 64;

/// Verifies multivariable trigonometric systems (`Obligation::NonlinearSystemProof`).
///
/// Returns `None` when the problem is not a multivariable trigonometric system so
/// algebraic nonlinear systems continue to `nonlinear_sys_verify`.
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::System(items) = ctx.original_problem else {
        return None;
    };
    if items.len() < 2
        || !(2..=3).contains(&ctx.target_vars.len())
        || !items.iter().all(|e| matches!(e, Expr::Rel(..)))
        || !has_var_trig(ctx.original_problem, ctx.target_vars)
    {
        return None;
    }
    Some(verify_system(ctx, step, items))
}

fn verify_system(
    ctx: &VerificationContext<'_>,
    step: &Step,
    items: &[Expr],
) -> Result<Confidence, VerifyFailure> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || !chain_equiv::chain_equiv(&step.before, ctx.original_problem)
        || !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    let expected: BTreeSet<SymbolId> = ctx.original_problem.free_symbols();
    if expected.len() != ctx.target_vars.len() || !expected.iter().eq(ctx.target_vars.iter()) {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    let (eqs, ineqs) = split_relations(items)?;
    match ctx.answer {
        Some(Answer::SolutionTuples { vars, tuples, .. }) => {
            verify_tuples(ctx, vars, tuples, &eqs, &ineqs)
        }
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => prove_no_solution(ctx.target_vars, &eqs, &ineqs)
            .then_some(Confidence::Proved)
            .ok_or(VerifyFailure::NonlinearTupleMismatch),
        _ => Err(VerifyFailure::NonlinearTupleMismatch),
    }
}

fn split_relations(items: &[Expr]) -> Result<(Vec<&Expr>, Vec<&Expr>), VerifyFailure> {
    let mut eqs = Vec::new();
    let mut ineqs = Vec::new();
    for item in items {
        match item {
            Expr::Rel(RelOp::Eq, _, _) => eqs.push(item),
            Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _) => ineqs.push(item),
            _ => return Err(VerifyFailure::NonlinearTupleMismatch),
        }
    }
    if eqs.is_empty() {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    Ok((eqs, ineqs))
}

fn verify_tuples(
    ctx: &VerificationContext<'_>,
    vars: &[SymbolId],
    tuples: &[BTreeMap<SymbolId, Expr>],
    eqs: &[&Expr],
    ineqs: &[&Expr],
) -> Result<Confidence, VerifyFailure> {
    if vars != ctx.target_vars || tuples.is_empty() || tuples.len() > MAX_TUPLES {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    let mut req = BTreeSet::new();
    domain_check::collect_required(ctx.original_problem, BaseSet::Real, &mut req);
    req.extend(ctx.active_domain.constraints.iter().cloned());
    let mut exact = true;
    let mut seen: Vec<&BTreeMap<SymbolId, Expr>> = Vec::with_capacity(tuples.len());
    for tuple in tuples {
        let params = validate_tuple_shape(vars, tuple, &seen)?;
        seen.push(tuple);
        for sample in param_samples(&params) {
            let point = instantiate_tuple(vars, tuple, &sample);
            check_point_all(&point, eqs, ineqs, &req, &mut exact)?;
        }
    }
    Ok(if exact {
        Confidence::Proved
    } else {
        Confidence::Numeric
    })
}

fn validate_tuple_shape(
    vars: &[SymbolId],
    tuple: &BTreeMap<SymbolId, Expr>,
    seen: &[&BTreeMap<SymbolId, Expr>],
) -> Result<Vec<SymbolId>, VerifyFailure> {
    if tuple.len() != vars.len() || !vars.iter().all(|v| tuple.contains_key(v)) {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    let mut params = BTreeSet::new();
    for val in tuple.values() {
        for sym in val.free_symbols() {
            if vars.contains(&sym) {
                return Err(VerifyFailure::NonlinearTupleMismatch);
            }
            params.insert(sym);
        }
    }
    if params.len() > vars.len() {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    let param_list: Vec<SymbolId> = params.into_iter().collect();
    if !param_list.is_empty() && !tuple.values().all(|e| is_affine_in(e, &param_list)) {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    if seen.iter().any(|prev| tuples_equal(prev, tuple, vars)) {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    Ok(param_list)
}

fn tuples_equal(
    left: &BTreeMap<SymbolId, Expr>,
    right: &BTreeMap<SymbolId, Expr>,
    vars: &[SymbolId],
) -> bool {
    vars.iter().all(|v| {
        matches!(
            (left.get(v), right.get(v)),
            (Some(a), Some(b)) if a == b || eval::eval_diff_is_zero(a, b)
        )
    })
}

fn is_affine_in(expr: &Expr, params: &[SymbolId]) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) => true,
        Expr::Add(xs) => xs.iter().all(|x| is_affine_in(x, params)),
        Expr::Mul(xs) => {
            let mut seen_param = false;
            for x in xs {
                let has_p = x.free_symbols().iter().any(|s| params.contains(s));
                if has_p {
                    if seen_param || !is_affine_in(x, params) {
                        return false;
                    }
                    seen_param = true;
                }
            }
            true
        }
        _ => expr.free_symbols().iter().all(|s| !params.contains(s)),
    }
}

fn param_samples(params: &[SymbolId]) -> Vec<BTreeMap<SymbolId, Expr>> {
    let tuples: Vec<&[i64]> = match params.len() {
        0 => return vec![BTreeMap::new()],
        1 => vec![&[-1], &[0], &[1], &[2]],
        2 => vec![
            &[-1, -1],
            &[-1, 0],
            &[0, -1],
            &[0, 0],
            &[1, 0],
            &[0, 1],
            &[1, 1],
            &[2, 0],
            &[0, 2],
        ],
        _ => vec![
            &[0, 0, 0],
            &[1, 0, 0],
            &[0, 1, 0],
            &[0, 0, 1],
            &[-1, 0, 0],
            &[0, -1, 0],
            &[0, 0, -1],
            &[1, 1, 0],
            &[1, 0, 1],
            &[2, 0, 0],
        ],
    };
    tuples
        .into_iter()
        .map(|row| {
            params
                .iter()
                .zip(row.iter())
                .map(|(p, &v)| (p.clone(), Expr::int(v)))
                .collect()
        })
        .collect()
}

fn instantiate_tuple(
    vars: &[SymbolId],
    tuple: &BTreeMap<SymbolId, Expr>,
    sample: &BTreeMap<SymbolId, Expr>,
) -> BTreeMap<SymbolId, Expr> {
    vars.iter()
        .filter_map(|v| {
            let val = tuple.get(v)?;
            let sub = if sample.is_empty() {
                val.clone()
            } else {
                sub_map(val, sample)
            };
            Some((v.clone(), fold_pi_sums(&sub)))
        })
        .collect()
}

fn check_point_all(
    point: &BTreeMap<SymbolId, Expr>,
    eqs: &[&Expr],
    ineqs: &[&Expr],
    req: &BTreeSet<Constraint>,
    exact: &mut bool,
) -> Result<(), VerifyFailure> {
    if point
        .values()
        .any(|v| numeric_eval::numeric_value(v).is_none())
    {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    for guard in req {
        check_guard(guard, point, exact)?;
    }
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return Err(VerifyFailure::NonlinearTupleMismatch);
        };
        let sl = simplify_trig_point(&sub_map(l, point), 0);
        let sr = simplify_trig_point(&sub_map(r, point), 0);
        if has_closed_pole(&sl) || has_closed_pole(&sr) {
            return Err(VerifyFailure::NonlinearTupleMismatch);
        }
        check_eq_zero(&sl, &sr, exact)?;
    }
    for ineq in ineqs {
        check_ineq(ineq, point, exact)?;
    }
    Ok(())
}

fn check_eq_zero(sl: &Expr, sr: &Expr, exact: &mut bool) -> Result<(), VerifyFailure> {
    if trig_equiv::equivalent(sl, sr)
        || trig_equiv_radicals::equivalent_with_radicals(sl, sr, &Domain::real(), BaseSet::Real)
        || super::trans_const_eq_holds(sl, sr)
    {
        return Ok(());
    }
    let (Some(lv), Some(rv)) = (
        numeric_eval::numeric_value(sl),
        numeric_eval::numeric_value(sr),
    ) else {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    };
    let tol = NUM_TOL * (1.0 + lv.abs().max(rv.abs()));
    if (lv - rv).abs() <= tol {
        *exact = false;
        Ok(())
    } else {
        Err(VerifyFailure::NonlinearTupleMismatch)
    }
}

fn check_ineq(
    ineq: &Expr,
    point: &BTreeMap<SymbolId, Expr>,
    exact: &mut bool,
) -> Result<(), VerifyFailure> {
    let Expr::Rel(op, l, r) = ineq else {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    };
    let sl = simplify_trig_point(&sub_map(l, point), 0);
    let sr = simplify_trig_point(&sub_map(r, point), 0);
    if has_closed_pole(&sl) || has_closed_pole(&sr) {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    if let Some(ord) = compare_const(&sl, &sr) {
        return ord_holds(*op, ord)
            .then_some(())
            .ok_or(VerifyFailure::NonlinearTupleMismatch);
    }
    let (Some(lv), Some(rv)) = (
        numeric_eval::numeric_value(&sl),
        numeric_eval::numeric_value(&sr),
    ) else {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    };
    if num_rel_holds(*op, lv, rv) {
        *exact = false;
        Ok(())
    } else {
        Err(VerifyFailure::NonlinearTupleMismatch)
    }
}

fn ord_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
    }
}

fn num_rel_holds(op: RelOp, lv: f64, rv: f64) -> bool {
    match op {
        RelOp::Lt => lv < rv - NUM_TOL,
        RelOp::Le => lv <= rv + NUM_TOL,
        RelOp::Gt => lv > rv + NUM_TOL,
        RelOp::Ge => lv >= rv - NUM_TOL,
        RelOp::Eq => (lv - rv).abs() <= NUM_TOL,
        RelOp::Neq => (lv - rv).abs() > NUM_TOL,
    }
}

fn check_guard(
    guard: &Constraint,
    point: &BTreeMap<SymbolId, Expr>,
    exact: &mut bool,
) -> Result<(), VerifyFailure> {
    let raw = match guard {
        Constraint::NonZero(e)
        | Constraint::NonNegative(e)
        | Constraint::Positive(e)
        | Constraint::Negative(e)
        | Constraint::Zero(e) => e,
    };
    let val = simplify_trig_point(&sub_map(raw, point), 0);
    if let Some(ord) = compare_const(&val, &Expr::int(0)) {
        let ok = match guard {
            Constraint::NonZero(_) => ord != Ordering::Equal,
            Constraint::Zero(_) => ord == Ordering::Equal,
            Constraint::Positive(_) => ord == Ordering::Greater,
            Constraint::NonNegative(_) => ord != Ordering::Less,
            Constraint::Negative(_) => ord == Ordering::Less,
        };
        return ok
            .then_some(())
            .ok_or(VerifyFailure::NonlinearTupleMismatch);
    }
    let Some(num) = numeric_eval::numeric_value(&val) else {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    };
    let ok = match guard {
        Constraint::NonZero(_) => num.abs() > NUM_TOL,
        Constraint::Zero(_) => num.abs() <= NUM_TOL,
        Constraint::Positive(_) => num > NUM_TOL,
        Constraint::NonNegative(_) => num >= -NUM_TOL,
        Constraint::Negative(_) => num < -NUM_TOL,
    };
    if ok {
        *exact = false;
        Ok(())
    } else {
        Err(VerifyFailure::NonlinearTupleMismatch)
    }
}

fn has_var_trig(expr: &Expr, vars: &[SymbolId]) -> bool {
    let own = matches!(
        expr,
        Expr::Func(
            FuncKind::Sin
                | FuncKind::Cos
                | FuncKind::Tan
                | FuncKind::Cot
                | FuncKind::Sec
                | FuncKind::Csc
                | FuncKind::Asin
                | FuncKind::Acos
                | FuncKind::Atan
                | FuncKind::Acot,
            args
        ) if args.iter().any(|a| a.free_symbols().iter().any(|s| vars.contains(s)))
    );
    own || expr.any_child(|c| has_var_trig(c, vars))
}
