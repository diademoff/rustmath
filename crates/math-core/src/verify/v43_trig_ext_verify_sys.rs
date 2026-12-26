//! Independent TCB verifier for trigonometric systems
//! (`Obligation::NonlinearSystemProof`): verifies 2..=3 variable `SolutionTuples`
//! via multi-point independent evaluation + guards, and `NoSolution` via exact
//! contradiction or 1-variable dense scan.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, Expr, RelOp, Step, StepKind, SymbolId, VerifyFailure,
};

use super::super::chain_equiv::chain_equiv;
use super::super::domain_check::intrinsic_only;
use super::super::obligations::VerificationContext;
use super::super::trig_equiv::equivalent;
use super::roots::{exact_no_solution_proof, numeric_no_solution_scan};
use super::util::{
    EQ_TOL, POLE_TOL, tcb_eval_env, tcb_guards, tcb_guards_hold_env, tcb_has_trig_or_inv,
    tcb_holds_f64,
};

/// Verifies trigonometric systems under `Obligation::NonlinearSystemProof`.
/// Returns `None` when the step is not verified here so other verifiers run.
pub(crate) fn check_system(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::System(items) = ctx.original_problem else {
        return None;
    };
    if !(2..=6).contains(&items.len())
        || !(1..=3).contains(&ctx.target_vars.len())
        || !items.iter().all(|e| matches!(e, Expr::Rel(..)))
        || !tcb_has_trig_or_inv(ctx.original_problem)
    {
        return None;
    }
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || !chain_equiv(&step.before, ctx.original_problem)
        || !intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return None;
    }
    let expected: BTreeSet<SymbolId> = ctx.original_problem.free_symbols();
    if expected.len() != ctx.target_vars.len() || !expected.iter().eq(ctx.target_vars.iter()) {
        return None;
    }
    let (eqs, ineqs) = split_sys_rels(items)?;
    match ctx.answer {
        Some(Answer::SolutionTuples { vars, tuples, .. }) if ctx.target_vars.len() >= 2 => {
            verify_sys_tuples(
                ctx.original_problem,
                vars,
                ctx.target_vars,
                tuples,
                &eqs,
                &ineqs,
            )
        }
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => verify_sys_no_solution(ctx.original_problem, ctx.target_vars, &eqs, step.confidence),
        _ => None,
    }
}

fn split_sys_rels(items: &[Expr]) -> Option<(Vec<&Expr>, Vec<&Expr>)> {
    let (mut eqs, mut ineqs) = (Vec::new(), Vec::new());
    for item in items {
        match item {
            Expr::Rel(RelOp::Eq, _, _) => eqs.push(item),
            Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge | RelOp::Neq, _, _) => {
                ineqs.push(item);
            }
            _ => return None,
        }
    }
    (!eqs.is_empty()).then_some((eqs, ineqs))
}

fn verify_sys_tuples(
    problem: &Expr,
    vars: &[SymbolId],
    target_vars: &[SymbolId],
    tuples: &[BTreeMap<SymbolId, Expr>],
    eqs: &[&Expr],
    ineqs: &[&Expr],
) -> Option<Result<Confidence, VerifyFailure>> {
    if vars != target_vars || tuples.is_empty() || tuples.len() > 64 {
        return None;
    }
    let guards = tcb_guards(problem);
    let mut all_exact_finite = true;
    for (i, tup) in tuples.iter().enumerate() {
        if tup.len() != vars.len() || vars.iter().any(|v| !tup.contains_key(v)) {
            return None;
        }
        if tuples[..i].contains(tup) {
            return None;
        }
        let params: Vec<SymbolId> = tup
            .values()
            .flat_map(Expr::free_symbols)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        if params.iter().any(|p| vars.contains(p)) || params.len() > 2 {
            return None;
        }
        if !params.is_empty() || !ineqs.is_empty() || !check_tuple_exact(tup, eqs) {
            all_exact_finite = false;
        }
        if !check_tuple_samples(tup, vars, &params, eqs, ineqs, &guards) {
            return None;
        }
    }
    Some(Ok(if all_exact_finite {
        Confidence::Proved
    } else {
        Confidence::Numeric
    }))
}

fn check_tuple_exact(tup: &BTreeMap<SymbolId, Expr>, eqs: &[&Expr]) -> bool {
    eqs.iter().all(|eq| {
        let Expr::Rel(RelOp::Eq, l, r) = *eq else {
            return false;
        };
        let ls = sub_map_tcb(l, tup);
        let rs = sub_map_tcb(r, tup);
        equivalent(&ls, &rs)
    })
}

fn sub_map_tcb(e: &Expr, map: &BTreeMap<SymbolId, Expr>) -> Expr {
    match e {
        Expr::Symbol(s) => map.get(s).cloned().unwrap_or_else(|| e.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| sub_map_tcb(x, map)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| sub_map_tcb(x, map)).collect()),
        Expr::Pow(b, ex) => Expr::pow(sub_map_tcb(b, map), sub_map_tcb(ex, map)),
        Expr::Func(k, a) => Expr::func(*k, a.iter().map(|x| sub_map_tcb(x, map)).collect()),
        _ => e.clone(),
    }
}

fn check_tuple_samples(
    tup: &BTreeMap<SymbolId, Expr>,
    vars: &[SymbolId],
    params: &[SymbolId],
    eqs: &[&Expr],
    ineqs: &[&Expr],
    guards: &BTreeSet<Constraint>,
) -> bool {
    let samples: Vec<Vec<f64>> = match params.len() {
        0 => vec![vec![]],
        1 => vec![vec![-2.0], vec![-1.0], vec![0.0], vec![1.0], vec![2.0]],
        _ => vec![
            vec![-1.0, -1.0],
            vec![-1.0, 0.0],
            vec![0.0, 0.0],
            vec![1.0, 0.0],
            vec![0.0, 1.0],
            vec![1.0, 1.0],
            vec![1.0, -1.0],
        ],
    };
    for vals in samples {
        let mut p_env = BTreeMap::new();
        for (p, &v) in params.iter().zip(&vals) {
            p_env.insert(p.clone(), v);
        }
        let mut v_env = BTreeMap::new();
        for v in vars {
            let Some(expr) = tup.get(v) else { return false };
            let Some(val) = tcb_eval_env(expr, &p_env, 0) else {
                return false;
            };
            v_env.insert(v.clone(), val);
        }
        if !tcb_guards_hold_env(guards, &v_env) {
            return false;
        }
        if !eval_sys_rels(eqs, ineqs, &v_env) {
            return false;
        }
    }
    true
}

fn eval_sys_rels(eqs: &[&Expr], ineqs: &[&Expr], env: &BTreeMap<SymbolId, f64>) -> bool {
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = *eq else {
            return false;
        };
        let (Some(lv), Some(rv)) = (tcb_eval_env(l, env, 0), tcb_eval_env(r, env, 0)) else {
            return false;
        };
        if (lv - rv).abs() > EQ_TOL * (1.0 + lv.abs().max(rv.abs())) {
            return false;
        }
    }
    for ineq in ineqs {
        let Expr::Rel(op, l, r) = *ineq else {
            return false;
        };
        let (Some(lv), Some(rv)) = (tcb_eval_env(l, env, 0), tcb_eval_env(r, env, 0)) else {
            return false;
        };
        let tol = if matches!(op, RelOp::Lt | RelOp::Gt | RelOp::Neq) {
            POLE_TOL
        } else {
            EQ_TOL
        };
        if !tcb_holds_f64(*op, lv, rv, tol) {
            return false;
        }
    }
    true
}

fn verify_sys_no_solution(
    problem: &Expr,
    vars: &[SymbolId],
    eqs: &[&Expr],
    step_conf: Confidence,
) -> Option<Result<Confidence, VerifyFailure>> {
    if vars.len() == 1 {
        if exact_no_solution_proof(problem, &vars[0]) {
            return Some(Ok(Confidence::Proved));
        }
        if step_conf == Confidence::Numeric && numeric_no_solution_scan(problem, &vars[0]) {
            return Some(Ok(Confidence::Numeric));
        }
        return None;
    }
    // 2-variable exact contradiction: linear in two bounded atoms with inconsistent RHS or out-of-range solution!
    if vars.len() == 2 && eqs.len() == 2 && prove_2var_linear_contradiction(eqs[0], eqs[1], vars) {
        return Some(Ok(Confidence::Proved));
    }
    None
}

/// Independently proves a 2x2 linear system in `(u, v)` (`u, v` trig atoms) has
/// either singular inconsistent RHS or unique `(u*, v*)` outside `[-1, 1]` for `sin`/`cos`.
fn prove_2var_linear_contradiction(eq1: &Expr, eq2: &Expr, vars: &[SymbolId]) -> bool {
    let Some((u, v)) = find_two_trig_atoms(eq1, eq2, vars) else {
        return false;
    };
    let (Some(c1), Some(c2)) = (
        lin_atom_coeffs_f64(eq1, &u, &v),
        lin_atom_coeffs_f64(eq2, &u, &v),
    ) else {
        return false;
    };
    let (a1, b1, d1) = c1;
    let (a2, b2, d2) = c2;
    let det = a1 * b2 - a2 * b1;
    if det.abs() < 1e-10 {
        let num = d1 * b2 - d2 * b1;
        return num.abs() > 1e-7;
    }
    let u_val = (-d1 * b2 + d2 * b1) / det;
    let v_val = (-a1 * d2 + a2 * d1) / det;
    (is_unit_bounded(&u) && u_val.abs() > 1.0 + 1e-6)
        || (is_unit_bounded(&v) && v_val.abs() > 1.0 + 1e-6)
}

fn is_unit_bounded(e: &Expr) -> bool {
    matches!(e, Expr::Func(crate::ast::FuncKind::Sin | crate::ast::FuncKind::Cos, a) if a.len() == 1)
}

fn find_two_trig_atoms(eq1: &Expr, eq2: &Expr, vars: &[SymbolId]) -> Option<(Expr, Expr)> {
    let mut atoms = Vec::new();
    collect_sys_atoms(eq1, vars, &mut atoms);
    collect_sys_atoms(eq2, vars, &mut atoms);
    (atoms.len() == 2).then(|| (atoms[0].clone(), atoms[1].clone()))
}

fn collect_sys_atoms(e: &Expr, vars: &[SymbolId], out: &mut Vec<Expr>) {
    match e {
        Expr::Func(k, a)
            if super::util::tcb_is_circ(*k) && a.len() == 1 && !a[0].free_symbols().is_empty() =>
        {
            if !out.contains(e) {
                out.push(e.clone());
            }
        }
        Expr::Symbol(s) if vars.contains(s) => {
            if !out.contains(e) {
                out.push(e.clone());
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_sys_atoms(x, vars, out));
        }
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
            collect_sys_atoms(b, vars, out);
            collect_sys_atoms(ex, vars, out);
        }
        _ => {}
    }
}

fn lin_atom_coeffs_f64(eq: &Expr, u: &Expr, v: &Expr) -> Option<(f64, f64, f64)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let (su, sv) = (SymbolId::new("__tcb_u"), SymbolId::new("__tcb_v"));
    let rw = replace_two(&diff, u, &su, v, &sv);
    if rw.free_symbols().iter().any(|s| s != &su && s != &sv) {
        return None;
    }
    let eval_at = |uv: f64, vv: f64| {
        let mut env = BTreeMap::new();
        env.insert(su.clone(), uv);
        env.insert(sv.clone(), vv);
        tcb_eval_env(&rw, &env, 0)
    };
    let d = eval_at(0.0, 0.0)?;
    let a = eval_at(1.0, 0.0)? - d;
    let b = eval_at(0.0, 1.0)? - d;
    let chk = eval_at(2.0, -3.0)?;
    ((2.0 * a - 3.0 * b + d - chk).abs() < 1e-7).then_some((a, b, d))
}

fn replace_two(e: &Expr, u: &Expr, su: &SymbolId, v: &Expr, sv: &SymbolId) -> Expr {
    if e == u {
        return Expr::Symbol(su.clone());
    }
    if e == v {
        return Expr::Symbol(sv.clone());
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| replace_two(x, u, su, v, sv)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| replace_two(x, u, su, v, sv)).collect()),
        Expr::Pow(b, ex) => Expr::pow(replace_two(b, u, su, v, sv), replace_two(ex, u, su, v, sv)),
        Expr::Func(k, a) => {
            Expr::func(*k, a.iter().map(|x| replace_two(x, u, su, v, sv)).collect())
        }
        _ => e.clone(),
    }
}
