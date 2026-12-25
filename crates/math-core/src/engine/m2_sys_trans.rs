//! 2x2 exponential/logarithmic system solver via row-wise algebraic reduction
//! and bijective 2-atom exp/log change of variables.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Expr, FuncKind, Obligation, Opts, RelOp,
    StepDetail, StepKind, SubProof, SubProofRole, SymbolId,
};
use crate::canon::canon;
use crate::num::Rat;

use super::exp_subst_common::{const_base_primes, eval_const_rat, vec_ratio};
use super::kernels::{KernelOutcome, outcome};
use super::m2_sys_nonlinear_ext2::Tuple;
use super::m2_sys_nonlinear_forms::substitute;
use super::m2_sys_nonlinear_steps::{BACK_SUB, SOLVE_REDUCED, tuple_lines};
use super::m2_sys_trans_rows::{has_trans_in_vars, reduce_row};
use super::poly_extract::rat_expr;

/// Attempts to solve a 2x2 transcendental system containing `log` or variable exponents.
pub(super) fn solve(problem: &Expr, vars: &[SymbolId; 2]) -> Option<KernelOutcome> {
    let Expr::System(rows) = problem else {
        return None;
    };
    if rows.len() != 2 || !has_trans_in_vars(problem, vars) {
        return None;
    }
    if let Some(out) = solve_rowwise(rows, vars) {
        return Some(out);
    }
    solve_log_or_exp_atoms(rows, vars)
}

fn solve_rowwise(rows: &[Expr], vars: &[SymbolId; 2]) -> Option<KernelOutcome> {
    let mut guards = Vec::new();
    let r0 = reduce_row(&rows[0], vars, &mut guards)?;
    let r1 = reduce_row(&rows[1], vars, &mut guards)?;
    if has_trans_in_vars(&r0, vars) || has_trans_in_vars(&r1, vars) {
        return None;
    }
    let alg_sys = Expr::system(vec![r0, r1]);
    let sub_sol = crate::solve(&alg_sys, &Opts::new()).ok()?;
    if sub_sol.confidence != Confidence::Proved || sub_sol.steps.len() > 36 {
        return None;
    }
    let raw_tuples = extract_tuples(&sub_sol.answer, vars)?;
    let mut kept = BTreeSet::new();
    for tuple in raw_tuples {
        if guards.iter().all(|g| guard_holds(g, &tuple))
            && rows.iter().all(|r| trans_row_holds(r, &tuple))
        {
            kept.insert(tuple);
        }
    }
    let tuples: Vec<Tuple> = kept.into_iter().collect();
    if tuples.len() > 8 {
        return None;
    }
    let alg_prob = sub_sol.problem.clone();
    let subproof = SubProof {
        role: SubProofRole::SystemEliminated,
        problem: sub_sol.problem,
        method: sub_sol.method,
        target_vars: sub_sol.target_vars,
        domain: sub_sol.domain,
        steps: sub_sol.steps,
        answer: sub_sol.answer,
        confidence: sub_sol.confidence,
    };
    Some(build_outcome(
        alg_prob, &vars[0], subproof, guards, vars, tuples,
    ))
}

fn solve_log_or_exp_atoms(rows: &[Expr], vars: &[SymbolId; 2]) -> Option<KernelOutcome> {
    let u = SymbolId::new("u_s");
    let v = SymbolId::new("v_s");
    if vars.contains(&u) || vars.contains(&v) {
        return None;
    }
    if let Some((b1, b2)) = detect_log_atom_bases(rows, vars) {
        let uv_rows: Vec<Expr> = rows
            .iter()
            .map(|r| rewrite_log_atoms(r, vars, &b1, &b2, &u, &v).and_then(|e| canon(&e).ok()))
            .collect::<Option<Vec<_>>>()?;
        let uv_sys = Expr::system(uv_rows);
        if uv_sys.free_symbols().iter().any(|s| s != &u && s != &v) {
            return None;
        }
        let sub_sol = crate::solve(&uv_sys, &Opts::new()).ok()?;
        if sub_sol.confidence != Confidence::Proved {
            return None;
        }
        let uv_tuples = extract_tuples(&sub_sol.answer, &[u.clone(), v.clone()])?;
        let mut kept = BTreeSet::new();
        for t in uv_tuples {
            let ue = crate::verify::constant_expr_surd(t.get(&u)?)?;
            let ve = crate::verify::constant_expr_surd(t.get(&v)?)?;
            if !ue.b().is_zero() || !ve.b().is_zero() {
                return None;
            }
            let xv = pow_rat_to_expr(&b1, ue.a())?;
            let yv = pow_rat_to_expr(&b2, ve.a())?;
            let mut xy = Tuple::new();
            xy.insert(vars[0].clone(), xv);
            xy.insert(vars[1].clone(), yv);
            if rows.iter().all(|r| trans_row_holds(r, &xy)) {
                kept.insert(xy);
            }
        }
        let guards = vec![
            Constraint::positive(Expr::Symbol(vars[0].clone())),
            Constraint::positive(Expr::Symbol(vars[1].clone())),
        ];
        let uv_prob = sub_sol.problem.clone();
        let subproof = SubProof {
            role: SubProofRole::SystemEliminated,
            problem: sub_sol.problem,
            method: sub_sol.method,
            target_vars: sub_sol.target_vars,
            domain: sub_sol.domain,
            steps: sub_sol.steps,
            answer: sub_sol.answer,
            confidence: sub_sol.confidence,
        };
        return Some(build_outcome(
            uv_prob,
            &u,
            subproof,
            guards,
            vars,
            kept.into_iter().collect(),
        ));
    }
    super::m2_sys_trans_combo::solve_exp_atoms(rows, vars, &u, &v)
}

fn detect_log_atom_bases(rows: &[Expr], vars: &[SymbolId; 2]) -> Option<(Rat, Rat)> {
    let mut b1 = None;
    let mut b2 = None;
    for r in rows {
        walk_log_var_bases(r, vars, &mut b1, &mut b2);
    }
    Some((b1?, b2?))
}

fn walk_log_var_bases(e: &Expr, vars: &[SymbolId; 2], b1: &mut Option<Rat>, b2: &mut Option<Rat>) {
    if let Expr::Func(FuncKind::Log, args) = e
        && args.len() == 2
        && let Some(br) = eval_const_rat(&args[1])
        && br.is_positive()
        && !br.is_one()
    {
        if args[0] == Expr::Symbol(vars[0].clone()) && b1.is_none() {
            *b1 = Some(br);
        } else if args[0] == Expr::Symbol(vars[1].clone()) && b2.is_none() {
            *b2 = Some(br);
        }
    }
    let _ = e.any_child(|c| {
        walk_log_var_bases(c, vars, b1, b2);
        false
    });
}

fn rewrite_log_atoms(
    e: &Expr,
    vars: &[SymbolId; 2],
    b1: &Rat,
    b2: &Rat,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    if let Expr::Func(FuncKind::Log, args) = e
        && args.len() == 2
        && let Some(bpv) = const_base_primes(&args[1])
    {
        if args[0] == Expr::Symbol(vars[0].clone()) {
            let ratio = vec_ratio(&bpv, &const_base_primes(&rat_expr(b1))?)?;
            let inv = ratio.checked_recip().ok()?;
            return Some(if inv.is_one() {
                Expr::Symbol(u.clone())
            } else {
                Expr::mul(vec![rat_expr(&inv), Expr::Symbol(u.clone())])
            });
        }
        if args[0] == Expr::Symbol(vars[1].clone()) {
            let ratio = vec_ratio(&bpv, &const_base_primes(&rat_expr(b2))?)?;
            let inv = ratio.checked_recip().ok()?;
            return Some(if inv.is_one() {
                Expr::Symbol(v.clone())
            } else {
                Expr::mul(vec![rat_expr(&inv), Expr::Symbol(v.clone())])
            });
        }
    }
    match e {
        Expr::Symbol(s) if vars.contains(s) => None,
        Expr::Add(xs) => xs
            .iter()
            .map(|x| rewrite_log_atoms(x, vars, b1, b2, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| rewrite_log_atoms(x, vars, b1, b2, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, exp) => Some(Expr::pow(
            rewrite_log_atoms(b, vars, b1, b2, u, v)?,
            rewrite_log_atoms(exp, vars, b1, b2, u, v)?,
        )),
        Expr::Rel(op, l, r) => Some(Expr::rel(
            *op,
            rewrite_log_atoms(l, vars, b1, b2, u, v)?,
            rewrite_log_atoms(r, vars, b1, b2, u, v)?,
        )),
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        _ => None,
    }
}

fn pow_rat_to_expr(base: &Rat, exp: &Rat) -> Option<Expr> {
    if exp.is_integer() {
        let ei = i32::try_from(exp.numer().to_i64()?).ok()?;
        if (-8..=8).contains(&ei) {
            return Some(rat_expr(&base.checked_pow(ei).ok()?));
        }
    }
    None
}

pub(super) fn extract_tuples(answer: &Answer, vars: &[SymbolId; 2]) -> Option<Vec<Tuple>> {
    match answer {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } if free_vars.is_empty() => {
            let mut t = Tuple::new();
            t.insert(vars[0].clone(), assignments.get(&vars[0])?.clone());
            t.insert(vars[1].clone(), assignments.get(&vars[1])?.clone());
            Some(vec![t])
        }
        Answer::SolutionTuples {
            tuples,
            completeness: Completeness::Complete,
            ..
        } => Some(tuples.clone()),
        _ => None,
    }
}

fn guard_holds(guard: &Constraint, tuple: &Tuple) -> bool {
    let expr = match guard {
        Constraint::Positive(e)
        | Constraint::NonNegative(e)
        | Constraint::NonZero(e)
        | Constraint::Negative(e)
        | Constraint::Zero(e) => e,
    };
    let mut sub = expr.clone();
    for (k, v) in tuple {
        sub = substitute(&sub, k, v);
    }
    let Some(val) = crate::verify::constant_expr_surd(&sub) else {
        return false;
    };
    let Ok(ord) = val.sign_real() else {
        return false;
    };
    match guard {
        Constraint::Positive(_) => ord.is_gt(),
        Constraint::NonNegative(_) => ord.is_ge(),
        Constraint::NonZero(_) => !val.is_zero(),
        Constraint::Negative(_) => ord.is_lt(),
        Constraint::Zero(_) => val.is_zero(),
    }
}

pub(super) fn trans_row_holds(row: &Expr, tuple: &Tuple) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return false;
    };
    let (mut ls, mut rs) = (l.as_ref().clone(), r.as_ref().clone());
    for (k, v) in tuple {
        ls = substitute(&ls, k, v);
        rs = substitute(&rs, k, v);
    }
    crate::verify::trans_const_eq_holds(&ls, &rs)
}

pub(super) fn build_outcome(
    reduced_sys: Expr,
    solve_var: &SymbolId,
    subproof: SubProof,
    guards: Vec<Constraint>,
    vars: &[SymbolId; 2],
    tuples: Vec<Tuple>,
) -> KernelOutcome {
    let mut main = outcome(
        reduced_sys.clone(),
        Obligation::NonlinearSystemProof,
        None,
        Vec::new(),
    );
    main.guards = guards;
    main.step.kind = StepKind::Transform;
    main.step.rule = Some("kernel_eliminate_variable");

    let mut solve_step = outcome(
        reduced_sys.clone(),
        Obligation::NonlinearSystemProof,
        None,
        vec![Expr::Symbol(solve_var.clone())],
    )
    .step;
    solve_step.kind = StepKind::Conclusion;
    solve_step.detail = Some(StepDetail::SubProof(Box::new(subproof)));
    main.extra_steps.push((Some(SOLVE_REDUCED), solve_step));

    if tuples.is_empty() {
        main.answer = Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    } else {
        let mut back = outcome(
            reduced_sys,
            Obligation::NonlinearSystemProof,
            None,
            Vec::new(),
        )
        .step;
        back.kind = StepKind::Conclusion;
        back.detail = Some(StepDetail::Calculations(tuple_lines(&tuples)));
        main.extra_steps.push((Some(BACK_SUB), back));
        main.answer = Some(Answer::SolutionTuples {
            vars: vars.to_vec(),
            tuples,
            completeness: Completeness::Complete,
        });
    }
    main
}
