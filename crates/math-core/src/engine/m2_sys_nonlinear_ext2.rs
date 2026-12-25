//! Extended 2x2 nonlinear system solver:
//! 1. 2x2 linear systems with `QuadSurd` coefficients (`gal_9_92_b`).
//! 2. Isolated-variable substitution into general 1-variable equations (`gal_9_84_a`, `gal_9_97..99`).
//! 3. Bijective 2-atom change of variables `(u, v) = (A(x,y), B(x,y))` (reciprocal, pure powers,
//!    and radical-of-linear atoms, covering `sk_2_077..114` and `gal_9_89_b`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, Obligation, Opts, RelOp, StepDetail,
    StepKind, SubProof, SubProofRole, SymbolId,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::kernels::{KernelOutcome, outcome};
use super::m2_sys_nonlinear_atoms::solve_two_atom;
use super::m2_sys_nonlinear_forms::substitute;
use super::m2_sys_nonlinear_steps::{BACK_SUB, SOLVE_REDUCED, tuple_lines};

pub(super) type Tuple = BTreeMap<SymbolId, Expr>;

/// Attempts extended 2x2 nonlinear/surd-linear reductions, returning `None` when not applicable.
pub(super) fn solve(problem: &Expr, vars: &[SymbolId]) -> Option<KernelOutcome> {
    let vars: &[SymbolId; 2] = vars.try_into().ok()?;
    let Expr::System(rows) = problem else {
        return None;
    };
    if rows.len() != 2 || problem.depth() > 24 || problem.node_count() > 160 {
        return None;
    }
    if let Some(out) = solve_surd_linear(problem, rows, vars) {
        return Some(out);
    }
    if let Some(out) = super::m2_sys_abs_linear::solve(problem, rows, vars) {
        return Some(out);
    }
    if let Some(out) = solve_isolated_subst(rows, vars) {
        return Some(out);
    }
    if let Some(out) = super::m2_sys_trans::solve(problem, vars) {
        return Some(out);
    }
    if let Some(out) = solve_two_atom(problem, rows, vars) {
        return Some(out);
    }
    if let Some(out) = super::m2_sys_homog::solve(rows, vars) {
        return Some(out);
    }
    super::m2_sys_resultant::solve(rows, vars)
}

/// Solves a 2x2 linear system with irrational `QuadSurd` coefficients via exact Cramer's rule.
fn solve_surd_linear(problem: &Expr, rows: &[Expr], vars: &[SymbolId; 2]) -> Option<KernelOutcome> {
    let (a1, b1, c1) = extract_surd_linear_row(&rows[0], vars)?;
    let (a2, b2, c2) = extract_surd_linear_row(&rows[1], vars)?;
    if a1.b().is_zero()
        && b1.b().is_zero()
        && c1.b().is_zero()
        && a2.b().is_zero()
        && b2.b().is_zero()
        && c2.b().is_zero()
    {
        return None;
    }
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let dx = c1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&c2.checked_mul(&b1).ok()?)
        .ok()?;
    let dy = a1
        .checked_mul(&c2)
        .ok()?
        .checked_sub(&a2.checked_mul(&c1).ok()?)
        .ok()?;
    let xv = canon(&dx.checked_div(&det).ok()?.to_expr()).ok()?;
    let yv = canon(&dy.checked_div(&det).ok()?.to_expr()).ok()?;
    let mut tuple = Tuple::new();
    tuple.insert(vars[0].clone(), xv);
    tuple.insert(vars[1].clone(), yv);
    let tuples = vec![tuple];
    let mut res = outcome(
        problem.clone(),
        Obligation::NonlinearSystemProof,
        Some(Answer::SolutionTuples {
            vars: vars.to_vec(),
            tuples: tuples.clone(),
            completeness: Completeness::Complete,
        }),
        Vec::new(),
    );
    res.step.kind = StepKind::Conclusion;
    res.step.rule = Some(BACK_SUB);
    res.step.detail = Some(StepDetail::Calculations(tuple_lines(&tuples)));
    Some(res)
}

pub(crate) fn extract_surd_linear_row(
    row: &Expr,
    vars: &[SymbolId; 2],
) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let (a, b, c) = extract_surd_linear_expr(&diff, vars)?;
    let neg_c = QuadSurd::from_rat(&Rat::zero()).checked_sub(&c).ok()?;
    Some((a, b, neg_c))
}

fn extract_surd_linear_expr(
    expr: &Expr,
    vars: &[SymbolId; 2],
) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let z = || QuadSurd::from_rat(&Rat::zero());
    let o = || QuadSurd::from_rat(&Rat::one());
    if expr.free_symbols().is_empty() {
        let c = canon(expr).ok()?;
        let s = QuadSurd::try_from_expr(&c).ok()??;
        return Some((z(), z(), s));
    }
    match expr {
        Expr::Symbol(s) if s == &vars[0] => Some((o(), z(), z())),
        Expr::Symbol(s) if s == &vars[1] => Some((z(), o(), z())),
        Expr::Add(items) => {
            let (mut a, mut b, mut c) = (z(), z(), z());
            for item in items {
                let (ia, ib, ic) = extract_surd_linear_expr(item, vars)?;
                a = a.checked_add(&ia).ok()?;
                b = b.checked_add(&ib).ok()?;
                c = c.checked_add(&ic).ok()?;
            }
            Some((a, b, c))
        }
        Expr::Mul(items) => {
            let mut coeff = o();
            let mut lin: Option<(QuadSurd, QuadSurd, QuadSurd)> = None;
            for item in items {
                if item.free_symbols().is_empty() {
                    let c = canon(item).ok()?;
                    let s = QuadSurd::try_from_expr(&c).ok()??;
                    coeff = coeff.checked_mul(&s).ok()?;
                } else if lin.is_none() {
                    lin = Some(extract_surd_linear_expr(item, vars)?);
                } else {
                    return None;
                }
            }
            let (a, b, c) = lin?;
            Some((
                a.checked_mul(&coeff).ok()?,
                b.checked_mul(&coeff).ok()?,
                c.checked_mul(&coeff).ok()?,
            ))
        }
        _ => None,
    }
}

/// Solves `{eq1, eq2}` by isolating `pivot = g(other)` from one equation and solving
/// the substituted univariate equation via the verified solver pipeline.
fn solve_isolated_subst(rows: &[Expr], vars: &[SymbolId; 2]) -> Option<KernelOutcome> {
    for (idx, row) in rows.iter().enumerate() {
        for &(p_idx, o_idx) in &[(0, 1), (1, 0)] {
            let pivot = &vars[p_idx];
            let other = &vars[o_idx];
            let Some(g) = isolate_var_expr(row, pivot) else {
                continue;
            };
            let target = &rows[1 - idx];
            let raw_reduced = substitute(target, pivot, &g);
            if matches!(raw_reduced, Expr::System(_)) {
                continue;
            }
            let reduced = canon(&raw_reduced).ok()?;
            let Ok(sub_sol) = crate::solve(&reduced, &Opts::new().with_target_var(other.clone()))
            else {
                continue;
            };
            if sub_sol.confidence != Confidence::Proved || sub_sol.steps.len() > 32 {
                continue;
            }
            let Some(tuples) = recover_isolated_tuples(&sub_sol.answer, pivot, other, &g, rows)
            else {
                continue;
            };
            let reduced_prob = sub_sol.problem.clone();
            let guards = sub_sol.domain.constraints.iter().cloned().collect();
            let subproof = SubProof {
                role: SubProofRole::ReducedEquation,
                problem: sub_sol.problem,
                method: sub_sol.method,
                target_vars: sub_sol.target_vars,
                domain: sub_sol.domain,
                steps: sub_sol.steps,
                answer: sub_sol.answer,
                confidence: sub_sol.confidence,
            };
            return Some(build_subst_outcome(
                reduced_prob,
                other,
                subproof,
                guards,
                vars,
                tuples,
            ));
        }
    }
    None
}

/// Isolates `pivot` as `pivot = g(other)` when `row` is linear in `pivot` with a nonzero rational
/// coefficient and `pivot` does not occur inside any nonlinear/function subterm of `row`.
pub(crate) fn isolate_var_expr(row: &Expr, pivot: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let (coeff, rest) = split_linear_in(&diff, pivot)?;
    if coeff.is_zero() || rest.free_symbols().contains(pivot) {
        return None;
    }
    let scale = Rat::zero()
        .checked_sub(&Rat::one())
        .ok()?
        .checked_div(&coeff)
        .ok()?;
    let isolated = if scale.is_one() {
        rest
    } else {
        Expr::mul(vec![super::poly_extract::rat_expr(&scale), rest])
    };
    canon(&isolated).ok()
}

fn split_linear_in(expr: &Expr, pivot: &SymbolId) -> Option<(Rat, Expr)> {
    if !expr.free_symbols().contains(pivot) {
        return Some((Rat::zero(), expr.clone()));
    }
    match expr {
        Expr::Symbol(s) if s == pivot => Some((Rat::one(), Expr::int(0))),
        Expr::Add(items) => {
            let mut coeff = Rat::zero();
            let mut rest = Vec::new();
            for item in items {
                let (c, r) = split_linear_in(item, pivot)?;
                coeff = coeff.checked_add(&c).ok()?;
                if r != Expr::int(0) {
                    rest.push(r);
                }
            }
            let r_expr = match rest.len() {
                0 => Expr::int(0),
                1 => rest.remove(0),
                _ => Expr::add(rest),
            };
            Some((coeff, r_expr))
        }
        Expr::Mul(items) => {
            let mut rat = Rat::one();
            let mut lin: Option<(Rat, Expr)> = None;
            for item in items {
                if !item.free_symbols().contains(pivot) {
                    rat = rat.checked_mul(&crate::canon::eval::as_rat(item)?).ok()?;
                } else if lin.is_none() {
                    lin = Some(split_linear_in(item, pivot)?);
                } else {
                    return None;
                }
            }
            let (c, r) = lin?;
            let scaled_r = if r == Expr::int(0) {
                Expr::int(0)
            } else {
                Expr::mul(vec![super::poly_extract::rat_expr(&rat), r])
            };
            Some((c.checked_mul(&rat).ok()?, scaled_r))
        }
        Expr::Func(FuncKind::Abs | FuncKind::Sqrt | FuncKind::Root, _) => None,
        _ => None,
    }
}

fn recover_isolated_tuples(
    answer: &Answer,
    pivot: &SymbolId,
    other: &SymbolId,
    g: &Expr,
    rows: &[Expr],
) -> Option<Vec<Tuple>> {
    let roots = match answer {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => return Some(Vec::new()),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => roots,
        _ => return None,
    };
    let mut set = BTreeSet::new();
    for root in roots {
        let p_raw = substitute(g, other, &root.expr);
        let p_val = canon(&p_raw).ok()?;
        let mut tuple = Tuple::new();
        tuple.insert(pivot.clone(), p_val);
        tuple.insert(other.clone(), root.expr.clone());
        if rows.iter().all(|row| tuple_satisfies(row, &tuple)) {
            set.insert(tuple);
        }
    }
    (set.len() <= 8).then(|| set.into_iter().collect())
}

pub(super) fn tuple_satisfies(row: &Expr, tuple: &Tuple) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return false;
    };
    let mut ls = l.as_ref().clone();
    let mut rs = r.as_ref().clone();
    for (k, v) in tuple {
        ls = substitute(&ls, k, v);
        rs = substitute(&rs, k, v);
    }
    let lv = crate::verify::constant_expr_surd(&ls);
    let rv = crate::verify::constant_expr_surd(&rs);
    lv.zip(rv).is_some_and(|(a, b)| a == b)
}

fn build_subst_outcome(
    reduced: Expr,
    other: &SymbolId,
    subproof: SubProof,
    guards: Vec<crate::ast::Constraint>,
    vars: &[SymbolId; 2],
    tuples: Vec<Tuple>,
) -> KernelOutcome {
    let mut main = outcome(
        reduced.clone(),
        Obligation::NonlinearSystemProof,
        None,
        Vec::new(),
    );
    main.guards = guards;
    main.step.kind = StepKind::Transform;
    main.step.rule = Some("sys_nonlinear_subst");

    let mut solve_step = outcome(
        reduced.clone(),
        Obligation::NonlinearSystemProof,
        None,
        vec![Expr::Symbol(other.clone())],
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
        let mut back = outcome(reduced, Obligation::NonlinearSystemProof, None, Vec::new()).step;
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
