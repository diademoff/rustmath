//! Shared AST substitution, sub-proof, and solution-builder helpers for
//! v4.3.0 system routes.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, MethodId, Obligation, Opts, Root,
    RuleId, Solution, Step, StepDetail, StepKind, SubProof, SubProofRole, SymbolId,
};
use crate::canon::canon;

use super::eval::exact_eq_holds;
use super::guards::collect_intrinsic_guards;

pub(super) type Tuple = BTreeMap<SymbolId, Expr>;

/// Simultaneous substitution of `bindings` into `expr`.
pub(super) fn sub_expr(expr: &Expr, bindings: &Tuple) -> Expr {
    match expr {
        Expr::Symbol(s) => bindings.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| sub_expr(x, bindings)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| sub_expr(x, bindings)).collect()),
        Expr::Pow(b, e) => Expr::pow(sub_expr(b, bindings), sub_expr(e, bindings)),
        Expr::Func(k, args) => Expr::func(*k, args.iter().map(|a| sub_expr(a, bindings)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, sub_expr(l, bindings), sub_expr(r, bindings)),
        Expr::System(items) => Expr::system(items.iter().map(|x| sub_expr(x, bindings)).collect()),
        Expr::FuncCall { name, order, args } => Expr::func_call(
            name.clone(),
            *order,
            args.iter().map(|a| sub_expr(a, bindings)).collect(),
        ),
        _ => expr.clone(),
    }
}

/// Substitutes a single variable `var -> value` in `expr`.
pub(super) fn sub_one(expr: &Expr, var: &SymbolId, value: &Expr) -> Expr {
    let map = BTreeMap::from([(var.clone(), value.clone())]);
    sub_expr(expr, &map)
}

/// Converts a verified sub-solution into a `SubProof` with role `SystemEliminated`.
pub(super) fn subproof_from(sol: Solution) -> SubProof {
    SubProof {
        role: SubProofRole::SystemEliminated,
        problem: sol.problem,
        method: sol.method,
        target_vars: sol.target_vars,
        domain: sol.domain,
        steps: sol.steps,
        answer: sol.answer,
        confidence: sol.confidence,
    }
}

/// Solves an auxiliary sub-problem via `api::solve_with_report`, requiring `Proved`.
pub(super) fn solve_sub_clean(prob: &Expr, opts: &Opts) -> Option<Solution> {
    let sub_opts = Opts::new()
        .with_max_steps(opts.max_steps())
        .with_preview_only(true);
    let (sol, report) = super::super::api::solve_with_report(prob, &sub_opts).ok()?;
    (report.passed() && sol.confidence == Confidence::Proved).then_some(sol)
}

/// Solves a 1-variable auxiliary equation/inequality with an explicit target variable.
pub(super) fn solve_sub_var(prob: &Expr, var: &SymbolId, opts: &Opts) -> Option<Solution> {
    let sub_opts = Opts::new()
        .with_target_var(var.clone())
        .with_max_steps(opts.max_steps())
        .with_preview_only(true);
    let (sol, report) = super::super::api::solve_with_report(prob, &sub_opts).ok()?;
    (report.passed() && sol.confidence == Confidence::Proved).then_some(sol)
}

/// Extracts complete solution tuples for `vars` from a proved sub-solution answer.
pub(super) fn extract_tuples(ans: &Answer, vars: &[SymbolId]) -> Option<Vec<Tuple>> {
    match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } if vars.len() == 1 => Some(
            roots
                .iter()
                .map(|r| BTreeMap::from([(vars[0].clone(), r.expr.clone())]))
                .collect(),
        ),
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness: Completeness::Complete,
        } if free_vars.is_empty() => {
            let mut t = Tuple::new();
            for v in vars {
                t.insert(v.clone(), assignments.get(v)?.clone());
            }
            Some(vec![t])
        }
        Answer::SolutionTuples {
            vars: avars,
            tuples,
            completeness: Completeness::Complete,
        } if avars.len() == vars.len() && vars.iter().all(|v| avars.contains(v)) => {
            Some(tuples.clone())
        }
        _ => None,
    }
}

/// Builds a `NonlinearSystemProof` solution for multi-variable tuples or `NoSolution`.
pub(super) fn build_tuple_solution(
    input: &Expr,
    vars: Vec<SymbolId>,
    tuples: Vec<Tuple>,
    mut domain: Domain,
    rule: &str,
    args: Vec<Expr>,
    detail: Option<StepDetail>,
) -> Solution {
    collect_intrinsic_guards(input, &mut domain);
    let deduped = dedup_tuples(tuples, &vars);
    let answer = if deduped.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::SolutionTuples {
            vars: vars.clone(),
            tuples: deduped,
            completeness: Completeness::Complete,
        }
    };
    wrap_solution(
        input,
        vars,
        answer,
        Obligation::NonlinearSystemProof,
        domain,
        rule,
        args,
        detail,
    )
}

/// Builds a 1-variable `RootSet` or `NoSolution` solution.
pub(super) fn build_root_solution(
    input: &Expr,
    var: SymbolId,
    roots: Vec<Expr>,
    mut domain: Domain,
    rule: &str,
    args: Vec<Expr>,
    detail: Option<StepDetail>,
) -> Solution {
    collect_intrinsic_guards(input, &mut domain);
    let deduped = dedup_roots(roots);
    let (obligation, answer) = if deduped.is_empty() {
        (
            Obligation::NoSolutionProof,
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        )
    } else {
        let deg = u8::try_from(deduped.len().clamp(1, 6)).unwrap_or(6);
        let root_items = deduped
            .into_iter()
            .map(|expr| Root {
                expr,
                multiplicity: 1,
            })
            .collect();
        (
            Obligation::RootIsolation { degree: deg },
            Answer::RootSet {
                roots: root_items,
                completeness: Completeness::Complete,
            },
        )
    };
    wrap_solution(
        input,
        vec![var],
        answer,
        obligation,
        domain,
        rule,
        args,
        detail,
    )
}

#[allow(clippy::too_many_arguments)]
fn wrap_solution(
    input: &Expr,
    vars: Vec<SymbolId>,
    answer: Answer,
    obligation: Obligation,
    domain: Domain,
    rule: &str,
    args: Vec<Expr>,
    detail: Option<StepDetail>,
) -> Solution {
    let step = Step {
        rule: RuleId::new(rule),
        before: input.clone(),
        after: input.clone(),
        kind: StepKind::Conclusion,
        obligation,
        confidence: Confidence::Proved,
        args,
        detail,
        substeps: Vec::new(),
    };
    Solution {
        problem: input.clone(),
        method: MethodId::SystemNonlinear,
        target_vars: vars,
        steps: vec![step],
        answer,
        domain,
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 1,
    }
}

pub(super) fn dedup_tuples(tuples: Vec<Tuple>, vars: &[SymbolId]) -> Vec<Tuple> {
    let mut kept: Vec<Tuple> = Vec::new();
    for t in tuples {
        if t.len() != vars.len()
            || !vars.iter().all(|v| t.contains_key(v))
            || t.values().any(|v| !v.free_symbols().is_empty())
        {
            continue;
        }
        let dup = kept.iter().any(|prev| {
            vars.iter().all(|v| {
                prev.get(v)
                    .zip(t.get(v))
                    .is_some_and(|(a, b)| exact_eq_holds(a, b))
            })
        });
        if !dup {
            kept.push(t);
        }
    }
    kept.sort();
    kept
}

pub(super) fn dedup_roots(roots: Vec<Expr>) -> Vec<Expr> {
    let mut kept: Vec<Expr> = Vec::new();
    for r in roots {
        if !r.free_symbols().is_empty() {
            continue;
        }
        let norm = canon(&r).unwrap_or(r);
        if !kept.iter().any(|prev| exact_eq_holds(prev, &norm)) {
            kept.push(norm);
        }
    }
    kept.sort();
    kept
}

/// Replaces every exact occurrence of `target` in `expr` with `repl`.
pub(super) fn replace_exact(e: &Expr, target: &Expr, repl: &Expr) -> Expr {
    if e == target {
        return repl.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| replace_exact(c, target, repl)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| replace_exact(c, target, repl)).collect()),
        Expr::Pow(b, ex) => Expr::pow(
            replace_exact(b, target, repl),
            replace_exact(ex, target, repl),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|c| replace_exact(c, target, repl)).collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            replace_exact(l, target, repl),
            replace_exact(r, target, repl),
        ),
        _ => e.clone(),
    }
}

pub(super) fn diff_expr(l: &Expr, r: &Expr) -> Expr {
    Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])])
}

pub(super) fn mul_or_one(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
    }
}

pub(super) fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.abs()
}
