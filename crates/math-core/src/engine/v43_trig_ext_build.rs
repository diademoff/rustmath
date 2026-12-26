//! Verified `Solution` builders for extended trigonometric solving.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, Interval, MethodId, Obligation,
    PeriodicFamily, PeriodicInterval, Report, Root, RuleId, Solution, Step, SymbolId,
    VerifyFailure,
};
use crate::canon::canon;
use crate::verify::verify;

use super::common::{Family, fresh_param, period_expr};
use super::eval::intrinsic_domain;

/// Verifies a solution, downgrading `Proved` -> `Numeric` only on `FalseProvedDowngrade`.
pub(super) fn finalize_verified(mut sol: Solution) -> Option<(Solution, Report)> {
    let report = verify(&sol);
    if report.passed() {
        return Some((sol, report));
    }
    let only_down = report
        .cross_step_failures
        .iter()
        .all(|f| *f == VerifyFailure::FalseProvedDowngrade)
        && report.step_reports.iter().all(|sr| {
            sr.failure.is_none() || sr.failure == Some(VerifyFailure::FalseProvedDowngrade)
        });
    if only_down {
        sol.confidence = Confidence::Numeric;
        sol.steps
            .iter_mut()
            .for_each(|s| s.confidence = Confidence::Numeric);
        let rep_n = verify(&sol);
        if rep_n.passed() {
            return Some((sol, rep_n));
        }
    }
    None
}

pub(super) fn build_periodic_sol(
    input: &Expr,
    var: &SymbolId,
    fams: &[Family],
    rule: &'static str,
    conf: Confidence,
) -> Solution {
    if fams.is_empty() {
        return build_no_sol(input, var, "trig_bounded_contradiction", conf);
    }
    let param = fresh_param("k", input);
    let families = fams
        .iter()
        .map(|f| PeriodicFamily {
            base: canon(&f.base).unwrap_or_else(|_| f.base.clone()),
            period: canon(&period_expr(&f.period)).unwrap_or_else(|_| period_expr(&f.period)),
            param: param.clone(),
        })
        .collect();
    mk_sol(
        input,
        vec![var.clone()],
        MethodId::TrigEquation,
        Answer::PeriodicSet {
            var: var.clone(),
            families,
            completeness: Completeness::Complete,
        },
        Obligation::TrigEquationProof,
        rule,
        conf,
    )
}

pub(super) fn build_roots_sol(
    input: &Expr,
    var: &SymbolId,
    roots: Vec<Expr>,
    rule: &'static str,
    conf: Confidence,
) -> Solution {
    if roots.is_empty() {
        return build_no_sol(input, var, "trig_bounded_contradiction", conf);
    }
    let ans = Answer::RootSet {
        roots: roots
            .into_iter()
            .map(|e| Root {
                expr: canon(&e).unwrap_or(e),
                multiplicity: 1,
            })
            .collect(),
        completeness: Completeness::Complete,
    };
    mk_sol(
        input,
        vec![var.clone()],
        MethodId::TrigEquation,
        ans,
        Obligation::RootIsolation { degree: 1 },
        rule,
        conf,
    )
}

pub(super) fn build_no_sol(
    input: &Expr,
    var: &SymbolId,
    rule: &'static str,
    conf: Confidence,
) -> Solution {
    let ob = if matches!(input, Expr::System(_)) {
        Obligation::NonlinearSystemProof
    } else {
        Obligation::NoSolutionProof
    };
    mk_sol(
        input,
        vec![var.clone()],
        MethodId::TrigEquation,
        Answer::NoSolution {
            base_set: BaseSet::Real,
        },
        ob,
        rule,
        conf,
    )
}

pub(super) fn build_periodic_ineq_sol(
    input: &Expr,
    var: &SymbolId,
    intervals: Vec<PeriodicInterval>,
    rule: &'static str,
    conf: Confidence,
) -> Solution {
    if intervals.is_empty() {
        return build_no_sol(input, var, "trig_bounded_contradiction", conf);
    }
    mk_sol(
        input,
        vec![var.clone()],
        MethodId::TrigInequality,
        Answer::PeriodicIntervalSet {
            var: var.clone(),
            intervals,
        },
        Obligation::TrigInequalityProof,
        rule,
        conf,
    )
}

pub(super) fn build_interval_sol(
    input: &Expr,
    var: &SymbolId,
    intervals: Vec<Interval>,
    rule: &'static str,
    conf: Confidence,
) -> Solution {
    if intervals.is_empty() {
        return build_no_sol(input, var, "trig_bounded_contradiction", conf);
    }
    mk_sol(
        input,
        vec![var.clone()],
        MethodId::TrigInequality,
        Answer::IntervalSet {
            var: var.clone(),
            intervals,
        },
        Obligation::IntervalSignProof,
        rule,
        conf,
    )
}

pub(super) fn build_sys_sol(
    input: &Expr,
    vars: Vec<SymbolId>,
    tuples: Vec<BTreeMap<SymbolId, Expr>>,
    rule: &'static str,
    conf: Confidence,
) -> Solution {
    if tuples.is_empty() {
        return build_sys_no_sol(input, vars, conf);
    }
    mk_sol(
        input,
        vars.clone(),
        MethodId::SystemNonlinear,
        Answer::SolutionTuples {
            vars,
            tuples,
            completeness: Completeness::Complete,
        },
        Obligation::NonlinearSystemProof,
        rule,
        conf,
    )
}

pub(super) fn build_sys_no_sol(input: &Expr, vars: Vec<SymbolId>, conf: Confidence) -> Solution {
    mk_sol(
        input,
        vars,
        MethodId::SystemNonlinear,
        Answer::NoSolution {
            base_set: BaseSet::Real,
        },
        Obligation::NonlinearSystemProof,
        "trig_sys_no_solution",
        conf,
    )
}

fn mk_sol(
    input: &Expr,
    target_vars: Vec<SymbolId>,
    method: MethodId,
    answer: Answer,
    obligation: Obligation,
    rule: &'static str,
    confidence: Confidence,
) -> Solution {
    let domain = intrinsic_domain(input);
    let step = Step::conclusion(
        RuleId::new(rule),
        input.clone(),
        input.clone(),
        obligation,
        confidence,
        Vec::new(),
    );
    Solution {
        problem: input.clone(),
        method,
        target_vars,
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain,
        confidence,
        alternative_eligible_count: 1,
    }
}
