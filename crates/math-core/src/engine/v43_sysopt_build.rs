//! Verified `Solution` builders for `v43_sysopt`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, Interval, MethodId, Obligation,
    Report, Root, RuleId, Solution, Step, SymbolId,
};
use crate::verify::verify;

use super::common::Tuple;

fn collect_dom(input: &Expr, extra: Option<&Expr>) -> Domain {
    let mut dom = Domain::real();
    super::super::eval_where_v43::collect_intrinsic_domain(input, &mut dom);
    if let Some(e) = extra {
        super::super::eval_where_v43::collect_intrinsic_domain(e, &mut dom);
    }
    dom
}

pub(super) fn build_expr_sol(
    input: &Expr,
    val: Expr,
    args: Vec<Expr>,
    rule: &str,
    method: MethodId,
) -> Option<(Solution, Report)> {
    let step = Step::conclusion(
        RuleId::new(rule),
        input.clone(),
        val.clone(),
        Obligation::ExprIdentity,
        Confidence::Proved,
        args,
    );
    let sol = Solution {
        problem: input.clone(),
        method,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(val.clone()),
        alternatives: Vec::new(),
        domain: collect_dom(input, Some(&val)),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&sol);
    report.passed().then_some((sol, report))
}

pub(super) fn build_root_sol(
    input: &Expr,
    var: SymbolId,
    roots: Vec<Expr>,
    rule: &str,
    method: MethodId,
) -> Option<(Solution, Report)> {
    let (answer, obligation) = if roots.is_empty() {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        let deg = u8::try_from(roots.len().max(1)).unwrap_or(8);
        let rs = roots
            .into_iter()
            .map(|expr| Root {
                expr,
                multiplicity: 1,
            })
            .collect();
        (
            Answer::RootSet {
                roots: rs,
                completeness: Completeness::Complete,
            },
            Obligation::RootIsolation { degree: deg },
        )
    };
    let step = Step::conclusion(
        RuleId::new(rule),
        input.clone(),
        input.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    let sol = Solution {
        problem: input.clone(),
        method,
        target_vars: vec![var],
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: collect_dom(input, None),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&sol);
    report.passed().then_some((sol, report))
}

pub(super) fn build_untargeted_root_sol(
    input: &Expr,
    roots: Vec<Expr>,
    degree: u8,
    rule: &str,
    method: MethodId,
) -> Option<(Solution, Report)> {
    if roots.is_empty() {
        return None;
    }
    let rs = roots
        .into_iter()
        .map(|expr| Root {
            expr,
            multiplicity: 1,
        })
        .collect();
    let step = Step::conclusion(
        RuleId::new(rule),
        input.clone(),
        input.clone(),
        Obligation::RootIsolation {
            degree: degree.max(1),
        },
        Confidence::Proved,
        Vec::new(),
    );
    let sol = Solution {
        problem: input.clone(),
        method,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::RootSet {
            roots: rs,
            completeness: Completeness::Complete,
        },
        alternatives: Vec::new(),
        domain: collect_dom(input, None),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&sol);
    report.passed().then_some((sol, report))
}

pub(super) fn build_interval_sol(
    input: &Expr,
    var: SymbolId,
    ivs: Vec<Interval>,
    rule: &str,
) -> Option<(Solution, Report)> {
    let (answer, obligation, use_rule) = if ivs.is_empty() {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
            "ineq_system_empty",
        )
    } else {
        (
            Answer::IntervalSet {
                var: var.clone(),
                intervals: ivs,
            },
            Obligation::IntervalSignProof,
            rule,
        )
    };
    let step = Step::conclusion(
        RuleId::new(use_rule),
        input.clone(),
        input.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    let sol = Solution {
        problem: input.clone(),
        method: MethodId::InequalitySystem,
        target_vars: vec![var],
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: collect_dom(input, None),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&sol);
    report.passed().then_some((sol, report))
}

pub(super) fn build_untargeted_interval_sol(
    input: &Expr,
    var: SymbolId,
    ivs: Vec<Interval>,
    rule: &str,
) -> Option<(Solution, Report)> {
    if ivs.is_empty() {
        return None;
    }
    let step = Step::conclusion(
        RuleId::new(rule),
        input.clone(),
        input.clone(),
        Obligation::IntervalSignProof,
        Confidence::Proved,
        Vec::new(),
    );
    let sol = Solution {
        problem: input.clone(),
        method: MethodId::InequalitySystem,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::IntervalSet {
            var,
            intervals: ivs,
        },
        alternatives: Vec::new(),
        domain: collect_dom(input, None),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&sol);
    report.passed().then_some((sol, report))
}

pub(super) fn build_tuple_sol(
    input: &Expr,
    vars: Vec<SymbolId>,
    tuples: Vec<Tuple>,
    rule: &str,
    args: Vec<Expr>,
) -> Option<(Solution, Report)> {
    let answer = if tuples.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::SolutionTuples {
            vars: vars.clone(),
            tuples,
            completeness: Completeness::Complete,
        }
    };
    let step = Step::conclusion(
        RuleId::new(rule),
        input.clone(),
        input.clone(),
        Obligation::NonlinearSystemProof,
        Confidence::Proved,
        args,
    );
    let sol = Solution {
        problem: input.clone(),
        method: MethodId::SystemNonlinear,
        target_vars: vars,
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: collect_dom(input, None),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&sol);
    report.passed().then_some((sol, report))
}
