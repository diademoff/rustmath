//! Regression tests for oracle review findings: binder leaks, alternative parity,
//! vacuous plants and alternative-answer checks.

#![forbid(unsafe_code)]

mod oracle_support;

use math_core::ast::{Answer, Expr, LimitDir, SymbolId};
use oracle_support::{
    TestResult, case, roots, solve_protocol, verdict, verdict_full, verdict_with,
};
use seedgen::oracle_check::{MismatchCode, RenderedCard};
use seedgen::oracle_leak::expr_has_x;
use seedgen::truth::{AnswerKind, ExpectedOutcome, ParamCase, PlantedRoot, PlantedTruth};

const QUAD: &str = "{x^2-5*x+6=0}";

fn solved_roots() -> ExpectedOutcome {
    ExpectedOutcome::Solved(AnswerKind::RootSet)
}

fn limit_over_x() -> Expr {
    Expr::Limit {
        body: Box::new(Expr::sym("x")),
        var: Some(SymbolId::new("x")),
        point: Box::new(Expr::int(0)),
        dir: LimitDir::Both,
    }
}

#[test]
fn binder_bound_x_is_a_leak() -> TestResult {
    assert!(expr_has_x(&limit_over_x()));
    assert!(
        limit_over_x().free_symbols().is_empty(),
        "premise: free_symbols drops binders"
    );
    let mut on_t = case("{t^2-5*t+6=0}", solved_roots(), roots(&[2.0, 3.0]));
    on_t.var = Some("t");
    assert_eq!(verdict(&on_t)?, None);
    let in_args = verdict_with(&on_t, |s| {
        if let Some(step) = s.steps.first_mut() {
            step.args.push(limit_over_x());
        }
    })?;
    assert_eq!(in_args, Some(MismatchCode::VarLeak));
    let in_targets = verdict_with(&on_t, |s| s.target_vars.push(SymbolId::new("x")))?;
    assert_eq!(in_targets, Some(MismatchCode::VarLeak));
    Ok(())
}

#[test]
fn alternative_cards_need_ru_en_parity() -> TestResult {
    let good = case(QUAD, solved_roots(), roots(&[2.0, 3.0]));
    let solution = solve_protocol(QUAD, &good.opts)?;
    assert!(
        !solution.alternatives.is_empty(),
        "premise: quadratic has alternatives"
    );
    let dropped_alt = verdict_full(
        &good,
        |_| {},
        |v| {
            v.en_alts.pop();
        },
    )?;
    assert_eq!(dropped_alt, Some(MismatchCode::StepParity));
    let dropped_both_alts = verdict_full(
        &good,
        |_| {},
        |v| {
            v.ru_alts.pop();
            v.en_alts.pop();
        },
    )?;
    assert_eq!(dropped_both_alts, Some(MismatchCode::StepParity));
    let dropped_step = verdict_full(
        &good,
        |_| {},
        |v| {
            if let Some(alt) = v.en_alts.first_mut() {
                alt.steps.pop();
            }
        },
    )?;
    assert_eq!(dropped_step, Some(MismatchCode::StepParity));
    let nan_alt = verdict_full(
        &good,
        |_| {},
        |v| {
            if let Some(alt) = v.ru_alts.first_mut() {
                *alt = RenderedCard {
                    steps: alt.steps.clone(),
                    answer: "NaN",
                };
            }
        },
    )?;
    assert_eq!(nan_alt, Some(MismatchCode::NanAnswer));
    Ok(())
}

#[test]
fn alternative_answers_are_checked_against_truth() -> TestResult {
    let good = case(QUAD, solved_roots(), roots(&[2.0, 3.0]));
    let corrupted = verdict_with(&good, |s| {
        if let Some(Answer::RootSet { roots, .. }) =
            s.alternatives.first_mut().map(|a| &mut a.answer)
            && let Some(r) = roots.last_mut()
        {
            r.expr = Expr::int(7);
        }
    })?;
    assert_eq!(corrupted, Some(MismatchCode::Value));
    Ok(())
}

#[test]
fn vacuous_and_malformed_plants_are_rejected() -> TestResult {
    let shape = Some(MismatchCode::TruthShape);
    let structural = case(QUAD, solved_roots(), PlantedTruth::StructuralOnly);
    assert_eq!(verdict(&structural)?, shape);
    let descending = case(QUAD, solved_roots(), roots(&[3.0, 2.0]));
    assert_eq!(verdict(&descending)?, shape);
    let empty_roots = case(QUAD, solved_roots(), roots(&[]));
    assert_eq!(verdict(&empty_roots)?, shape);
    let no_probes = case(
        "{x^2-4<0}",
        ExpectedOutcome::Solved(AnswerKind::IntervalSet),
        PlantedTruth::Inequality {
            probes: Vec::new(),
            boundaries: vec![(-2.0, false), (2.0, false)],
        },
    );
    assert_eq!(verdict(&no_probes)?, shape);
    let inner = ParamCase {
        param_value: 1.0,
        expected: solved_roots(),
        truth: Box::new(PlantedTruth::StructuralOnly),
    };
    let mut param = case(
        "{a*x=2}",
        ExpectedOutcome::Solved(AnswerKind::Conditional),
        PlantedTruth::Parametric {
            param: "a",
            cases: vec![inner],
        },
    );
    param.opts.target_var = Some("x".to_owned());
    assert_eq!(verdict(&param)?, shape);
    let single = PlantedTruth::Roots(vec![PlantedRoot {
        value: 2.0,
        multiplicity: None,
    }]);
    assert_eq!(single.shape_error(solved_roots()), None);
    Ok(())
}
