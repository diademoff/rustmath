//! Textbook multi-step and cascade coverage for the four M3 limit methods.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, CalcKind, Confidence, DivergenceKind, Expr, IndeterminateForm, LimitStepKind, MethodId,
    Obligation, Opts, Solution, Step, StepDetail,
};
use math_core::{canon, parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str, opts: &Opts) -> Solution {
    let solution = solve(&expr(input), opts).unwrap();
    assert!(
        verify(&solution).passed(),
        "verification failed for {input}"
    );
    solution
}

fn answer(solution: &Solution) -> Expr {
    match &solution.answer {
        Answer::Expr(value) => value.clone(),
        other => panic!("expected expression answer, got {other:?}"),
    }
}

fn assert_value(solution: &Solution, expected: &str) {
    let expected = canon(&expr(expected)).unwrap();
    let actual = canon(&answer(solution)).unwrap();
    assert_eq!(actual, expected);
}

fn step_kinds(solution: &Solution) -> Vec<&'static str> {
    solution
        .steps
        .iter()
        .filter_map(|step| match &step.obligation {
            Obligation::LimitStep { kind } => Some(match kind {
                LimitStepKind::LHopital => "lhopital",
                LimitStepKind::ExpLogLift => "exp_log_lift",
                LimitStepKind::Algebraic => "algebraic",
                _ => "other",
            }),
            _ => None,
        })
        .collect()
}

fn first_detail_line(step: &Step) -> Option<&math_core::ast::CalcLine> {
    match step.detail.as_ref()? {
        StepDetail::Calculations(lines) => lines.first(),
        _ => None,
    }
}

fn assert_form(step: &Step, form: IndeterminateForm) {
    let line = first_detail_line(step).expect("indeterminate detail");
    assert!(matches!(
        line.kind,
        CalcKind::Limit {
            indeterminate: Some(_)
        }
    ));
    assert!(matches!(
        line.kind,
        CalcKind::Limit {
            indeterminate: Some(value)
        } if value == form
    ));
}

#[test]
fn direct_limit_is_one_conclusion_with_args() {
    let solution = solved("{lim({x},{2},{3*x^2-5*x+1})}", &Opts::new());
    assert_eq!(solution.method, MethodId::LimitDirect);
    assert_eq!(solution.steps.len(), 1);
    let step = &solution.steps[0];
    assert!(matches!(step.obligation, Obligation::LimitCheck));
    assert_eq!(step.rule.as_str(), "limit_direct");
    assert!(!step.args.is_empty());
    assert!(step.detail.is_some());
    assert!(solution.alternatives.is_empty());
    assert_value(&solution, "{3}");
}

#[test]
fn factor_and_cancel_zero_over_zero() {
    for (input, value) in [
        ("{lim({x},{2},{frac({x^2+4*x-12},{x^2-2*x})})}", "{4}"),
        ("{lim({x},{1},{frac({x^3-1},{x-1})})}", "{3}"),
    ] {
        let solution = solved(input, &Opts::new());
        assert_eq!(solution.method, MethodId::LimitAlgebraic);
        assert!(solution.steps.len() >= 2);
        assert_eq!(solution.steps[0].rule.as_str(), "limit_factor");
        assert_form(&solution.steps[0], IndeterminateForm::ZeroOverZero);
        assert!(
            solution
                .steps
                .iter()
                .any(|step| step.rule.as_str() == "limit_cancel_factor")
        );
        assert!(matches!(
            solution.steps.last().unwrap().obligation,
            Obligation::LimitCheck
        ));
        assert_eq!(solution.confidence, Confidence::Proved);
        assert_value(&solution, value);
    }
}

#[test]
fn radical_conjugate_zero_over_zero() {
    let solution = solved("{lim({x},{0},{frac({root2({9+x})-3},{x})})}", &Opts::new());
    assert_eq!(solution.method, MethodId::LimitAlgebraic);
    assert!(solution.steps.len() >= 2);
    assert_eq!(solution.steps[0].rule.as_str(), "limit_conjugate");
    assert_form(&solution.steps[0], IndeterminateForm::ZeroOverZero);
    assert_value(&solution, "{frac({1},{6})}");
}

#[test]
fn rational_infinity_divides_by_highest_power() {
    let solution = solved(
        "{lim({x},{inf},{frac({3*x^2-2*x+1},{5*x^2+4})})}",
        &Opts::new(),
    );
    assert_eq!(solution.method, MethodId::LimitAlgebraic);
    assert!(solution.steps.len() >= 2);
    assert_eq!(solution.steps[0].rule.as_str(), "limit_divide_power");
    assert_form(&solution.steps[0], IndeterminateForm::InfinityOverInfinity);
    assert_value(&solution, "{frac({3},{5})}");
}

#[test]
fn taylor_exp_log_lift_for_one_to_infinity() {
    let solution = solved("{lim({x},{inf},{(1+frac({2},{x}))^x})}", &Opts::new());
    assert_eq!(solution.method, MethodId::LimitTaylor);
    assert_eq!(step_kinds(&solution), vec!["exp_log_lift"]);
    assert_eq!(solution.steps[0].rule.as_str(), "limit_exp_log_lift");
    assert_form(&solution.steps[0], IndeterminateForm::OneToInfinity);
    assert_value(&solution, "{\\e^2}");
}

#[test]
fn lhopital_takes_multiple_rounds_at_infinity() {
    let solution = solved("{lim({x},{inf},{frac({\\e^x},{x^2})})}", &Opts::new());
    assert_eq!(solution.method, MethodId::LimitLHopital);
    assert_eq!(
        solution.answer,
        Answer::Diverges {
            kind: DivergenceKind::PosInfinity
        }
    );
    assert_eq!(
        step_kinds(&solution)
            .iter()
            .filter(|k| **k == "lhopital")
            .count(),
        2
    );
    assert!(matches!(
        solution.steps.last().unwrap().obligation,
        Obligation::LimitCheck
    ));
}

#[test]
fn lhopital_takes_two_finite_rounds() {
    let solution = solved(
        "{lim({x},{0},{frac({1-cos({x})},{x^2})})}",
        &Opts::new().with_method(MethodId::LimitLHopital),
    );
    assert_eq!(solution.confidence, Confidence::Proved);
    assert_eq!(
        step_kinds(&solution)
            .iter()
            .filter(|k| **k == "lhopital")
            .count(),
        2
    );
    assert_value(&solution, "{frac({1},{2})}");
}

#[test]
fn finite_taylor_diagnoses_the_indeterminate_form() {
    let solution = solved(
        "{lim({x},{0},{frac({sin({3*x})},{x})})}",
        &Opts::new().with_method(MethodId::LimitTaylor),
    );
    assert_eq!(solution.steps.len(), 2);
    assert_eq!(solution.steps[0].rule.as_str(), "limit_indeterminate");
    assert_form(&solution.steps[0], IndeterminateForm::ZeroOverZero);
    assert_eq!(solution.steps[1].rule.as_str(), "limit_taylor");
    assert_eq!(solution.confidence, Confidence::Proved);
    assert_value(&solution, "{3}");
}

#[test]
fn one_sided_poles_stay_on_direct_substitution() {
    let right = solved("{lim_right({x},{2},{frac({1},{x-2})})}", &Opts::new());
    assert_eq!(right.method, MethodId::LimitDirect);
    assert_eq!(right.steps.len(), 1);
    assert_eq!(
        right.answer,
        Answer::Diverges {
            kind: DivergenceKind::PosInfinity
        }
    );
    let both = solved("{lim({x},{0},{frac({1},{x})})}", &Opts::new());
    assert_eq!(
        both.answer,
        Answer::Diverges {
            kind: DivergenceKind::DoesNotExist
        }
    );
}

#[test]
fn indeterminate_limits_collect_all_proved_alternatives() {
    let solution = solved("{lim({x},{2},{frac({x^2-4},{x-2})})}", &Opts::new());
    assert_eq!(solution.method, MethodId::LimitAlgebraic);
    let methods: Vec<MethodId> = solution.alternatives.iter().map(|alt| alt.method).collect();
    assert_eq!(
        methods,
        vec![MethodId::LimitLHopital, MethodId::LimitTaylor]
    );
    for alternative in &solution.alternatives {
        assert_eq!(alternative.confidence, Confidence::Proved);
        assert!(!alternative.steps.is_empty());
    }
    assert_value(&solution, "{4}");
}

#[test]
fn lhopital_primary_keeps_taylor_as_alternative() {
    let solution = solved("{lim({x},{0},{frac({sin({3*x})},{x})})}", &Opts::new());
    assert_eq!(solution.method, MethodId::LimitLHopital);
    assert_eq!(solution.alternatives.len(), 1);
    assert_eq!(solution.alternatives[0].method, MethodId::LimitTaylor);
    assert_eq!(solution.alternatives[0].confidence, Confidence::Proved);
    assert_value(&solution, "{3}");
}

#[test]
fn non_indeterminate_and_preview_stop_early() {
    let direct = solved("{lim({x},{2},{3*x^2-5*x+1})}", &Opts::new());
    assert!(direct.alternatives.is_empty());
    let input = "{lim({x},{2},{frac({x^2-4},{x-2})})}";
    let full = solved(input, &Opts::new());
    let preview = solved(input, &Opts::new().with_preview_only(true));
    assert!(preview.alternatives.is_empty());
    assert_eq!(preview.method, full.method);
    assert_eq!(preview.answer, full.answer);
}

#[test]
fn radical_conjugate_infinity_limits_are_proved_with_steps() {
    for (input, expected) in [
        ("{lim({x},{inf},{root2({x^2+5*x})-x})}", "{frac({5},{2})}"),
        (
            "{lim({x},{inf},{root2({4*x^2+6*x+1})-2*x+3})}",
            "{frac({9},{2})}",
        ),
        ("{lim({x},{-inf},{root2({x^2+5*x})+x})}", "{frac({-5},{2})}"),
        ("{lim({x},{inf},{root2({x^2+5*x})-root2({x^2+x})})}", "{2}"),
        (
            "{lim({x},{inf},{root2({2*x^2+3*x})-root2({2*x^2-x})})}",
            "{root2({2})}",
        ),
    ] {
        let solution = solved(input, &Opts::new());
        assert_eq!(solution.method, MethodId::LimitAlgebraic);
        assert_eq!(solution.confidence, Confidence::Proved);
        assert_eq!(solution.steps.len(), 2);
        assert_eq!(solution.steps[0].rule.as_str(), "limit_conjugate");
        assert_form(&solution.steps[0], IndeterminateForm::InfinityMinusInfinity);
        assert_value(&solution, expected);
    }

    let diverging = solved("{lim({x},{inf},{root2({x^2+5*x})+x})}", &Opts::new());
    assert_eq!(diverging.confidence, Confidence::Proved);
    assert_eq!(
        diverging.answer,
        Answer::Diverges {
            kind: DivergenceKind::PosInfinity
        }
    );
}

#[test]
fn radical_conjugate_infinity_rejects_forged_answer_and_zero_denominator() {
    let mut forged = solved("{lim({x},{inf},{root2({x^2+5*x})-x})}", &Opts::new());
    forged.answer = Answer::Expr(Expr::int(3));
    forged.steps.last_mut().unwrap().after = Expr::int(3);
    assert!(!verify(&forged).passed());

    let mut zero_den = solved("{lim({x},{inf},{root2({x^2+5*x})-x})}", &Opts::new());
    let bad_before = expr("{lim({x},{inf},{root2({x^2})+x})}");
    let bad_after = expr("{lim({x},{inf},{frac({0},{root2({x^2})-x})})}");
    zero_den.problem = bad_before.clone();
    zero_den.steps[0].before = bad_before;
    zero_den.steps[0].after = bad_after;
    assert!(!verify(&zero_den).passed());
}
