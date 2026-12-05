//! M4-09 end-to-end function-analysis coverage through solve and verify.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod m4_support;

use m4_support::*;
use math_core::ast::{AnalysisMode, Expr, ExtremumKind, MethodId, Opts, Parity, Unsupported};
use math_core::solve;

#[test]
fn function_parabola_study() {
    let problem = add(vec![pow(x(), 2), i(-1)]);
    let result = analysis(&problem, &func_opts());
    assert_eq!(result.var.as_str(), "x");
    assert_eq!(result.parity, Parity::Even);
    assert_eq!(result.x_intercepts, vec![i(-1), i(1)]);
    assert_eq!(result.y_intercept, Some(i(-1)));
    assert_eq!(result.critical_points, vec![i(0)]);
    assert_eq!(result.extrema.len(), 1);
    assert_eq!(result.extrema[0].kind, ExtremumKind::LocalMin);
    assert!(total_samples(&result) <= 200);
}

#[test]
fn function_cubic_odd_with_inflection() {
    let result = analysis(&pow(x(), 3), &func_opts());
    assert_eq!(result.parity, Parity::Odd);
    assert_eq!(result.critical_points, vec![i(0)]);
    assert_eq!(result.inflection_points, vec![i(0)]);
    assert!(result.extrema.is_empty());
}

#[test]
fn function_quartic_is_even_and_has_minimum() {
    let problem = add(vec![pow(x(), 4), mul(vec![i(-2), pow(x(), 2)])]);
    let result = analysis(&problem, &func_opts());
    assert_eq!(result.parity, Parity::Even);
    assert_eq!(result.extrema.len(), 3);
    assert!(
        result
            .extrema
            .iter()
            .any(|item| item.kind == ExtremumKind::LocalMax)
    );
    assert_eq!(result.inflection_points.len(), 2);
}

#[test]
fn function_reciprocal_domain_and_asymptotes() {
    let result = analysis(&frac(i(1), x()), &func_opts());
    assert_eq!(result.parity, Parity::Odd);
    assert_eq!(result.y_intercept, None);
    assert!(has_vertical(&result) && has_horizontal(&result));
    assert!(!result.graph_samples.is_empty());
}

#[test]
fn function_shifted_reciprocal_samples_avoid_pole() {
    let result = analysis(&frac(i(1), add(vec![x(), i(-1)])), &func_opts());
    assert!(has_vertical(&result) && has_horizontal(&result));
    assert!(!crosses(&result, 1));
}

#[test]
fn function_two_poles_sample_split() {
    let problem = frac(i(1), add(vec![pow(x(), 2), i(-1)]));
    let result = analysis(&problem, &func_opts());
    assert!(!crosses(&result, -1));
    assert!(!crosses(&result, 1));
}

#[test]
fn function_oblique_asymptote() {
    let problem = frac(add(vec![pow(x(), 2), i(1)]), x());
    let result = analysis(&problem, &func_opts());
    assert!(has_vertical(&result));
    assert!(has_oblique(&result));
}

#[test]
fn function_removable_point_keeps_domain_guard() {
    let problem = frac(add(vec![pow(x(), 2), i(-1)]), add(vec![x(), i(-1)]));
    let result = analysis(&problem, &func_opts());
    assert!(!result.domain.constraints.is_empty());
    assert_eq!(result.x_intercepts, vec![i(-1)]);
    assert_eq!(result.y_intercept, Some(i(1)));
    assert!(!crosses(&result, 1));
}

#[test]
fn function_radical_domain_and_zero() {
    let result = analysis(&sqrt(x()), &func_opts());
    assert!(!result.domain.constraints.is_empty());
    assert_eq!(result.x_intercepts, vec![i(0)]);
    assert_eq!(result.y_intercept, Some(i(0)));
    assert_eq!(result.parity, Parity::Neither);
}

#[test]
fn function_log_domain_and_pole() {
    let result = analysis(&ln(x()), &func_opts());
    assert!(!result.domain.constraints.is_empty());
    assert_eq!(result.x_intercepts, vec![i(1)]);
    assert_eq!(result.y_intercept, None);
    assert!(has_vertical(&result));
}

#[test]
fn function_trig_parity_and_intercept() {
    let result = analysis(&sin(x()), &func_opts());
    assert_eq!(result.parity, Parity::Neither);
    assert!(result.x_intercepts.is_empty());
    assert_eq!(result.y_intercept, None);
    assert!(result.asymptotes.is_empty());
}

#[test]
fn function_constant_numerator_has_no_intercepts() {
    let result = analysis(&frac(i(1), add(vec![pow(x(), 2), i(1)])), &func_opts());
    assert!(result.x_intercepts.is_empty());
    assert_eq!(result.y_intercept, Some(i(1)));
    assert!(has_horizontal(&result));
}

#[test]
fn function_forced_method_without_mode() {
    let opts = Opts::new().with_method(MethodId::FunctionAnalyze);
    let result = analysis(&pow(x(), 2), &opts);
    assert_eq!(result.parity, Parity::Even);
}

#[test]
fn function_equation_form_is_accepted() {
    let problem = eq(y(), add(vec![pow(x(), 2), i(-1)]));
    let result = analysis(&problem, &func_opts());
    assert_eq!(result.x_intercepts, vec![i(-1), i(1)]);
}

#[test]
fn function_forced_on_equation_is_rejected() {
    let problem = eq(add(vec![pow(x(), 2), i(-5), x()]), i(0));
    let error = solve(
        &problem,
        &Opts::new().with_method(MethodId::FunctionAnalyze),
    )
    .unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("method_problem_mismatch"));
}

#[test]
fn function_area_conflict() {
    let opts = Opts::new()
        .with_area_mode(true)
        .with_analysis_mode(AnalysisMode::FunctionProperties);
    let error = solve(&pow(x(), 2), &opts).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("area_m4_conflict"));
}

#[test]
fn function_deriv_order_conflict() {
    let opts = Opts::new()
        .with_deriv_order(1)
        .with_analysis_mode(AnalysisMode::FunctionProperties);
    let error = solve(&pow(x(), 2), &opts).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("deriv_order_m4_conflict"));
}

#[test]
fn function_mode_falls_back_for_symbol() {
    let error = solve(&x(), &func_opts()).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("method_problem_mismatch"));
}

#[test]
fn function_graph_sampling_is_deterministic() {
    let problem = frac(i(1), add(vec![x(), i(-1)]));
    let first = analysis(&problem, &func_opts());
    let second = analysis(&problem, &func_opts());
    assert_eq!(first.graph_samples, second.graph_samples);
    assert!(total_samples(&first) <= 200);
}

#[test]
fn function_domain_guard_covers_radical_ratio() {
    let problem = frac(sqrt(add(vec![x(), i(1)])), add(vec![x(), i(-2)]));
    let result = analysis(&problem, &func_opts());
    assert!(result.domain.constraints.len() >= 2);
    assert!(!crosses(&result, 2));
}

#[test]
fn function_polynomial_no_asymptotes() {
    let result = analysis(&add(vec![pow(x(), 3), i(-1)]), &func_opts());
    assert!(result.asymptotes.is_empty());
}

#[test]
fn function_odd_rational_parity() {
    let result = analysis(&frac(x(), add(vec![pow(x(), 2), i(1)])), &func_opts());
    assert_eq!(result.parity, Parity::Odd);
}

#[test]
fn function_neither_parity() {
    let result = analysis(&add(vec![pow(x(), 2), x()]), &func_opts());
    assert_eq!(result.parity, Parity::Neither);
}

#[test]
fn function_local_maximum() {
    let problem = mul(vec![i(-1), pow(add(vec![x(), i(-1)]), 2)]);
    let result = analysis(&problem, &func_opts());
    assert_eq!(result.extrema.len(), 1);
    assert_eq!(result.extrema[0].kind, ExtremumKind::LocalMax);
}

#[test]
fn function_closely_spaced_critical_points() {
    let first = mul(vec![
        add(vec![x(), Expr::rat(-1, 100)]),
        add(vec![x(), Expr::rat(-2, 100)]),
    ]);
    let problem = add(vec![
        mul(vec![Expr::rat(1, 3), pow(x(), 3)]),
        mul(vec![Expr::rat(-3, 200), pow(x(), 2)]),
        mul(vec![Expr::rat(2, 10_000), x()]),
    ]);
    let result = analysis(&problem, &func_opts());
    assert_eq!(result.critical_points.len(), 2, "first={first}");
    assert_eq!(result.extrema.len(), 2);
}

#[test]
fn function_vertical_pole_is_linear() {
    let result = analysis(&frac(i(1), add(vec![x(), i(3)])), &func_opts());
    assert!(!crosses(&result, -3));
}

#[test]
fn function_radical_ratio_zero() {
    let problem = frac(sqrt(x()), add(vec![x(), i(-4)]));
    let result = analysis(&problem, &func_opts());
    assert_eq!(result.x_intercepts, vec![i(0)]);
    assert!(has_vertical(&result));
    assert!(!crosses(&result, 4));
}

#[test]
fn function_linear_study() {
    let result = analysis(&add(vec![mul(vec![i(2), x()]), i(3)]), &func_opts());
    assert_eq!(result.x_intercepts, vec![Expr::rat(-3, 2)]);
    assert_eq!(result.y_intercept, Some(i(3)));
    assert_eq!(result.parity, Parity::Neither);
    assert!(result.critical_points.is_empty());
}

#[test]
fn function_reciprocal_even() {
    let result = analysis(&frac(i(1), add(vec![pow(x(), 2), i(1)])), &func_opts());
    assert_eq!(result.parity, Parity::Even);
}

#[test]
fn function_negative_reciprocal_maximum() {
    let problem = frac(i(-1), add(vec![pow(x(), 2), i(1)]));
    let result = analysis(&problem, &func_opts());
    assert_eq!(result.extrema.len(), 1);
    assert_eq!(result.extrema[0].kind, ExtremumKind::LocalMin);
}

#[test]
fn function_shifted_cubic_inflection() {
    let problem = pow(add(vec![x(), i(-2)]), 3);
    let result = analysis(&problem, &func_opts());
    assert_eq!(result.inflection_points, vec![i(2)]);
}

#[test]
fn function_log_shifted_intercept() {
    let problem = ln(add(vec![x(), i(1)]));
    let result = analysis(&problem, &func_opts());
    assert_eq!(result.x_intercepts, vec![i(0)]);
    assert!(!crosses(&result, -1));
}

#[test]
fn function_three_poles_split() {
    let problem = frac(i(1), add(vec![pow(x(), 3), mul(vec![i(-1), x()])]));
    let result = analysis(&problem, &func_opts());
    assert!(!crosses(&result, -1));
    assert!(!crosses(&result, 0));
    assert!(!crosses(&result, 1));
}

#[test]
fn function_multiple_segments_are_contiguous() {
    let problem = frac(i(1), add(vec![pow(x(), 2), i(-1)]));
    let result = analysis(&problem, &func_opts());
    assert!(result.graph_samples.len() >= 2);
    for segment in &result.graph_samples {
        assert!(segment.windows(2).all(|pair| pair[0].0 < pair[1].0));
    }
}

#[test]
fn function_cubic_critical_points() {
    let problem = add(vec![pow(x(), 3), mul(vec![i(-3), x()])]);
    let result = analysis(&problem, &func_opts());
    assert_eq!(result.critical_points.len(), 2);
    assert_eq!(result.extrema.len(), 2);
}
