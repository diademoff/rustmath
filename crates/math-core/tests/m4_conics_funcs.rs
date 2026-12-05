//! M4-09 end-to-end conic and function-analysis coverage through solve/verify.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
#[rustfmt::skip]
mod suite {
use math_core::ast::{
    AnalysisMode, Answer, AsymptoteKind, ConicKind, ConicProperties, Expr, ExtremumKind, FuncKind,
    FunctionAnalysis, MethodId, Opts, Parity, RelOp, Solution, Unsupported,
};
use math_core::{solve, verify};
fn i(value: i64) -> Expr { Expr::int(value) }
fn x() -> Expr { Expr::sym("x") }
fn y() -> Expr { Expr::sym("y") }
fn pow(base: Expr, exponent: i64) -> Expr { Expr::pow(base, i(exponent)) }
fn add(items: Vec<Expr>) -> Expr { Expr::add(items) }
fn mul(items: Vec<Expr>) -> Expr { Expr::mul(items) }
fn eq(left: Expr, right: Expr) -> Expr { Expr::rel(RelOp::Eq, left, right) }
fn sqrt(arg: Expr) -> Expr { Expr::func(FuncKind::Sqrt, vec![arg]) }
fn ln(arg: Expr) -> Expr { Expr::func(FuncKind::Ln, vec![arg]) }
fn sin(arg: Expr) -> Expr { Expr::func(FuncKind::Sin, vec![arg]) }
fn frac(numer: Expr, denom: Expr) -> Expr { mul(vec![numer, pow(denom, -1)]) }
fn conic_opts() -> Opts { Opts::new().with_analysis_mode(AnalysisMode::ConicSection) }
fn func_opts() -> Opts { Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties) }
fn solved(problem: &Expr, opts: &Opts) -> Solution { let solution = solve(problem, opts).unwrap();
let report = verify(&solution);
assert!(report.passed(), "verification failed: {report:?}");
solution
}
fn conic(problem: &Expr, opts: &Opts) -> ConicProperties { let solution = solved(problem, opts);
assert_eq!(solution.method, MethodId::ConicClassify); match solution.answer { Answer::Conic(value) => value,
other => panic!("expected conic answer, got {other:?}"), } }
fn analysis(problem: &Expr, opts: &Opts) -> FunctionAnalysis { let solution = solved(problem, opts);
assert_eq!(solution.method, MethodId::FunctionAnalyze); match solution.answer {
Answer::FunctionAnalysis(value) => value, other => panic!("expected function analysis, got {other:?}"), } }
fn circle() -> Expr { eq(add(vec![pow(x(), 2), pow(y(), 2), i(-4)]), i(0)) }
fn ellipse() -> Expr { eq( add(vec![ frac(pow(x(), 2), i(4)), frac(pow(y(), 2), i(9)), i(-1), ]), i(0), ) }
fn hyperbola() -> Expr { eq( add(vec![pow(x(), 2), mul(vec![i(-1), pow(y(), 2)]), i(-1)]), i(0), ) }
fn parabola() -> Expr { eq(add(vec![pow(x(), 2), mul(vec![i(-1), y()])]), i(0)) }
fn has_vertical(result: &FunctionAnalysis) -> bool { result .asymptotes .iter()
.any(|item| item.kind == AsymptoteKind::Vertical)
}
fn has_horizontal(result: &FunctionAnalysis) -> bool { result .asymptotes .iter()
.any(|item| item.kind == AsymptoteKind::Horizontal) }
fn has_oblique(result: &FunctionAnalysis) -> bool { result .asymptotes .iter()
.any(|item| item.kind == AsymptoteKind::Oblique)
}
fn total_samples(result: &FunctionAnalysis) -> usize { result.graph_samples.iter().map(Vec::len).sum() }
fn crosses(result: &FunctionAnalysis, point: i64) -> bool { let point = point * 1_000_000;
result.graph_samples.iter().any(|segment| { segment.windows(2).any(|pair| {
let (low, high) = (pair[0].0.min(pair[1].0), pair[0].0.max(pair[1].0)); low < point && point < high }) }) }
#[test]
fn conic_circle_classifies_and_measures() { let props = conic(&circle(), &conic_opts());
assert_eq!(props.kind, ConicKind::Circle); assert_eq!(props.center, Some((i(0), i(0))));
assert_eq!(props.vertices.len(), 4); assert_eq!(props.foci, vec![(i(0), i(0))]);
assert_eq!(props.eccentricity, Some(i(0))); assert!(props.asymptotes.is_empty() && props.directrices.is_empty()); }
#[test]
fn conic_circle_shifted_center() { let problem = eq( add(vec![pow(add(vec![x(), i(-1)]), 2), pow(y(), 2), i(-4)]), i(0),
); let props = conic(&problem, &conic_opts()); assert_eq!(props.kind, ConicKind::Circle);
assert_eq!(props.center, Some((i(1), i(0)))); }
#[test]
fn conic_circle_forced_method() { let opts = Opts::new().with_method(MethodId::ConicClassify);
assert_eq!(conic(&circle(), &opts).kind, ConicKind::Circle); }
#[test]
fn conic_ellipse_has_foci_and_directrices() { let props = conic(&ellipse(), &conic_opts());
assert_eq!(props.kind, ConicKind::Ellipse); assert_eq!(props.vertices.len(), 4); assert_eq!(props.foci.len(), 2);
assert_eq!(props.directrices.len(), 2); assert!(props.eccentricity.is_some()); }
#[test]
fn conic_ellipse_horizontal_axes() { let problem = eq( add(vec![ frac(pow(x(), 2), i(9)), frac(pow(y(), 2), i(4)),
i(-1), ]), i(0), ); let props = conic(&problem, &conic_opts()); assert_eq!(props.kind, ConicKind::Ellipse);
assert_eq!(props.foci.len(), 2); }
#[test]
fn conic_ellipse_shifted_center() { let problem = eq( add(vec![ frac(pow(add(vec![x(), i(-1)]), 2), i(4)),
frac(pow(add(vec![y(), i(-2)]), 2), i(9)), i(-1), ]), i(0), ); let props = conic(&problem, &conic_opts());
assert_eq!(props.kind, ConicKind::Ellipse); assert_eq!(props.center, Some((i(1), i(2)))); }
#[test]
fn conic_parabola_has_vertex_focus_directrix() { let props = conic(&parabola(), &conic_opts());
assert_eq!(props.kind, ConicKind::Parabola); assert_eq!(props.vertices, vec![(i(0), i(0))]);
assert_eq!(props.eccentricity, Some(i(1))); assert_eq!(props.directrices.len(), 1); }
#[test]
fn conic_parabola_horizontal_axis() { let problem = eq(add(vec![pow(y(), 2), mul(vec![i(-1), x()])]), i(0));
let props = conic(&problem, &conic_opts()); assert_eq!(props.kind, ConicKind::Parabola);
assert_eq!(props.vertices, vec![(i(0), i(0))]); assert_eq!(props.directrices.len(), 1); }
#[test]
fn conic_hyperbola_has_asymptotes() { let props = conic(&hyperbola(), &conic_opts());
assert_eq!(props.kind, ConicKind::Hyperbola); assert_eq!(props.vertices.len(), 2); assert_eq!(props.foci.len(), 2);
assert_eq!(props.asymptotes.len(), 2); assert_eq!(props.directrices.len(), 2); }
#[test]
fn conic_hyperbola_vertical_axis() { let problem = eq( add(vec![pow(y(), 2), mul(vec![i(-1), pow(x(), 2)]), i(-1)]),
i(0), ); let props = conic(&problem, &conic_opts()); assert_eq!(props.kind, ConicKind::Hyperbola);
assert!(props.vertices.contains(&(i(0), i(1)))); }
#[test]
fn conic_hyperbola_shifted_center() { let problem = eq( add(vec![ pow(add(vec![x(), i(-1)]), 2),
mul(vec![i(-1), pow(add(vec![y(), i(-2)]), 2)]), i(-1), ]), i(0), ); let props = conic(&problem, &conic_opts());
assert_eq!(props.kind, ConicKind::Hyperbola); assert_eq!(props.center, Some((i(1), i(2)))); }
#[test]
fn conic_rotated_rectangular_hyperbola() { let problem = eq(add(vec![mul(vec![x(), y()]), i(-1)]), i(0));
let props = conic(&problem, &conic_opts()); assert_eq!(props.kind, ConicKind::Hyperbola);
assert!(props.rotation.is_some()); assert!(props.vertices.contains(&(i(1), i(1))));
assert!(props.vertices.contains(&(i(-1), i(-1)))); assert_eq!(props.asymptotes.len(), 2); }
#[test]
fn conic_rotated_ellipse() { let problem = eq( add(vec![pow(x(), 2), mul(vec![x(), y()]), pow(y(), 2), i(-1)]), i(0), );
let props = conic(&problem, &conic_opts()); assert_eq!(props.kind, ConicKind::Ellipse);
assert!(props.rotation.is_some()); assert_eq!(props.vertices.len(), 4); assert_eq!(props.foci.len(), 2); }
#[test]
fn conic_rotated_parabola() { let problem = eq( add(vec![pow(add(vec![x(), y()]), 2), mul(vec![i(-1), x()])]), i(0), );
let props = conic(&problem, &conic_opts()); assert_eq!(props.kind, ConicKind::Parabola);
assert!(props.rotation.is_some()); assert_eq!(props.vertices.len(), 1); assert_eq!(props.directrices.len(), 1); }
#[test]
fn conic_degenerate_point() { let problem = eq(add(vec![pow(x(), 2), pow(y(), 2)]), i(0));
let props = conic(&problem, &conic_opts()); assert_eq!(props.kind, ConicKind::DegeneratePoint); }
#[test]
fn conic_degenerate_empty() { let problem = eq(add(vec![pow(x(), 2), pow(y(), 2), i(1)]), i(0));
let props = conic(&problem, &conic_opts()); assert_eq!(props.kind, ConicKind::DegenerateEmpty); }
#[test]
fn conic_degenerate_intersecting_lines() {
let problem = eq(add(vec![pow(x(), 2), mul(vec![i(-1), pow(y(), 2)])]), i(0));
let props = conic(&problem, &conic_opts()); assert_eq!(props.kind, ConicKind::DegenerateLines); }
#[test]
fn conic_degenerate_parallel_lines() { let problem = eq( add(vec![ pow(x(), 2), mul(vec![i(-2), x(), y()]), pow(y(), 2),
i(-1), ]), i(0), ); let props = conic(&problem, &conic_opts()); assert_eq!(props.kind, ConicKind::DegenerateLines); }
#[test]
fn conic_irrational_rotation_is_rejected() { let problem = eq( add(vec![ pow(x(), 2), mul(vec![x(), y()]),
mul(vec![i(2), pow(y(), 2)]), i(-1), ]), i(0), ); let error = solve(&problem, &conic_opts()).unwrap_err();
assert_eq!(error, Unsupported::OutOfScope("conic_irrational_rotation")); }
#[test]
fn conic_forced_on_non_conic_is_rejected() { let opts = Opts::new().with_method(MethodId::ConicClassify);
let error = solve(&pow(x(), 2), &opts).unwrap_err();
assert_eq!(error, Unsupported::OutOfScope("method_problem_mismatch")); }
#[test]
fn conic_area_conflict() { let opts = Opts::new() .with_area_mode(true) .with_analysis_mode(AnalysisMode::ConicSection);
let error = solve(&circle(), &opts).unwrap_err(); assert_eq!(error, Unsupported::OutOfScope("area_conic_conflict")); }
#[test]
fn conic_mode_falls_back_for_non_conic() { let error = solve(&x(), &conic_opts()).unwrap_err();
assert_eq!(error, Unsupported::OutOfScope("m4_pending: conics")); }
#[test]
fn function_parabola_study() { let problem = add(vec![pow(x(), 2), i(-1)]);
let result = analysis(&problem, &func_opts()); assert_eq!(result.var.as_str(), "x");
assert_eq!(result.parity, Parity::Even); assert_eq!(result.x_intercepts, vec![i(-1), i(1)]);
assert_eq!(result.y_intercept, Some(i(-1))); assert_eq!(result.critical_points, vec![i(0)]);
assert_eq!(result.extrema.len(), 1); assert_eq!(result.extrema[0].kind, ExtremumKind::LocalMin);
assert!(total_samples(&result) <= 200); }
#[test]
fn function_cubic_odd_with_inflection() { let result = analysis(&pow(x(), 3), &func_opts());
assert_eq!(result.parity, Parity::Odd); assert_eq!(result.critical_points, vec![i(0)]);
assert_eq!(result.inflection_points, vec![i(0)]); assert!(result.extrema.is_empty()); }
#[test]
fn function_quartic_is_even_and_has_minimum() { let problem = add(vec![pow(x(), 4), mul(vec![i(-2), pow(x(), 2)])]);
let result = analysis(&problem, &func_opts()); assert_eq!(result.parity, Parity::Even);
assert_eq!(result.extrema.len(), 3); assert!( result .extrema .iter() .any(|item| item.kind == ExtremumKind::LocalMax)
); assert_eq!(result.inflection_points.len(), 2); }
#[test]
fn function_reciprocal_domain_and_asymptotes() { let result = analysis(&frac(i(1), x()), &func_opts());
assert_eq!(result.parity, Parity::Odd); assert_eq!(result.y_intercept, None);
assert!(has_vertical(&result) && has_horizontal(&result)); assert!(!result.graph_samples.is_empty()); }
#[test]
fn function_shifted_reciprocal_samples_avoid_pole() {
let result = analysis(&frac(i(1), add(vec![x(), i(-1)])), &func_opts());
assert!(has_vertical(&result) && has_horizontal(&result)); assert!(!crosses(&result, 1)); }
#[test]
fn function_two_poles_sample_split() { let problem = frac(i(1), add(vec![pow(x(), 2), i(-1)]));
let result = analysis(&problem, &func_opts()); assert!(!crosses(&result, -1)); assert!(!crosses(&result, 1)); }
#[test]
fn function_oblique_asymptote() { let problem = frac(add(vec![pow(x(), 2), i(1)]), x());
let result = analysis(&problem, &func_opts()); assert!(has_vertical(&result)); assert!(has_oblique(&result)); }
#[test]
fn function_removable_point_keeps_domain_guard() {
let problem = frac(add(vec![pow(x(), 2), i(-1)]), add(vec![x(), i(-1)])); let result = analysis(&problem, &func_opts());
assert!(!result.domain.constraints.is_empty()); assert_eq!(result.x_intercepts, vec![i(-1)]);
assert_eq!(result.y_intercept, Some(i(1))); assert!(!crosses(&result, 1)); }
#[test]
fn function_radical_domain_and_zero() { let result = analysis(&sqrt(x()), &func_opts());
assert!(!result.domain.constraints.is_empty()); assert_eq!(result.x_intercepts, vec![i(0)]);
assert_eq!(result.y_intercept, Some(i(0))); assert_eq!(result.parity, Parity::Neither); }
#[test]
fn function_log_domain_and_pole() { let result = analysis(&ln(x()), &func_opts());
assert!(!result.domain.constraints.is_empty()); assert_eq!(result.x_intercepts, vec![i(1)]);
assert_eq!(result.y_intercept, None); assert!(has_vertical(&result)); }
#[test]
fn function_trig_parity_and_intercept() { let result = analysis(&sin(x()), &func_opts());
assert_eq!(result.parity, Parity::Neither); assert!(result.x_intercepts.is_empty());
assert_eq!(result.y_intercept, None); assert!(result.asymptotes.is_empty()); }
#[test]
fn function_constant_numerator_has_no_intercepts() {
let result = analysis(&frac(i(1), add(vec![pow(x(), 2), i(1)])), &func_opts()); assert!(result.x_intercepts.is_empty());
assert_eq!(result.y_intercept, Some(i(1))); assert!(has_horizontal(&result)); }
#[test]
fn function_forced_method_without_mode() { let opts = Opts::new().with_method(MethodId::FunctionAnalyze);
let result = analysis(&pow(x(), 2), &opts); assert_eq!(result.parity, Parity::Even); }
#[test]
fn function_equation_form_is_accepted() { let problem = eq(y(), add(vec![pow(x(), 2), i(-1)]));
let result = analysis(&problem, &func_opts()); assert_eq!(result.x_intercepts, vec![i(-1), i(1)]); }
#[test]
fn function_forced_on_equation_is_rejected() { let problem = eq(add(vec![pow(x(), 2), i(-5), x()]), i(0));
let error = solve( &problem, &Opts::new().with_method(MethodId::FunctionAnalyze), ) .unwrap_err();
assert_eq!(error, Unsupported::OutOfScope("method_problem_mismatch")); }
#[test]
fn function_area_conflict() { let opts = Opts::new() .with_area_mode(true)
.with_analysis_mode(AnalysisMode::FunctionProperties); let error = solve(&pow(x(), 2), &opts).unwrap_err();
assert_eq!(error, Unsupported::OutOfScope("area_m4_conflict")); }
#[test]
fn function_deriv_order_conflict() { let opts = Opts::new() .with_deriv_order(1)
.with_analysis_mode(AnalysisMode::FunctionProperties); let error = solve(&pow(x(), 2), &opts).unwrap_err();
assert_eq!(error, Unsupported::OutOfScope("deriv_order_m4_conflict")); }
#[test]
fn function_mode_falls_back_for_symbol() { let error = solve(&x(), &func_opts()).unwrap_err(); assert_eq!( error,
Unsupported::OutOfScope("m4_pending: function_analysis") ); }
#[test]
fn function_graph_sampling_is_deterministic() { let problem = frac(i(1), add(vec![x(), i(-1)]));
let first = analysis(&problem, &func_opts()); let second = analysis(&problem, &func_opts());
assert_eq!(first.graph_samples, second.graph_samples); assert!(total_samples(&first) <= 200); }
#[test]
fn function_domain_guard_covers_radical_ratio() { let problem = frac(sqrt(add(vec![x(), i(1)])), add(vec![x(), i(-2)]));
let result = analysis(&problem, &func_opts()); assert!(result.domain.constraints.len() >= 2);
assert!(!crosses(&result, 2)); }
#[test]
fn function_polynomial_no_asymptotes() { let result = analysis(&add(vec![pow(x(), 3), i(-1)]), &func_opts());
assert!(result.asymptotes.is_empty()); }
#[test]
fn function_odd_rational_parity() { let result = analysis(&frac(x(), add(vec![pow(x(), 2), i(1)])), &func_opts());
assert_eq!(result.parity, Parity::Odd); }
#[test]
fn function_neither_parity() { let result = analysis(&add(vec![pow(x(), 2), x()]), &func_opts());
assert_eq!(result.parity, Parity::Neither); }
#[test]
fn function_local_maximum() { let problem = mul(vec![i(-1), pow(add(vec![x(), i(-1)]), 2)]);
let result = analysis(&problem, &func_opts()); assert_eq!(result.extrema.len(), 1);
assert_eq!(result.extrema[0].kind, ExtremumKind::LocalMax); }
#[test]
fn function_vertical_pole_is_linear() { let result = analysis(&frac(i(1), add(vec![x(), i(3)])), &func_opts());
assert!(!crosses(&result, -3)); }
#[test]
fn function_radical_ratio_zero() { let problem = frac(sqrt(x()), add(vec![x(), i(-4)]));
let result = analysis(&problem, &func_opts()); assert_eq!(result.x_intercepts, vec![i(0)]);
assert!(has_vertical(&result)); assert!(!crosses(&result, 4)); }
#[test]
fn conic_shifted_hyperbola_asymptotes() {
let problem = eq(add(vec![pow(add(vec![x(), i(-1)]), 2), mul(vec![i(-1), pow(add(vec![y(), i(-2)]), 2)]), i(-1)]), i(0));
let props = conic(&problem, &conic_opts()); assert_eq!(props.asymptotes.len(), 2);
assert_eq!(props.directrices.len(), 2); }
#[test]
fn conic_ellipse_has_no_asymptotes() { let props = conic(&ellipse(), &conic_opts());
assert!(props.asymptotes.is_empty()); }
#[test]
fn conic_circle_has_no_rotation() { let props = conic(&circle(), &conic_opts()); assert!(props.rotation.is_none()); }
#[test]
fn conic_rotated_hyperbola_foci_are_symmetric() { let problem = eq(add(vec![mul(vec![x(), y()]), i(-1)]), i(0));
let props = conic(&problem, &conic_opts()); assert_eq!(props.foci.len(), 2); let first = &props.foci[0];
let second = &props.foci[1]; assert_eq!(first.0, mul(vec![i(-1), second.0.clone()]));
assert_eq!(first.1, mul(vec![i(-1), second.1.clone()])); }
#[test]
fn conic_parabola_horizontal_focus() { let problem = eq(add(vec![pow(y(), 2), mul(vec![i(-1), x()])]), i(0));
let props = conic(&problem, &conic_opts()); assert_eq!(props.foci.len(), 1); assert_eq!(props.foci[0].1, i(0)); }
#[test]
fn conic_degenerate_lines_center() { let problem = eq(add(vec![pow(x(), 2), mul(vec![i(-1), pow(y(), 2)])]), i(0));
let props = conic(&problem, &conic_opts()); assert_eq!(props.center, Some((i(0), i(0)))); }
#[test]
fn conic_ellipse_forced_method() { let opts = Opts::new().with_method(MethodId::ConicClassify);
assert_eq!(conic(&ellipse(), &opts).kind, ConicKind::Ellipse); }
#[test]
fn function_linear_study() { let result = analysis(&add(vec![mul(vec![i(2), x()]), i(3)]), &func_opts());
assert_eq!(result.x_intercepts, vec![Expr::rat(-3, 2)]); assert_eq!(result.y_intercept, Some(i(3)));
assert_eq!(result.parity, Parity::Neither); assert!(result.critical_points.is_empty()); }
#[test]
fn function_reciprocal_even() { let result = analysis(&frac(i(1), add(vec![pow(x(), 2), i(1)])), &func_opts());
assert_eq!(result.parity, Parity::Even); }
#[test]
fn function_negative_reciprocal_maximum() { let problem = frac(i(-1), add(vec![pow(x(), 2), i(1)]));
let result = analysis(&problem, &func_opts()); assert_eq!(result.extrema.len(), 1);
assert_eq!(result.extrema[0].kind, ExtremumKind::LocalMin); }
#[test]
fn function_shifted_cubic_inflection() { let problem = pow(add(vec![x(), i(-2)]), 3);
let result = analysis(&problem, &func_opts()); assert_eq!(result.inflection_points, vec![i(2)]); }
#[test]
fn function_log_shifted_intercept() { let problem = ln(add(vec![x(), i(1)]));
let result = analysis(&problem, &func_opts()); assert_eq!(result.x_intercepts, vec![i(0)]);
assert!(!crosses(&result, -1)); }
#[test]
fn function_three_poles_split() { let problem = frac(i(1), add(vec![pow(x(), 3), mul(vec![i(-1), x()])]));
let result = analysis(&problem, &func_opts()); assert!(!crosses(&result, -1)); assert!(!crosses(&result, 0));
assert!(!crosses(&result, 1)); }
#[test]
fn function_multiple_segments_are_contiguous() { let problem = frac(i(1), add(vec![pow(x(), 2), i(-1)]));
let result = analysis(&problem, &func_opts()); assert!(result.graph_samples.len() >= 2);
for segment in &result.graph_samples { assert!(segment.windows(2).all(|pair| pair[0].0 < pair[1].0)); } }
#[test]
fn function_cubic_critical_points() { let problem = add(vec![pow(x(), 3), mul(vec![i(-3), x()])]);
let result = analysis(&problem, &func_opts()); assert_eq!(result.critical_points.len(), 2);
assert_eq!(result.extrema.len(), 2); }
}
