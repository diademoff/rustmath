//! M4-09 end-to-end conic-section coverage through solve and verify.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod m4_support;

use m4_support::*;
use math_core::ast::{AnalysisMode, ConicKind, MethodId, Opts, Unsupported};
use math_core::solve;

#[test]
fn conic_circle_classifies_and_measures() {
    let props = conic(&circle(), &conic_opts());
    assert_eq!(props.kind, ConicKind::Circle);
    assert_eq!(props.center, Some((i(0), i(0))));
    assert_eq!(props.vertices.len(), 4);
    assert_eq!(props.foci, vec![(i(0), i(0))]);
    assert_eq!(props.eccentricity, Some(i(0)));
    assert!(props.asymptotes.is_empty() && props.directrices.is_empty());
}

#[test]
fn conic_circle_shifted_center() {
    let problem = eq(
        add(vec![pow(add(vec![x(), i(-1)]), 2), pow(y(), 2), i(-4)]),
        i(0),
    );
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::Circle);
    assert_eq!(props.center, Some((i(1), i(0))));
}

#[test]
fn conic_circle_forced_method() {
    let opts = Opts::new().with_method(MethodId::ConicClassify);
    assert_eq!(conic(&circle(), &opts).kind, ConicKind::Circle);
}

#[test]
fn conic_ellipse_has_foci_and_directrices() {
    let props = conic(&ellipse(), &conic_opts());
    assert_eq!(props.kind, ConicKind::Ellipse);
    assert_eq!(props.vertices.len(), 4);
    assert_eq!(props.foci.len(), 2);
    assert_eq!(props.directrices.len(), 2);
    assert!(props.eccentricity.is_some());
}

#[test]
fn conic_ellipse_horizontal_axes() {
    let problem = eq(
        add(vec![
            frac(pow(x(), 2), i(9)),
            frac(pow(y(), 2), i(4)),
            i(-1),
        ]),
        i(0),
    );
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::Ellipse);
    assert_eq!(props.foci.len(), 2);
}

#[test]
fn conic_ellipse_shifted_center() {
    let problem = eq(
        add(vec![
            frac(pow(add(vec![x(), i(-1)]), 2), i(4)),
            frac(pow(add(vec![y(), i(-2)]), 2), i(9)),
            i(-1),
        ]),
        i(0),
    );
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::Ellipse);
    assert_eq!(props.center, Some((i(1), i(2))));
}

#[test]
fn conic_parabola_has_vertex_focus_directrix() {
    let props = conic(&parabola(), &conic_opts());
    assert_eq!(props.kind, ConicKind::Parabola);
    assert_eq!(props.vertices, vec![(i(0), i(0))]);
    assert_eq!(props.eccentricity, Some(i(1)));
    assert_eq!(props.directrices.len(), 1);
}

#[test]
fn conic_parabola_horizontal_axis() {
    let problem = eq(add(vec![pow(y(), 2), mul(vec![i(-1), x()])]), i(0));
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::Parabola);
    assert_eq!(props.vertices, vec![(i(0), i(0))]);
    assert_eq!(props.directrices.len(), 1);
}

#[test]
fn conic_hyperbola_has_asymptotes() {
    let props = conic(&hyperbola(), &conic_opts());
    assert_eq!(props.kind, ConicKind::Hyperbola);
    assert_eq!(props.vertices.len(), 2);
    assert_eq!(props.foci.len(), 2);
    assert_eq!(props.asymptotes.len(), 2);
    assert_eq!(props.directrices.len(), 2);
}

#[test]
fn conic_hyperbola_vertical_axis() {
    let problem = eq(
        add(vec![pow(y(), 2), mul(vec![i(-1), pow(x(), 2)]), i(-1)]),
        i(0),
    );
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::Hyperbola);
    assert!(props.vertices.contains(&(i(0), i(1))));
}

#[test]
fn conic_hyperbola_shifted_center() {
    let problem = eq(
        add(vec![
            pow(add(vec![x(), i(-1)]), 2),
            mul(vec![i(-1), pow(add(vec![y(), i(-2)]), 2)]),
            i(-1),
        ]),
        i(0),
    );
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::Hyperbola);
    assert_eq!(props.center, Some((i(1), i(2))));
}

#[test]
fn conic_rotated_rectangular_hyperbola() {
    let problem = eq(add(vec![mul(vec![x(), y()]), i(-1)]), i(0));
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::Hyperbola);
    assert!(props.rotation.is_some());
    assert!(props.vertices.contains(&(i(1), i(1))));
    assert!(props.vertices.contains(&(i(-1), i(-1))));
    assert_eq!(props.asymptotes.len(), 2);
}

#[test]
fn conic_rotated_ellipse() {
    let problem = eq(
        add(vec![pow(x(), 2), mul(vec![x(), y()]), pow(y(), 2), i(-1)]),
        i(0),
    );
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::Ellipse);
    assert!(props.rotation.is_some());
    assert_eq!(props.vertices.len(), 4);
    assert_eq!(props.foci.len(), 2);
}

#[test]
fn conic_rotated_parabola() {
    let problem = eq(
        add(vec![pow(add(vec![x(), y()]), 2), mul(vec![i(-1), x()])]),
        i(0),
    );
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::Parabola);
    assert!(props.rotation.is_some());
    assert_eq!(props.vertices.len(), 1);
    assert_eq!(props.directrices.len(), 1);
}

#[test]
fn conic_degenerate_point() {
    let problem = eq(add(vec![pow(x(), 2), pow(y(), 2)]), i(0));
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::DegeneratePoint);
}

#[test]
fn conic_degenerate_empty() {
    let problem = eq(add(vec![pow(x(), 2), pow(y(), 2), i(1)]), i(0));
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::DegenerateEmpty);
}

#[test]
fn conic_degenerate_intersecting_lines() {
    let problem = eq(add(vec![pow(x(), 2), mul(vec![i(-1), pow(y(), 2)])]), i(0));
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::DegenerateLines);
}

#[test]
fn conic_degenerate_parallel_lines() {
    let problem = eq(
        add(vec![
            pow(x(), 2),
            mul(vec![i(-2), x(), y()]),
            pow(y(), 2),
            i(-1),
        ]),
        i(0),
    );
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::DegenerateLines);
}

#[test]
fn conic_shifted_parallel_lines_use_exact_discriminant() {
    let problem = eq(
        add(vec![
            pow(x(), 2),
            mul(vec![i(2), x(), y()]),
            pow(y(), 2),
            mul(vec![i(-20), x()]),
            mul(vec![i(-20), y()]),
            i(99),
        ]),
        i(0),
    );
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::DegenerateLines);
}

#[test]
fn conic_shifted_parallel_empty_uses_exact_discriminant() {
    let problem = eq(
        add(vec![
            pow(x(), 2),
            mul(vec![i(2), x(), y()]),
            pow(y(), 2),
            mul(vec![i(-20), x()]),
            mul(vec![i(-20), y()]),
            i(101),
        ]),
        i(0),
    );
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.kind, ConicKind::DegenerateEmpty);
}

#[test]
fn conic_irrational_rotation_is_rejected() {
    let problem = eq(
        add(vec![
            pow(x(), 2),
            mul(vec![x(), y()]),
            mul(vec![i(2), pow(y(), 2)]),
            i(-1),
        ]),
        i(0),
    );
    let error = solve(&problem, &conic_opts()).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("conic_irrational_rotation"));
}

#[test]
fn conic_forced_on_non_conic_is_rejected() {
    let opts = Opts::new().with_method(MethodId::ConicClassify);
    let error = solve(&pow(x(), 2), &opts).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("method_problem_mismatch"));
}

#[test]
fn conic_area_conflict() {
    let opts = Opts::new()
        .with_area_mode(true)
        .with_analysis_mode(AnalysisMode::ConicSection);
    let error = solve(&circle(), &opts).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("area_conic_conflict"));
}

#[test]
fn conic_mode_falls_back_for_non_conic() {
    let error = solve(&x(), &conic_opts()).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("method_problem_mismatch"));
}

#[test]
fn conic_shifted_hyperbola_asymptotes() {
    let problem = eq(
        add(vec![
            pow(add(vec![x(), i(-1)]), 2),
            mul(vec![i(-1), pow(add(vec![y(), i(-2)]), 2)]),
            i(-1),
        ]),
        i(0),
    );
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.asymptotes.len(), 2);
    assert_eq!(props.directrices.len(), 2);
}

#[test]
fn conic_ellipse_has_no_asymptotes() {
    let props = conic(&ellipse(), &conic_opts());
    assert!(props.asymptotes.is_empty());
}

#[test]
fn conic_circle_has_no_rotation() {
    let props = conic(&circle(), &conic_opts());
    assert!(props.rotation.is_none());
}

#[test]
fn conic_rotated_hyperbola_foci_are_symmetric() {
    let problem = eq(add(vec![mul(vec![x(), y()]), i(-1)]), i(0));
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.foci.len(), 2);
    let first = &props.foci[0];
    let second = &props.foci[1];
    assert_eq!(first.0, mul(vec![i(-1), second.0.clone()]));
    assert_eq!(first.1, mul(vec![i(-1), second.1.clone()]));
}

#[test]
fn conic_parabola_horizontal_focus() {
    let problem = eq(add(vec![pow(y(), 2), mul(vec![i(-1), x()])]), i(0));
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.foci.len(), 1);
    assert_eq!(props.foci[0].1, i(0));
}

#[test]
fn conic_degenerate_lines_center() {
    let problem = eq(add(vec![pow(x(), 2), mul(vec![i(-1), pow(y(), 2)])]), i(0));
    let props = conic(&problem, &conic_opts());
    assert_eq!(props.center, Some((i(0), i(0))));
}

#[test]
fn conic_ellipse_forced_method() {
    let opts = Opts::new().with_method(MethodId::ConicClassify);
    assert_eq!(conic(&ellipse(), &opts).kind, ConicKind::Ellipse);
}
