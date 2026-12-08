//! End-to-end FFI contract tests for 2D `PlotDataDto` generation across all 4 plot types.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{
    LocaleDto, PlotKindDto, PlotMarkerKindDto, PlotStrokeDto, SolveRequest, SolveResponse,
    ffi_solve, ffi_solve_json,
};

fn solve_with(req: SolveRequest) -> SolveResponse {
    let resp = ffi_solve(&req);
    assert!(resp.ok, "solve failed: {:?}", resp.error);
    resp
}

#[test]
fn function_analysis_emits_discontinuity_split_graph_and_markers() {
    let resp = solve_with(SolveRequest {
        protocol_input: "{frac({1},{x-1})}".to_owned(),
        analysis_mode: Some("function".to_owned()),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = resp.plot.expect("expected function plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    let primary_segments = plot
        .segments
        .iter()
        .filter(|s| s.style == PlotStrokeDto::Primary)
        .count();
    assert!(
        primary_segments >= 2,
        "pole at x=1 must split function into >=2 segments, got {primary_segments}"
    );
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Asymptote),
        "expected asymptote lines for 1/(x-1)"
    );
}

#[test]
fn quadratic_function_analysis_emits_extremum_and_intercept_markers() {
    let resp = solve_with(SolveRequest {
        protocol_input: "{x^2-4}".to_owned(),
        analysis_mode: Some("function".to_owned()),
        locale: LocaleDto::Ru,
        ..SolveRequest::default()
    });
    let plot = resp.plot.expect("expected function plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    assert!(
        plot.markers
            .iter()
            .any(|m| m.kind == PlotMarkerKindDto::LocalMin),
        "expected local min marker"
    );
    assert!(
        plot.markers
            .iter()
            .any(|m| m.kind == PlotMarkerKindDto::Intercept),
        "expected intercept markers"
    );
}

#[test]
fn conic_hyperbola_and_ellipse_emit_equal_aspect_plots() {
    let hyper = solve_with(SolveRequest {
        protocol_input: "{frac({x^2},{4})-frac({y^2},{9})=1}".to_owned(),
        analysis_mode: Some("conic".to_owned()),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = hyper.plot.expect("expected hyperbola plot");
    assert_eq!(plot.kind, PlotKindDto::Conic);
    assert!(plot.equal_aspect);
    assert!(
        plot.segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Primary)
            .count()
            >= 2
    );
    assert!(
        plot.markers
            .iter()
            .any(|m| m.kind == PlotMarkerKindDto::Focus)
    );
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Asymptote)
    );

    let circle = solve_with(SolveRequest {
        protocol_input: "{x^2+y^2=9}".to_owned(),
        analysis_mode: Some("conic".to_owned()),
        locale: LocaleDto::Ru,
        ..SolveRequest::default()
    });
    let cplot = circle.plot.expect("expected circle plot");
    assert_eq!(cplot.kind, PlotKindDto::Conic);
    assert!(!cplot.circles.is_empty());
}

#[test]
fn definite_integral_emits_signed_shaded_regions_and_zero_split() {
    let resp = solve_with(SolveRequest {
        protocol_input: "{integral_def({-1},{2},{x},{x})}".to_owned(),
        area_mode: true,
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = resp.plot.expect("expected definite area plot");
    assert_eq!(plot.kind, PlotKindDto::DefiniteArea);
    assert!(plot.shaded.iter().any(|r| r.positive));
    assert!(plot.shaded.iter().any(|r| !r.positive));
    assert!(
        plot.markers
            .iter()
            .any(|m| m.kind == PlotMarkerKindDto::SplitZero)
    );
}

#[test]
fn argand_plane_emits_vectors_and_modulus_ring_and_roundtrips_json() {
    let polar = solve_with(SolveRequest {
        protocol_input: "{1+imag({})}".to_owned(),
        analysis_mode: Some("polar".to_owned()),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = polar.plot.expect("expected Argand plot");
    assert_eq!(plot.kind, PlotKindDto::Argand);
    assert!(plot.equal_aspect);
    assert_eq!(plot.vectors.len(), 1);
    assert_eq!(plot.circles.len(), 1);

    let roots = solve_with(SolveRequest {
        protocol_input: "{x^2+4=0}".to_owned(),
        allow_complex: true,
        locale: LocaleDto::Ru,
        ..SolveRequest::default()
    });
    let rplot = roots.plot.expect("expected complex roots Argand plot");
    assert_eq!(rplot.kind, PlotKindDto::Argand);
    assert_eq!(rplot.vectors.len(), 2);
    assert_eq!(rplot.circles.len(), 1);

    let json = ffi_solve_json(
        r#"{"protocol_input":"{1+imag({})}","analysis_mode":"polar","locale":"en"}"#,
    );
    let parsed: SolveResponse = serde_json::from_str(&json).expect("round-trip json");
    assert!(parsed.plot.is_some());
}

#[test]
fn preview_only_omits_plot_payload() {
    let resp = solve_with(SolveRequest {
        protocol_input: "{x^2-4}".to_owned(),
        analysis_mode: Some("function".to_owned()),
        preview_only: true,
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    assert!(resp.plot.is_none());
}
