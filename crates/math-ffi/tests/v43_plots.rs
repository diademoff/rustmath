//! Contract tests for v4.3.0 step-linked 2D plots across all 5 families and locales.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeSet;

use math_ffi::{
    LocaleDto, PlotKindDto, PlotMarkerKindDto, PlotStrokeDto, SolveRequest, SolveResponse,
    ffi_solve,
};

const SAMPLE_LOCALES: [LocaleDto; 4] = [LocaleDto::En, LocaleDto::Ru, LocaleDto::Ar, LocaleDto::Zh];

const ALL_LOCALES: [LocaleDto; 8] = [
    LocaleDto::En,
    LocaleDto::Ru,
    LocaleDto::Es,
    LocaleDto::Fr,
    LocaleDto::De,
    LocaleDto::Ar,
    LocaleDto::Zh,
    LocaleDto::Pt,
];

fn solve_ok(req: SolveRequest) -> SolveResponse {
    let resp = ffi_solve(&req);
    assert!(resp.ok && resp.verified, "solve failed: {resp:?}");
    resp
}

fn assert_valid_step_links(resp: &SolveResponse) {
    let plot = resp.plot.as_ref().expect("expected 2D plot");
    assert!(!plot.markers.is_empty(), "expected non-empty markers");
    let mut linked = 0usize;
    for m in &plot.markers {
        if let Some(idx) = m.step_index {
            assert!((idx as usize) < resp.steps.len());
            linked += 1;
        }
    }
    assert!(linked > 0, "expected at least one step-linked marker");
}

#[test]
fn opt_bounded_interval_emits_extremum_line_bounds_and_all_locales() {
    let bounded = "{function({opt_min},{function({set_in},{x},{function({interval_cc},{0},{4})})},{x^2-2*x+3})}";
    let mut titles = BTreeSet::new();
    for locale in ALL_LOCALES {
        let resp = solve_ok(SolveRequest {
            protocol_input: bounded.to_owned(),
            locale,
            ..SolveRequest::default()
        });
        let plot = resp.plot.as_ref().expect("bounded opt_min must emit plot");
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert_eq!(plot.x_label, "x");
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Directrix)
        );
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Asymptote)
        );
        assert_eq!(plot.intervals.len(), 1);
        assert_eq!(plot.intervals[0].left_micros, Some(0));
        assert_eq!(plot.intervals[0].right_micros, Some(4_000_000));
        assert!(plot.markers.iter().any(|m| {
            m.kind == PlotMarkerKindDto::LocalMin
                && m.x_micros == 1_000_000
                && m.y_micros == 2_000_000
                && m.step_index.is_some()
        }));
        assert_valid_step_links(&resp);
        titles.insert(plot.title.clone());
    }
    assert!(titles.len() >= 6);
}

#[test]
fn opt_global_abs_paired_and_periodic_argmin_emit_function_plots() {
    for proto in [
        "{function({opt_min},{function({set_in},{x},{function({set_R},{0})})},{frac({2*x^2+x+1},{3*x^2-x+2})})}",
        "{function({opt_min},{function({set_in},{x},{function({set_R},{0})})},{2*abs({x-3})+abs({3*x-2})})}",
        "{function({tuple_expr},{function({opt_max},{function({set_in},{x},{function({set_R},{0})})},{abs({sin({x})})+abs({cos({x})})})},{function({opt_min},{function({set_in},{x},{function({set_R},{0})})},{abs({sin({x})})+abs({cos({x})})})})}",
        "{function({opt_argmin},{function({set_in},{x},{function({set_R},{0})})},{4*(cos({x}))^2+3*root2({3})*sin({x})+7*(sin({x}))^2})}",
    ] {
        for locale in SAMPLE_LOCALES {
            let resp = solve_ok(SolveRequest {
                protocol_input: proto.to_owned(),
                locale,
                ..SolveRequest::default()
            });
            let plot = resp.plot.as_ref().expect("opt problem must emit plot");
            assert_eq!(plot.kind, PlotKindDto::Function);
            assert!(!plot.segments.is_empty());
            assert_valid_step_links(&resp);
        }
    }
}

#[test]
fn planar_area_strip_emits_shaded_polygon_across_locales() {
    let mut titles = BTreeSet::new();
    for locale in SAMPLE_LOCALES {
        let resp = solve_ok(SolveRequest {
            protocol_input: "{system({<=({y},{6-2*abs({x})})},{>=({y},{2+2*abs({x})})})}"
                .to_owned(),
            area_mode: true,
            locale,
            ..SolveRequest::default()
        });
        let plot = resp.plot.as_ref().expect("abs strip area must emit plot");
        assert_eq!(plot.kind, PlotKindDto::DefiniteArea);
        assert!(!plot.shaded.is_empty());
        assert!(plot.shaded[0].polygon.len() >= 4);
        assert!(!plot.segments.is_empty());
        assert!(plot.markers.iter().any(|m| m.label.contains('4')));
        assert_valid_step_links(&resp);
        titles.insert(plot.title.clone());
    }
    assert_eq!(titles.len(), SAMPLE_LOCALES.len());
}

#[test]
fn planar_area_disk_chord_and_diamond_emit_equal_aspect_shaded_plots() {
    for locale in SAMPLE_LOCALES {
        let resp = solve_ok(SolveRequest {
            protocol_input: "{system({<=({x^2+y^2},{4*x-4*y-6})},{>=({x},{1})})}".to_owned(),
            area_mode: true,
            locale,
            ..SolveRequest::default()
        });
        let plot = resp.plot.as_ref().expect("disk+halfplane must emit plot");
        assert_eq!(plot.kind, PlotKindDto::DefiniteArea);
        assert!(plot.equal_aspect);
        assert_eq!(plot.circles.len(), 1);
        assert!(!plot.shaded.is_empty());
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Secondary)
        );
        assert_valid_step_links(&resp);
    }

    let diamond = solve_ok(SolveRequest {
        protocol_input: "{function({area_of},{function({set_builder},{function({tuple_expr},{x},{y})},{<=({abs({2*x+y})+abs({x-y+3})},{p})})})=24}".to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = diamond
        .plot
        .as_ref()
        .expect("L1-diamond area_of must emit plot");
    assert_eq!(plot.kind, PlotKindDto::DefiniteArea);
    assert!(plot.equal_aspect);
    assert_eq!(plot.shaded.len(), 1);
    assert_eq!(plot.shaded[0].polygon.len(), 4);
    assert_valid_step_links(&diamond);
}

#[test]
fn interval_bounded_trig_system_emits_step_linked_plots() {
    let mut titles = BTreeSet::new();
    for locale in SAMPLE_LOCALES {
        let resp = solve_ok(SolveRequest {
            protocol_input:
                "{system({=({sin({2*x})+cos({x})+2*sin({x})},{-1})},{<({0},{x})},{<({x},{5})})}"
                    .to_owned(),
            target_var: Some("x".to_owned()),
            locale,
            ..SolveRequest::default()
        });
        let plot = resp
            .plot
            .as_ref()
            .expect("trig interval system must emit plot");
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert!(!plot.segments.is_empty());
        assert_eq!(
            plot.markers
                .iter()
                .filter(|m| m.kind == PlotMarkerKindDto::Intercept)
                .count(),
            2
        );
        assert_valid_step_links(&resp);
        titles.insert(plot.title.clone());
    }
    assert_eq!(titles.len(), SAMPLE_LOCALES.len());
}

#[test]
fn interval_bounded_trig_ineq_and_set_builder_emit_plots() {
    let ineq = solve_ok(SolveRequest {
        protocol_input:
            "{system({>({sin({x})},{frac({1},{2})})},{<=({0},{x})},{<=({x},{2*\\pi})})}".to_owned(),
        target_var: Some("x".to_owned()),
        locale: LocaleDto::Ru,
        ..SolveRequest::default()
    });
    let iplot = ineq
        .plot
        .as_ref()
        .expect("trig inequality system must emit plot");
    assert!(!iplot.intervals.is_empty() && !iplot.shaded.is_empty());
    assert_valid_step_links(&ineq);

    let sb = solve_ok(SolveRequest {
        protocol_input: "{function({set_builder},{cos({x})},{sin({x})=frac({1},{2})})}".to_owned(),
        locale: LocaleDto::Zh,
        ..SolveRequest::default()
    });
    assert!(
        !sb.plot
            .as_ref()
            .expect("set_builder plot")
            .segments
            .is_empty()
    );
    assert_valid_step_links(&sb);
}

#[test]
fn parametric_quantifiers_and_cardinality_emit_sliders_and_param_axis_plots() {
    for locale in SAMPLE_LOCALES {
        let resp = solve_ok(SolveRequest {
            protocol_input: "{function({forall_rel},{x},{x^2-2*a*x+4>0})}".to_owned(),
            locale,
            ..SolveRequest::default()
        });
        let plot = resp.plot.as_ref().expect("forall_rel must emit plot");
        let slider = plot
            .param_slider
            .as_ref()
            .expect("must attach param_slider");
        assert_eq!(slider.param_name, "a");
        assert!(slider.snapshots.len() >= 3);
        assert_valid_step_links(&resp);
    }

    let card = solve_ok(SolveRequest {
        protocol_input: "{function({card_set},{function({set_builder},{x},{x^2-a*x+1=0})})=2}"
            .to_owned(),
        locale: LocaleDto::Ar,
        ..SolveRequest::default()
    });
    let slider = card
        .plot
        .as_ref()
        .expect("card_set plot")
        .param_slider
        .as_ref()
        .expect("card_set slider");
    assert_eq!(slider.param_name, "a");
    assert!(slider.snapshots.iter().any(|s| s.critical));
    assert_valid_step_links(&card);

    let compound = solve_ok(SolveRequest {
        protocol_input: "{function({and_rel},{function({forall_rel},{x},{x^2-2*a*x+4>0})},{function({exists_rel},{x},{x^2-a*x-1=0})})}".to_owned(),
        locale: LocaleDto::Ru,
        ..SolveRequest::default()
    });
    let comp_plot = compound.plot.as_ref().expect("compound quantifier plot");
    assert_eq!(comp_plot.x_label, "a");
    assert!(!comp_plot.intervals.is_empty() && !comp_plot.segments.is_empty());
    assert_valid_step_links(&compound);
}

#[test]
fn diophantine_2d_integer_lattices_emit_curves_and_deterministic_points() {
    let ellipse = "{system({=({x^2-14*x+4*y^2+32*y+88},{0})},{function({set_in},{x},{function({set_Z},{0})})},{function({set_in},{y},{function({set_Z},{0})})})}";
    let mut titles = BTreeSet::new();
    for locale in SAMPLE_LOCALES {
        let resp = solve_ok(SolveRequest {
            protocol_input: ellipse.to_owned(),
            locale,
            ..SolveRequest::default()
        });
        let plot = resp.plot.as_ref().expect("Diophantine ellipse plot");
        assert!(plot.equal_aspect && plot.markers.len() == 6);
        assert!(plot.segments.iter().any(|s| s.closed));
        assert_valid_step_links(&resp);
        titles.insert(plot.title.clone());
    }
    assert_eq!(titles.len(), SAMPLE_LOCALES.len());

    let cubic = solve_ok(SolveRequest {
        protocol_input: "{system({=({y^3},{x^3+9*x^2+17})},{function({set_in},{x},{function({set_N},{0})})},{function({set_in},{y},{function({set_N},{0})})})}".to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let cplot = cubic.plot.as_ref().expect("cubic Diophantine plot");
    assert_eq!(cplot.markers.len(), 2);
    assert!(!cplot.segments.is_empty());
    assert_valid_step_links(&cubic);

    let first = solve_ok(SolveRequest {
        protocol_input: ellipse.to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let second = solve_ok(SolveRequest {
        protocol_input: ellipse.to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    assert_eq!(first.plot, second.plot, "plot output must be deterministic");
}
