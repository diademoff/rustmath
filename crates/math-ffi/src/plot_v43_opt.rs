//! Step-linked 2D optimization and extrema plots for v4.3.0 (`opt_min`/`opt_max`/`opt_arg*`).

use math_core::ast::{Answer, BaseSet, Expr, Report, Solution, SymbolId};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotIntervalDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_algebra::{CURVE_STEPS, function_plot_dto, horizontal_span, vertical_span};
use crate::plot_builder::{DEFAULT_HALF_SPAN, MAX_ABS_COORD, proved_last_step};
use crate::plot_sampling::sample_curve;
use crate::plot_v43::{eval_expr_micros, func_call_args, rewrite_for_eval};
use crate::plot_v43_labels::{opt_prefix, opt_title};
use crate::plot_v43_opt_parse::{
    OptSpec, extract_opt_witnesses, parse_paired_opt, parse_univar_opt,
};

/// Returns true when `problem` is a 1D optimization call handled by this module.
#[must_use]
pub(crate) fn is_opt_problem(problem: &Expr) -> bool {
    parse_univar_opt(problem).is_some() || parse_paired_opt(problem).is_some()
}

/// Builds a 2D optimization curve plot with extremum line, domain bounds, and markers.
#[must_use]
pub(crate) fn build_opt_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.domain.base_set != BaseSet::Real || !report.passed() {
        return None;
    }
    let step_index = proved_last_step(solution, report)?;
    if let Some((spec_a, spec_b)) = parse_paired_opt(&solution.problem) {
        return build_paired_opt_plot(solution, &spec_a, &spec_b, step_index, locale);
    }
    let spec = parse_univar_opt(&solution.problem)?;
    let (val_expr, opt_y, witnesses) = extract_opt_witnesses(solution, &spec)?;
    let (lo_m, hi_m) = domain_bounds_micros(&spec)?;
    let (x_min, x_max) = opt_x_span(&spec, &witnesses, lo_m, hi_m);
    let eval_obj = rewrite_for_eval(&spec.obj);
    let pins: Vec<(i64, i64)> = witnesses.iter().map(|&(x, _)| (x, opt_y)).collect();
    let mut segments = sample_curve(
        &eval_obj,
        &spec.var,
        (x_min, x_max),
        CURVE_STEPS,
        &pins,
        &[],
    );
    if segments.is_empty() {
        return None;
    }
    let markers = build_extremum_markers(
        &witnesses,
        (&val_expr, opt_y),
        spec.kind.is_min(),
        step_index,
        locale,
    );
    if spec.discrete_nat {
        add_nat_stems(&eval_obj, &spec.var, x_max, &mut segments);
    }
    Some(finalize_opt_dto(
        &spec,
        ((x_min, x_max), (lo_m, hi_m)),
        &[opt_y],
        step_index,
        (segments, markers),
        locale,
    ))
}

fn build_paired_opt_plot(
    solution: &Solution,
    spec_a: &OptSpec,
    spec_b: &OptSpec,
    step_index: u32,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let ((val_a, w_a, xa, ya), (val_b, w_b, xb, yb)) = extract_paired_points(solution)?;
    let (lo_m, hi_m) = domain_bounds_micros(spec_a)?;
    let span = opt_x_span(spec_a, &[(xa, w_a.clone()), (xb, w_b.clone())], lo_m, hi_m);
    let segments = sample_curve(
        &rewrite_for_eval(&spec_a.obj),
        &spec_a.var,
        span,
        CURVE_STEPS,
        &[(xa, ya), (xb, yb)],
        &[],
    );
    if segments.is_empty() {
        return None;
    }
    let mut markers = build_extremum_markers(
        &[(xa, w_a)],
        (val_a, ya),
        spec_a.kind.is_min(),
        step_index,
        locale,
    );
    markers.extend(build_extremum_markers(
        &[(xb, w_b)],
        (val_b, yb),
        spec_b.kind.is_min(),
        step_index,
        locale,
    ));
    Some(finalize_opt_dto(
        spec_a,
        (span, (lo_m, hi_m)),
        &[ya, yb],
        step_index,
        (segments, markers),
        locale,
    ))
}

type PairedPoint<'a> = (&'a Expr, Expr, i64, i64);

fn extract_paired_points(solution: &Solution) -> Option<(PairedPoint<'_>, PairedPoint<'_>)> {
    let Answer::Expr(ans_expr) = &solution.answer else {
        return None;
    };
    let [val_a, val_b] = func_call_args(ans_expr, "tuple_expr", 2)? else {
        return None;
    };
    let step = solution.steps.last()?;
    let (w_a, w_b) = (step.args.first()?, step.args.get(1)?);
    let (xa, ya) = (eval_expr_micros(w_a)?, eval_expr_micros(val_a)?);
    let (xb, yb) = (eval_expr_micros(w_b)?, eval_expr_micros(val_b)?);
    Some(((val_a, w_a.clone(), xa, ya), (val_b, w_b.clone(), xb, yb)))
}

fn finalize_opt_dto(
    spec: &OptSpec,
    spans: ((i64, i64), (Option<i64>, Option<i64>)),
    opt_ys: &[i64],
    step_index: u32,
    (mut segments, mut markers): (Vec<PlotSegmentDto>, Vec<PlotMarkerDto>),
    locale: LocaleDto,
) -> PlotDataDto {
    let ((x_min, x_max), dom_bounds) = spans;
    let (y_min, y_max) = vertical_span(&segments, &markers, DEFAULT_HALF_SPAN);
    for &y in opt_ys {
        segments.push(hline(x_min, x_max, y, PlotStrokeDto::Directrix));
    }
    let intervals = add_domain_guides(
        spec,
        dom_bounds,
        (y_min, y_max),
        step_index,
        &mut segments,
        &mut markers,
    );
    function_plot_dto(
        opt_title(spec.kind.is_min(), locale),
        &spec.var,
        (x_min, x_max, y_min, y_max),
        segments,
        markers,
        intervals,
    )
}

fn domain_bounds_micros(spec: &OptSpec) -> Option<(Option<i64>, Option<i64>)> {
    let lo = match &spec.lo {
        Some((e, _)) => Some(eval_expr_micros(e)?),
        None => None,
    };
    let hi = match &spec.hi {
        Some((e, _)) => Some(eval_expr_micros(e)?),
        None => None,
    };
    Some((lo, hi))
}

fn opt_x_span(
    spec: &OptSpec,
    witnesses: &[(i64, Expr)],
    lo_m: Option<i64>,
    hi_m: Option<i64>,
) -> (i64, i64) {
    if spec.discrete_nat {
        let max_w = witnesses
            .iter()
            .map(|&(x, _)| x)
            .max()
            .unwrap_or(6 * PLOT_MICRO_SCALE);
        let right =
            (max_w + 4 * PLOT_MICRO_SCALE).clamp(10 * PLOT_MICRO_SCALE, 30 * PLOT_MICRO_SCALE);
        return (0, right);
    }
    if let (Some(a), Some(b)) = (lo_m, hi_m)
        && b > a
    {
        let pad = ((b - a) / 4).max(PLOT_MICRO_SCALE);
        return (
            a.saturating_sub(pad).max(-MAX_ABS_COORD),
            b.saturating_add(pad).min(MAX_ABS_COORD),
        );
    }
    let mut xs: Vec<i64> = witnesses.iter().map(|&(x, _)| x).collect();
    if let Some(a) = lo_m {
        xs.push(a);
    }
    if let Some(b) = hi_m {
        xs.push(b);
    }
    horizontal_span(&xs, DEFAULT_HALF_SPAN)
}

fn build_extremum_markers(
    witnesses: &[(i64, Expr)],
    opt: (&Expr, i64),
    is_min: bool,
    step_index: u32,
    locale: LocaleDto,
) -> Vec<PlotMarkerDto> {
    let (val_expr, opt_y) = opt;
    let kind = if is_min {
        PlotMarkerKindDto::LocalMin
    } else {
        PlotMarkerKindDto::LocalMax
    };
    let prefix = opt_prefix(is_min, locale);
    witnesses
        .iter()
        .map(|(x_micros, w_expr)| PlotMarkerDto {
            x_micros: *x_micros,
            y_micros: opt_y,
            label: format!("{prefix} ({w_expr}, {val_expr})"),
            kind,
            step_index: Some(step_index),
            open: false,
        })
        .collect()
}

fn add_nat_stems(eval_obj: &Expr, var: &SymbolId, x_max: i64, segments: &mut Vec<PlotSegmentDto>) {
    let max_n = (x_max / PLOT_MICRO_SCALE).clamp(1, 24);
    for n in 1..=max_n {
        let x = n * PLOT_MICRO_SCALE;
        if let Ok(y) = fixed_eval::eval(eval_obj, var, x)
            && y.abs() <= MAX_ABS_COORD
        {
            segments.push(PlotSegmentDto {
                points: vec![PlotPointDto::new(x, 0), PlotPointDto::new(x, y)],
                closed: false,
                style: PlotStrokeDto::Secondary,
            });
        }
    }
}

fn add_domain_guides(
    spec: &OptSpec,
    bounds_x: (Option<i64>, Option<i64>),
    bounds_y: (i64, i64),
    step_index: u32,
    segments: &mut Vec<PlotSegmentDto>,
    markers: &mut Vec<PlotMarkerDto>,
) -> Vec<PlotIntervalDto> {
    let (lo_m, hi_m) = bounds_x;
    let (y_min, y_max) = bounds_y;
    if lo_m.is_none() && hi_m.is_none() {
        return Vec::new();
    }
    let eval_obj = rewrite_for_eval(&spec.obj);
    for (bound_opt, x_opt) in [(&spec.lo, lo_m), (&spec.hi, hi_m)] {
        if let (Some((expr, incl)), Some(x)) = (bound_opt, x_opt) {
            segments.push(PlotSegmentDto {
                points: vec![PlotPointDto::new(x, y_min), PlotPointDto::new(x, y_max)],
                closed: false,
                style: PlotStrokeDto::Asymptote,
            });
            if !markers.iter().any(|m| (m.x_micros - x).abs() < 10) {
                let y = fixed_eval::eval(&eval_obj, &spec.var, x)
                    .ok()
                    .filter(|v| v.abs() <= MAX_ABS_COORD)
                    .unwrap_or(0);
                markers.push(PlotMarkerDto {
                    x_micros: x,
                    y_micros: y,
                    label: format!("{} = {expr}", spec.var),
                    kind: PlotMarkerKindDto::SplitZero,
                    step_index: Some(step_index),
                    open: !*incl,
                });
            }
        }
    }
    vec![PlotIntervalDto {
        left_micros: lo_m,
        right_micros: hi_m,
    }]
}

fn hline(x_min: i64, x_max: i64, y: i64, style: PlotStrokeDto) -> PlotSegmentDto {
    PlotSegmentDto {
        points: vec![PlotPointDto::new(x_min, y), PlotPointDto::new(x_max, y)],
        closed: false,
        style,
    }
}
