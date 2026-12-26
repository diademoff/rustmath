//! Step-linked 2D plots for interval-bounded trigonometric systems and `set_builder`.

use std::collections::BTreeSet;

use math_core::ast::{
    Answer, BaseSet, Completeness, Expr, FuncKind, MethodId, RelOp, Report, Solution, SymbolId,
};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotIntervalDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_algebra::{CURVE_STEPS, function_plot_dto, horizontal_span, vertical_span};
use crate::plot_builder::{DEFAULT_HALF_SPAN, from_micros, proved_last_step};
use crate::plot_sampling::{build_shaded_regions, sample_curve};
use crate::plot_v43::{
    collect_math_symbols, diff_expr, eval_expr_micros, extract_interval_geometry, flatten_rel,
    func_call_args, only_math_var, rewrite_for_eval,
};
use crate::plot_v43_labels::{set_builder_title, trig_interval_title};
use crate::plot_v43_param_dioph::contains_quant_op;

/// Builds a 2D plot for an interval-bounded trig system or 1D `set_builder` solution.
#[must_use]
pub(crate) fn build_interval_trig_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.domain.base_set != BaseSet::Real
        || !report.passed()
        || contains_quant_op(&solution.problem)
    {
        return None;
    }
    let [var] = solution.target_vars.as_slice() else {
        return None;
    };
    if !only_math_var(&solution.problem, var) {
        return None;
    }
    let step_index = proved_last_step(solution, report);
    if let Some([target, cond]) = func_call_args(&solution.problem, "set_builder", 2) {
        return build_set_builder_plot(solution, var, target, cond, step_index, locale);
    }
    let Expr::System(items) = &solution.problem else {
        return None;
    };
    let (primary, lo, hi) = extract_primary_and_bounds(items, var, &solution.answer)?;
    let is_trig = has_trig_func(&primary)
        || matches!(
            solution.method,
            MethodId::TrigEquation | MethodId::TrigInequality
        );
    if !is_trig || (lo.is_none() && hi.is_none()) {
        return None;
    }
    render_bounded_1d(
        &primary,
        var,
        (lo, hi),
        &solution.answer,
        step_index,
        trig_interval_title(locale),
    )
}

fn build_set_builder_plot(
    solution: &Solution,
    var: &SymbolId,
    target: &Expr,
    cond: &Expr,
    step_index: Option<u32>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let (is_var_target, iv_lo, iv_hi) = parse_target_binder(target, var);
    if is_var_target {
        let mut flat = Vec::new();
        flatten_rel(cond, &mut flat);
        let (primary, lo, hi) = extract_primary_and_bounds(&flat, var, &solution.answer)?;
        return render_bounded_1d(
            &primary,
            var,
            (lo.or(iv_lo), hi.or(iv_hi)),
            &solution.answer,
            step_index,
            set_builder_title(locale),
        );
    }
    build_value_projection_plot(solution, var, target, step_index, locale)
}

fn build_value_projection_plot(
    solution: &Solution,
    var: &SymbolId,
    target: &Expr,
    step_index: Option<u32>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    } = &solution.answer
    else {
        return None;
    };
    let (x_min, x_max) = (-7 * PLOT_MICRO_SCALE, 7 * PLOT_MICRO_SCALE);
    let eval_target = rewrite_for_eval(target);
    let mut segments = sample_curve(&eval_target, var, (x_min, x_max), CURVE_STEPS, &[], &[]);
    if segments.is_empty() {
        return None;
    }
    let mut markers = Vec::with_capacity(roots.len());
    for root in roots {
        let y = eval_expr_micros(&root.expr)?;
        segments.push(PlotSegmentDto {
            points: vec![PlotPointDto::new(x_min, y), PlotPointDto::new(x_max, y)],
            closed: false,
            style: PlotStrokeDto::Directrix,
        });
        markers.push(PlotMarkerDto {
            x_micros: 0,
            y_micros: y,
            label: format!("y = {}", root.expr),
            kind: PlotMarkerKindDto::Intercept,
            step_index,
            open: false,
        });
    }
    let (y_min, y_max) = vertical_span(&segments, &markers, PLOT_MICRO_SCALE * 2);
    Some(function_plot_dto(
        set_builder_title(locale),
        var,
        (x_min, x_max, y_min, y_max),
        segments,
        markers,
        Vec::new(),
    ))
}

type BoundOpt = Option<(i64, bool)>;
type BoundPair = (BoundOpt, BoundOpt);

fn parse_target_binder(target: &Expr, var: &SymbolId) -> (bool, BoundOpt, BoundOpt) {
    if matches!(target, Expr::Symbol(s) if s == var) {
        return (true, None, None);
    }
    if let Some([Expr::Symbol(s), dom]) = func_call_args(target, "set_in", 2)
        && s == var
        && let Expr::FuncCall {
            name,
            order: 0,
            args,
        } = dom
        && let [a, b] = args.as_slice()
        && let (Some(am), Some(bm)) = (eval_expr_micros(a), eval_expr_micros(b))
    {
        return match name.as_str() {
            "interval_cc" => (true, Some((am, true)), Some((bm, true))),
            "interval_oo" => (true, Some((am, false)), Some((bm, false))),
            "interval_co" => (true, Some((am, true)), Some((bm, false))),
            "interval_oc" => (true, Some((am, false)), Some((bm, true))),
            _ => (true, None, None),
        };
    }
    (false, None, None)
}

fn extract_primary_and_bounds(
    raw: &[Expr],
    var: &SymbolId,
    answer: &Answer,
) -> Option<(Expr, BoundOpt, BoundOpt)> {
    let mut flat = Vec::new();
    raw.iter().for_each(|it| flatten_rel(it, &mut flat));
    let want_eq = matches!(answer, Answer::RootSet { .. });
    let (mut primary, mut lo, mut hi) = (None, None, None);
    for item in flat {
        if let Some((is_lo, v, incl)) = simple_var_bound(&item, var) {
            if is_lo {
                lo = Some((v, incl));
            } else {
                hi = Some((v, incl));
            }
            continue;
        }
        if let Expr::Rel(op, _, _) = &item {
            let ok = if want_eq {
                *op == RelOp::Eq
            } else {
                matches!(op, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge)
            };
            if ok && primary.is_none() {
                primary = Some(item);
            }
        }
    }
    Some((primary?, lo, hi))
}

fn simple_var_bound(expr: &Expr, var: &SymbolId) -> Option<(bool, i64, bool)> {
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let (c, is_lo, incl) = match (l.as_ref(), r.as_ref(), op) {
        (Expr::Symbol(s), val, RelOp::Ge | RelOp::Gt) if s == var => (val, true, *op == RelOp::Ge),
        (Expr::Symbol(s), val, RelOp::Le | RelOp::Lt) if s == var => (val, false, *op == RelOp::Le),
        (val, Expr::Symbol(s), RelOp::Le | RelOp::Lt) if s == var => (val, true, *op == RelOp::Le),
        (val, Expr::Symbol(s), RelOp::Ge | RelOp::Gt) if s == var => (val, false, *op == RelOp::Ge),
        _ => return None,
    };
    let mut syms = BTreeSet::new();
    collect_math_symbols(c, &mut syms);
    syms.is_empty()
        .then(|| eval_expr_micros(c).map(|v| (is_lo, v, incl)))
        .flatten()
}

fn render_bounded_1d(
    primary: &Expr,
    var: &SymbolId,
    bounds: BoundPair,
    answer: &Answer,
    step_index: Option<u32>,
    title: String,
) -> Option<PlotDataDto> {
    let Expr::Rel(_, lhs, rhs) = primary else {
        return None;
    };
    let residual = rewrite_for_eval(&diff_expr(lhs, rhs));
    let (mut markers, pins, plot_ivs) = answer_markers_and_ivs(answer, &residual, var, step_index)?;
    let (x_min, x_max) = bounded_span(bounds, &markers);
    let mut segments = sample_curve(&residual, var, (x_min, x_max), CURVE_STEPS, &pins, &[]);
    if segments.is_empty() {
        return None;
    }
    let (y_min, y_max) = vertical_span(&segments, &markers, PLOT_MICRO_SCALE * 2);
    let shaded = shade_intervals(&residual, var, &plot_ivs, (x_min, x_max));
    add_bound_lines(
        bounds,
        (y_min, y_max),
        step_index,
        &mut segments,
        &mut markers,
    );
    let mut dto = function_plot_dto(
        title,
        var,
        (x_min, x_max, y_min, y_max),
        segments,
        markers,
        plot_ivs,
    );
    dto.shaded = shaded;
    Some(dto)
}

fn shade_intervals(
    residual: &Expr,
    var: &SymbolId,
    plot_ivs: &[PlotIntervalDto],
    (x_min, x_max): (i64, i64),
) -> Vec<crate::dto_plot::PlotShadedRegionDto> {
    let mut shaded = Vec::new();
    for iv in plot_ivs {
        let a = iv.left_micros.unwrap_or(x_min).clamp(x_min, x_max);
        let b = iv.right_micros.unwrap_or(x_max).clamp(x_min, x_max);
        if b > a {
            shaded.extend(build_shaded_regions(residual, var, a, b).0);
        }
    }
    shaded
}

type MarkersAndIvs = (Vec<PlotMarkerDto>, Vec<(i64, i64)>, Vec<PlotIntervalDto>);

fn answer_markers_and_ivs(
    answer: &Answer,
    residual: &Expr,
    var: &SymbolId,
    step_index: Option<u32>,
) -> Option<MarkersAndIvs> {
    match answer {
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } if !roots.is_empty() => {
            let mut ms = Vec::with_capacity(roots.len());
            let mut ps = Vec::with_capacity(roots.len());
            for r in roots {
                let x = eval_expr_micros(&r.expr)?;
                ms.push(PlotMarkerDto {
                    x_micros: x,
                    y_micros: 0,
                    label: format!("{var} = {}", r.expr),
                    kind: PlotMarkerKindDto::Intercept,
                    step_index,
                    open: false,
                });
                ps.push((x, 0));
            }
            Some((ms, ps, Vec::new()))
        }
        Answer::IntervalSet { intervals, .. } if !intervals.is_empty() => {
            let (ivs, ms) = extract_interval_geometry(intervals, var, step_index)?;
            let ps = ms
                .iter()
                .filter_map(|m| {
                    Some((
                        m.x_micros,
                        fixed_eval::eval(residual, var, m.x_micros).ok()?,
                    ))
                })
                .collect();
            Some((ms, ps, ivs))
        }
        _ => None,
    }
}

fn add_bound_lines(
    bounds: BoundPair,
    y_bounds: (i64, i64),
    step_index: Option<u32>,
    segments: &mut Vec<PlotSegmentDto>,
    markers: &mut Vec<PlotMarkerDto>,
) {
    for (x, incl) in [bounds.0, bounds.1].into_iter().flatten() {
        segments.push(PlotSegmentDto {
            points: vec![
                PlotPointDto::new(x, y_bounds.0),
                PlotPointDto::new(x, y_bounds.1),
            ],
            closed: false,
            style: PlotStrokeDto::Asymptote,
        });
        if !markers.iter().any(|m| (m.x_micros - x).abs() < 10) {
            markers.push(PlotMarkerDto {
                x_micros: x,
                y_micros: 0,
                label: format!("{:.2}", from_micros(x)),
                kind: PlotMarkerKindDto::SplitZero,
                step_index,
                open: !incl,
            });
        }
    }
}

fn bounded_span(bounds: BoundPair, markers: &[PlotMarkerDto]) -> (i64, i64) {
    if let (Some((a, _)), Some((b, _))) = bounds
        && b > a
    {
        let pad = ((b - a) / 6).max(PLOT_MICRO_SCALE / 2);
        return (a.saturating_sub(pad), b.saturating_add(pad));
    }
    let mut xs: Vec<i64> = markers.iter().map(|m| m.x_micros).collect();
    xs.extend([bounds.0, bounds.1].into_iter().flatten().map(|(v, _)| v));
    horizontal_span(&xs, DEFAULT_HALF_SPAN)
}

fn has_trig_func(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Func(
            FuncKind::Sin
                | FuncKind::Cos
                | FuncKind::Tan
                | FuncKind::Cot
                | FuncKind::Sec
                | FuncKind::Csc,
            _
        )
    ) || expr.any_child(has_trig_func)
}
