//! Step-linked 2D plots for v4.3.0 parametric quantifier and cardinality queries.

use std::collections::BTreeSet;

use math_core::ast::{Answer, BaseSet, Completeness, Expr, RelOp, Report, Solution, SymbolId};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotIntervalDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_algebra::horizontal_span;
use crate::plot_builder::{DEFAULT_HALF_SPAN, proved_last_step};
use crate::plot_v43::{
    collect_math_symbols, eval_expr_micros, extract_interval_geometry, func_call_args,
};
use crate::plot_v43_labels::{all_reals_label, param_quantifier_title};
use crate::plot_v43_slider::build_quant_slider_plot;

/// Builds a 2D plot for a parametric quantifier/cardinality/set-inclusion query.
#[must_use]
pub(crate) fn build_param_quantifier_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.domain.base_set != BaseSet::Real
        || !report.passed()
        || !contains_quant_op(&solution.problem)
    {
        return None;
    }
    let [param] = solution.target_vars.as_slice() else {
        return None;
    };
    let step_index = proved_last_step(solution, report)?;
    if let Some((x_var, rel)) = extract_single_param_rel(&solution.problem, param)
        && let Some(plot) =
            build_quant_slider_plot(solution, &x_var, param, &rel, step_index, locale)
    {
        return Some(plot);
    }
    build_param_axis_plot(&solution.answer, param, step_index, locale)
}

pub(crate) fn contains_quant_op(expr: &Expr) -> bool {
    if let Expr::FuncCall { name, order: 0, .. } = expr
        && matches!(
            name.as_str(),
            "exists_rel"
                | "forall_rel"
                | "exists_uniq_rel"
                | "nexists_rel"
                | "card_set"
                | "set_subset"
                | "implies_rel"
        )
    {
        return true;
    }
    expr.any_child(contains_quant_op)
}

fn extract_single_param_rel(expr: &Expr, param: &SymbolId) -> Option<(SymbolId, Expr)> {
    let mut found = Vec::new();
    collect_candidate_rels(expr, param, &mut found);
    (found.len() == 1).then(|| found.remove(0))
}

fn collect_candidate_rels(expr: &Expr, param: &SymbolId, out: &mut Vec<(SymbolId, Expr)>) {
    if let Expr::Rel(op, l, r) = expr
        && matches!(
            op,
            RelOp::Eq | RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge
        )
        && func_call_args(l, "card_set", 1).is_none()
        && func_call_args(r, "card_set", 1).is_none()
        && func_call_args(l, "set_builder", 2).is_none()
        && func_call_args(r, "set_builder", 2).is_none()
    {
        let mut syms = BTreeSet::new();
        collect_math_symbols(expr, &mut syms);
        if syms.len() == 2
            && syms.contains(param)
            && let Some(x_var) = syms.into_iter().find(|s| s != param)
        {
            out.push((x_var, expr.clone()));
            return;
        }
    }
    let _ = expr.any_child(|c| {
        collect_candidate_rels(c, param, out);
        false
    });
}

fn build_param_axis_plot(
    answer: &Answer,
    param: &SymbolId,
    step_index: u32,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let (plot_ivs, mut markers) = param_axis_geometry(answer, param, step_index)?;
    let xs: Vec<i64> = markers.iter().map(|m| m.x_micros).collect();
    let (x_min, x_max) = horizontal_span(&xs, DEFAULT_HALF_SPAN);
    let segments = param_axis_segments(&plot_ivs, (x_min, x_max));
    if markers.is_empty() {
        markers.push(PlotMarkerDto {
            x_micros: 0,
            y_micros: 0,
            label: all_reals_label(locale),
            kind: PlotMarkerKindDto::Intercept,
            step_index: Some(step_index),
            open: false,
        });
    }
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: param_quantifier_title(locale),
        x_label: param.as_str().to_owned(),
        y_label: String::new(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: -PLOT_MICRO_SCALE * 2,
        y_max_micros: PLOT_MICRO_SCALE * 2,
        equal_aspect: false,
        segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: plot_ivs,
        param_slider: None,
    })
}

fn param_axis_geometry(
    answer: &Answer,
    param: &SymbolId,
    step_index: u32,
) -> Option<(Vec<PlotIntervalDto>, Vec<PlotMarkerDto>)> {
    match answer {
        Answer::IntervalSet { intervals, .. } if !intervals.is_empty() => {
            extract_interval_geometry(intervals, param, Some(step_index))
        }
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } if !roots.is_empty() => {
            let ms = roots
                .iter()
                .map(|r| {
                    Some(PlotMarkerDto {
                        x_micros: eval_expr_micros(&r.expr)?,
                        y_micros: 0,
                        label: format!("{param} = {}", r.expr),
                        kind: PlotMarkerKindDto::Intercept,
                        step_index: Some(step_index),
                        open: false,
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            Some((Vec::new(), ms))
        }
        _ => None,
    }
}

fn param_axis_segments(ivs: &[PlotIntervalDto], span: (i64, i64)) -> Vec<PlotSegmentDto> {
    let (x_min, x_max) = span;
    let mut segments = vec![PlotSegmentDto {
        points: vec![PlotPointDto::new(x_min, 0), PlotPointDto::new(x_max, 0)],
        closed: false,
        style: PlotStrokeDto::Guide,
    }];
    for iv in ivs {
        let a = iv.left_micros.unwrap_or(x_min).clamp(x_min, x_max);
        let b = iv.right_micros.unwrap_or(x_max).clamp(x_min, x_max);
        if b > a {
            segments.push(PlotSegmentDto {
                points: vec![PlotPointDto::new(a, 0), PlotPointDto::new(b, 0)],
                closed: false,
                style: PlotStrokeDto::Primary,
            });
        }
    }
    segments
}
