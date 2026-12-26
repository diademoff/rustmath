//! Parameter-slider snapshot builder for v4.3.0 quantifier and cardinality queries.

use std::collections::BTreeSet;

use math_core::ast::{
    Answer, BaseSet, Completeness, Endpoint, Expr, Opts, RelOp, Solution, SymbolId,
};
use math_core::num::{Int, Rat, fixed_eval};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotIntervalDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotParamSliderDto, PlotParamSnapshotDto, PlotPointDto, PlotShadedRegionDto,
};
use crate::plot_algebra::{CURVE_STEPS, horizontal_span, vertical_span};
use crate::plot_builder::{DEFAULT_HALF_SPAN, MAX_ABS_COORD, from_micros};
use crate::plot_param::{build_sample_values, format_rat, rat_to_expr, substitute};
use crate::plot_param_labels::{
    parametric_title, regime_double, regime_identity, regime_many, regime_none, regime_one,
};
use crate::plot_sampling::sample_curve;
use crate::plot_v43::{diff_expr, eval_expr_micros, extract_interval_geometry, rewrite_for_eval};
use crate::plot_v43_labels::{all_reals_label, interval_count_regime};

const MAX_PARAM_ABS: i64 = 20;

#[derive(Debug)]
struct SolvedRow {
    val: Rat,
    critical: bool,
    residual: Expr,
    intervals: Vec<PlotIntervalDto>,
    markers: Vec<PlotMarkerDto>,
    regime: String,
}

/// Builds a parametric exploration plot with discrete verified `PlotParamSliderDto` snapshots.
pub(crate) fn build_quant_slider_plot(
    solution: &Solution,
    x_var: &SymbolId,
    param: &SymbolId,
    rel: &Expr,
    step_index: u32,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    let residual = rewrite_for_eval(&diff_expr(lhs, rhs));
    let critical = collect_answer_critical(&solution.answer);
    let samples = if critical.is_empty() {
        (-2_i64..=2).map(|v| (Rat::from_i64(v), v == 0)).collect()
    } else {
        build_sample_values(&critical)
    };
    let (rows, focus_xs) = solve_slider_rows(
        (rel, &residual),
        (x_var, param),
        &samples,
        (*op == RelOp::Eq, step_index),
        locale,
    );
    if rows.len() < 2 {
        return None;
    }
    let (x_min, x_max) = horizontal_span(&focus_xs, DEFAULT_HALF_SPAN);
    let (snapshots, y_min, y_max) =
        sample_slider_snapshots(rows, x_var, param, (x_min, x_max), step_index);
    if snapshots.len() < 2 {
        return None;
    }
    Some(assemble_slider_dto(
        (x_var, param),
        (x_min, x_max, y_min, y_max),
        snapshots,
        locale,
    ))
}

fn assemble_slider_dto(
    vars: (&SymbolId, &SymbolId),
    bounds: (i64, i64, i64, i64),
    snapshots: Vec<PlotParamSnapshotDto>,
    locale: LocaleDto,
) -> PlotDataDto {
    let default_idx = snapshots.iter().position(|s| s.critical).unwrap_or(0);
    let init = &snapshots[default_idx];
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: parametric_title(locale),
        x_label: vars.0.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: bounds.0,
        x_max_micros: bounds.1,
        y_min_micros: bounds.2,
        y_max_micros: bounds.3,
        equal_aspect: false,
        segments: init.segments.clone(),
        shaded: init.shaded.clone().unwrap_or_default(),
        markers: init.markers.clone(),
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: Some(PlotParamSliderDto {
            param_name: vars.1.as_str().to_owned(),
            default_index: u32::try_from(default_idx).unwrap_or(0),
            snapshots,
        }),
    }
}

fn solve_slider_rows(
    exprs: (&Expr, &Expr),
    vars: (&SymbolId, &SymbolId),
    samples: &[(Rat, bool)],
    meta: (bool, u32),
    locale: LocaleDto,
) -> (Vec<SolvedRow>, Vec<i64>) {
    let (rel, residual) = exprs;
    let (x_var, param) = vars;
    let (is_eq, step_index) = meta;
    let opts = Opts::new().with_target_var(x_var.clone());
    let mut rows = Vec::new();
    let mut focus_xs = Vec::new();
    for (val, is_crit) in samples {
        let val_e = rat_to_expr(val);
        let concrete = substitute(rel, param, &val_e);
        let Ok((sub_sol, sub_rep)) = math_core::solve_with_report(&concrete, &opts) else {
            continue;
        };
        if !sub_rep.passed() {
            continue;
        }
        let Some((intervals, markers, regime)) = classify_quant_snapshot(
            &sub_sol.answer,
            x_var,
            (is_eq, *is_crit, step_index),
            locale,
        ) else {
            continue;
        };
        focus_xs.extend(markers.iter().map(|m| m.x_micros));
        rows.push(SolvedRow {
            val: val.clone(),
            critical: *is_crit,
            residual: substitute(residual, param, &val_e),
            intervals,
            markers,
            regime,
        });
    }
    (rows, focus_xs)
}

fn sample_slider_snapshots(
    rows: Vec<SolvedRow>,
    x_var: &SymbolId,
    param: &SymbolId,
    x_bounds: (i64, i64),
    step_index: u32,
) -> (Vec<PlotParamSnapshotDto>, i64, i64) {
    let mut sampled = Vec::with_capacity(rows.len());
    let (mut all_segs, mut all_markers) = (Vec::new(), Vec::new());
    for mut row in rows {
        let pins: Vec<(i64, i64)> = row
            .markers
            .iter()
            .map(|m| (m.x_micros, m.y_micros))
            .collect();
        let segs = sample_curve(&row.residual, x_var, x_bounds, CURVE_STEPS, &pins, &[]);
        if row.markers.is_empty()
            && let Ok(y0) = fixed_eval::eval(&row.residual, x_var, 0)
            && y0.abs() <= MAX_ABS_COORD
        {
            row.markers.push(PlotMarkerDto {
                x_micros: 0,
                y_micros: y0,
                label: format!("f(0) = {:.2}", from_micros(y0)),
                kind: PlotMarkerKindDto::Intercept,
                step_index: Some(step_index),
                open: false,
            });
        }
        all_segs.extend(segs.iter().cloned());
        all_markers.extend(row.markers.iter().cloned());
        sampled.push((row, segs));
    }
    let (y_min, y_max) = vertical_span(&all_segs, &all_markers, DEFAULT_HALF_SPAN);
    let mut snapshots = Vec::with_capacity(sampled.len());
    for (row, segs) in sampled {
        let shaded = (!row.intervals.is_empty())
            .then(|| shade_x_intervals(&row.intervals, x_bounds, (y_min, y_max)));
        snapshots.push(PlotParamSnapshotDto {
            param_value_label: format!("{} = {}", param.as_str(), format_rat(&row.val)),
            regime_label: row.regime,
            segments: segs,
            markers: row.markers,
            shaded,
            critical: row.critical,
        });
    }
    (snapshots, y_min, y_max)
}

fn collect_answer_critical(answer: &Answer) -> Vec<Rat> {
    let mut out = BTreeSet::new();
    let mut push = |e: &Expr| {
        if let Some(r) = bounded_rat(e) {
            out.insert(r);
        } else if let Some(m) = eval_expr_micros(e)
            && m.abs() <= MAX_PARAM_ABS * PLOT_MICRO_SCALE
        {
            let half = (m * 2 / PLOT_MICRO_SCALE).clamp(-MAX_PARAM_ABS * 2, MAX_PARAM_ABS * 2);
            if let Ok(r) = Rat::new(Int::from_i64(half), Int::from_i64(2)) {
                out.insert(r);
            }
        }
    };
    match answer {
        Answer::IntervalSet { intervals, .. } => {
            for iv in intervals {
                if let Endpoint::Finite(e) = iv.lower().endpoint() {
                    push(e);
                }
                if let Endpoint::Finite(e) = iv.upper().endpoint() {
                    push(e);
                }
            }
        }
        Answer::RootSet { roots, .. } => roots.iter().for_each(|r| push(&r.expr)),
        _ => {}
    }
    out.into_iter().collect()
}

fn bounded_rat(expr: &Expr) -> Option<Rat> {
    let r = match expr {
        Expr::Int(v) => Rat::from_int(v.clone()),
        Expr::Rat(r) => r.clone(),
        _ => return None,
    };
    let lim = Rat::from_i64(MAX_PARAM_ABS);
    (r >= lim.neg_val() && r <= lim).then_some(r)
}

type SnapClass = (Vec<PlotIntervalDto>, Vec<PlotMarkerDto>, String);

fn classify_quant_snapshot(
    answer: &Answer,
    var: &SymbolId,
    meta: (bool, bool, u32),
    locale: LocaleDto,
) -> Option<SnapClass> {
    let (is_eq, critical, step_index) = meta;
    match answer {
        Answer::Identity(_) => {
            let ivs = if is_eq {
                Vec::new()
            } else {
                vec![PlotIntervalDto {
                    left_micros: None,
                    right_micros: None,
                }]
            };
            let reg = if is_eq {
                regime_identity(locale)
            } else {
                all_reals_label(locale)
            };
            Some((ivs, Vec::new(), reg))
        }
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some((Vec::new(), Vec::new(), regime_none(critical, locale))),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => classify_root_snapshot(roots, var, critical, step_index, locale),
        Answer::IntervalSet { intervals, .. } => {
            let (ivs, markers) = extract_interval_geometry(intervals, var, Some(step_index))?;
            let reg = if ivs.len() == 1
                && ivs[0].left_micros.is_none()
                && ivs[0].right_micros.is_none()
            {
                all_reals_label(locale)
            } else {
                interval_count_regime(ivs.len(), locale)
            };
            Some((ivs, markers, reg))
        }
        _ => None,
    }
}

fn classify_root_snapshot(
    roots: &[math_core::ast::Root],
    var: &SymbolId,
    critical: bool,
    step_index: u32,
    locale: LocaleDto,
) -> Option<SnapClass> {
    let markers = roots
        .iter()
        .map(|r| {
            Some(PlotMarkerDto {
                x_micros: eval_expr_micros(&r.expr)?,
                y_micros: 0,
                label: format!("{} = {}", var.as_str(), r.expr),
                kind: PlotMarkerKindDto::Intercept,
                step_index: Some(step_index),
                open: false,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    let reg = if roots.len() == 1 && roots[0].multiplicity >= 2 {
        regime_double(locale)
    } else if roots.len() == 1 {
        regime_one(critical, locale)
    } else {
        regime_many(roots.len(), locale)
    };
    Some((Vec::new(), markers, reg))
}

fn shade_x_intervals(
    ivs: &[PlotIntervalDto],
    x_bounds: (i64, i64),
    y_bounds: (i64, i64),
) -> Vec<PlotShadedRegionDto> {
    let (x_min, x_max) = x_bounds;
    let (y_min, y_max) = y_bounds;
    let mut out = Vec::new();
    for iv in ivs {
        let a = iv.left_micros.unwrap_or(x_min).clamp(x_min, x_max);
        let b = iv.right_micros.unwrap_or(x_max).clamp(x_min, x_max);
        if b > a {
            out.push(PlotShadedRegionDto {
                polygon: vec![
                    PlotPointDto::new(a, y_min),
                    PlotPointDto::new(b, y_min),
                    PlotPointDto::new(b, y_max),
                    PlotPointDto::new(a, y_max),
                ],
                positive: true,
            });
        }
    }
    out
}
