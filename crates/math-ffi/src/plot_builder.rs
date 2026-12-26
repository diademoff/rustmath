//! Projects verified `math-core` solutions into deterministic 2D [`PlotDataDto`] payloads.

use math_core::ast::{
    Answer, AsymptoteKind, BaseSet, Confidence, Expr, ExtremumKind, FuncKind, FunctionAnalysis,
    MethodId, RelOp, Report, Solution, SymbolId,
};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_sampling::{build_definite_area_plot, split_function_samples};

const EXTREMUM: [&str; 8] = [
    "ext",
    "экстр.",
    "extremo",
    "extrémum",
    "Extremum",
    "قيمة قصوى",
    "极值",
    "extremo",
];
const INFLECTION: [&str; 8] = [
    "infl",
    "перег.",
    "inflexión",
    "inflexion",
    "Wendepunkt",
    "نقطة انعطاف",
    "拐点",
    "inflexão",
];

pub(crate) const MAX_ABS_COORD: i64 = 100 * PLOT_MICRO_SCALE;
pub(crate) const DEFAULT_HALF_SPAN: i64 = 6 * PLOT_MICRO_SCALE;

/// Builds an optional 2D plot payload for solutions that have a natural geometric view.
#[must_use]
pub(crate) fn build_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    match &solution.answer {
        Answer::FunctionAnalysis(analysis) => {
            Some(build_function_plot(solution, report, analysis, locale))
        }
        Answer::Conic(conic) => crate::plot_conic::build_conic_plot(
            conic,
            locale,
            proved_step_by_rule(solution, report, "conic_classify_canonical"),
        ),
        Answer::Complex(form) => {
            crate::plot_argand::build_complex_form_plot(solution, report, form, locale)
        }
        Answer::Eigen(eigen) => {
            crate::plot_linalg::build_eigen_plot(solution, report, eigen, locale)
        }
        Answer::Series(series) => {
            if solution.method == MethodId::SeriesRadius && series.interval.is_some() {
                crate::plot_power_series::build_power_series_plot(solution, report, series, locale)
            } else {
                crate::plot_series_ode::build_series_plot(solution, report, series, locale)
            }
        }
        Answer::Ode(ode) => crate::plot_series_ode::build_ode_plot(solution, report, ode, locale),
        Answer::Antiderivative {
            expr,
            var,
            constant,
        } => crate::plot_antideriv::build_antideriv_plot(
            solution, report, expr, var, constant, locale,
        ),
        _ => crate::plot_v43::build_v43_priority_plot(solution, report, locale)
            .or_else(|| build_method_plot(solution, report, locale))
            .or_else(|| crate::plot_v43::build_v43_plot(solution, report, locale)),
    }
}

fn build_method_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    match solution.method {
        MethodId::IntegralDefinite | MethodId::AreaSplitZeros => {
            build_definite_area_plot(solution, report, locale)
        }
        MethodId::IntegralImproper => {
            crate::plot_improper::build_improper_integral_plot(solution, report, locale)
        }
        MethodId::LimitDirect
        | MethodId::LimitAlgebraic
        | MethodId::LimitLHopital
        | MethodId::LimitTaylor => crate::plot_limit::build_limit_plot(solution, report, locale),
        MethodId::DerivStandard if matches!(solution.problem, Expr::Func(FuncKind::Grad, _)) => {
            crate::plot_grad_field::build_gradient_field_plot(solution, report, locale)
        }
        MethodId::DerivStandard if matches!(solution.problem, Expr::Deriv { order: 1, .. }) => {
            crate::plot_deriv::build_derivative_plot(solution, report, locale)
        }
        MethodId::DerivImplicit => {
            crate::plot_implicit::build_implicit_deriv_plot(solution, report, locale)
        }
        MethodId::DerivHigherOrder => {
            crate::plot_deriv::build_higher_deriv_plot(solution, report, locale)
        }
        MethodId::OdeSystem => {
            crate::plot_ode_phase::build_ode_phase_plot(solution, report, locale)
        }
        MethodId::LaplaceTransform | MethodId::InverseLaplace => {
            crate::plot_laplace::build_laplace_plot(solution, report, locale)
        }
        MethodId::TaylorExpand => {
            crate::plot_calculus_ext::build_taylor_plot(solution, report, locale)
        }
        MethodId::SumFinite => {
            crate::plot_calculus_ext::build_finite_sum_plot(solution, report, locale)
        }
        MethodId::TrigStandard => crate::plot_trig::build_trig_eval_plot(solution, report, locale),
        MethodId::PolyFactoring => {
            crate::plot_poly_factor::build_poly_factor_plot(solution, report, locale)
        }
        _ => build_m4_or_algebra_plot(solution, report, locale),
    }
}

fn build_m4_or_algebra_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    match solution.method {
        MethodId::MatrixDet => crate::plot_det2d::build_det2d_plot(solution, report, locale),
        MethodId::MatrixInverse => {
            crate::plot_mat2d::build_mat2d_inverse_plot(solution, report, locale)
        }
        MethodId::MatrixArith => crate::plot_mat2d::build_mat2d_vec_plot(solution, report, locale)
            .or_else(|| crate::plot_linalg::build_vector_plot(solution, report, locale)),
        MethodId::MatrixLu => crate::plot_mat2d_lu::build_mat2d_lu_plot(solution, report, locale),
        MethodId::MatrixRank => {
            crate::plot_mat2d_rank::build_mat2d_rank_plot(solution, report, locale)
        }
        MethodId::MatrixQr => crate::plot_mat2d::build_mat2d_qr_plot(solution, report, locale),
        MethodId::MatrixSubspace => {
            crate::plot_mat2d::build_mat2d_subspace_plot(solution, report, locale)
        }
        MethodId::VectorOps => crate::plot_linalg::build_vector_plot(solution, report, locale),
        MethodId::CombinatoricsEval => {
            crate::plot_discrete::build_combinatorics_plot(solution, report, locale)
        }
        MethodId::BinomialExpansion => {
            crate::plot_discrete::build_binomial_expansion_plot(solution, report, locale)
        }
        MethodId::ComplexArith | MethodId::ComplexPolar | MethodId::ComplexPolyRoots => {
            crate::plot_argand::build_complex_solution_plot(solution, report, locale)
        }
        _ if solution.domain.base_set == BaseSet::Complex => {
            crate::plot_argand::build_complex_solution_plot(solution, report, locale)
        }
        _ => crate::plot_algebra::build_algebra_plot(solution, report, locale),
    }
}

/// Returns `Some(index)` only when `report` passed and primary step `index` is `Proved`.
#[must_use]
pub(crate) fn proved_step_index(solution: &Solution, report: &Report, index: usize) -> Option<u32> {
    if !report.passed() {
        return None;
    }
    let step = solution.steps.get(index)?;
    let sr = report
        .step_reports
        .iter()
        .find(|entry| entry.step_index == index)?;
    if step.confidence == Confidence::Proved
        && sr.failure.is_none()
        && sr.detail_failures.is_empty()
        && sr.confidence == Some(Confidence::Proved)
    {
        u32::try_from(index).ok()
    } else {
        None
    }
}

/// Returns the index of the last primary step if it is verified with `Confidence::Proved`.
#[must_use]
pub(crate) fn proved_last_step(solution: &Solution, report: &Report) -> Option<u32> {
    let last = solution.steps.len().checked_sub(1)?;
    proved_step_index(solution, report, last)
}

/// Returns the first primary step matching `rule_id` if it is verified with `Confidence::Proved`.
#[must_use]
pub(crate) fn proved_step_by_rule(
    solution: &Solution,
    report: &Report,
    rule_id: &str,
) -> Option<u32> {
    solution.steps.iter().enumerate().find_map(|(idx, step)| {
        (step.rule.as_str() == rule_id)
            .then(|| proved_step_index(solution, report, idx))
            .flatten()
    })
}

pub(crate) fn eval_const_micros(expr: &Expr) -> Option<i64> {
    let dummy = SymbolId::new("__plot_const__");
    fixed_eval::eval(expr, &dummy, 0)
        .ok()
        .filter(|value| value.abs() <= MAX_ABS_COORD)
}

pub(crate) fn to_micros(value: f64) -> Option<i64> {
    if !value.is_finite() {
        return None;
    }
    let scaled = (value * (PLOT_MICRO_SCALE as f64)).round();
    if scaled.abs() > (MAX_ABS_COORD as f64) {
        return None;
    }
    #[allow(clippy::cast_possible_truncation)]
    Some(scaled as i64)
}

pub(crate) fn from_micros(micros: i64) -> f64 {
    (micros as f64) / (PLOT_MICRO_SCALE as f64)
}

pub(crate) fn viewport_from_points(points: &[PlotPointDto], min_half: i64) -> (i64, i64, i64, i64) {
    let mut xs: Vec<i64> = points
        .iter()
        .map(|p| p.x_micros)
        .filter(|v| v.abs() <= MAX_ABS_COORD)
        .collect();
    let mut ys: Vec<i64> = points
        .iter()
        .map(|p| p.y_micros)
        .filter(|v| v.abs() <= 20 * PLOT_MICRO_SCALE)
        .collect();
    if xs.is_empty() || ys.is_empty() {
        return (-min_half, min_half, -min_half, min_half);
    }
    xs.sort_unstable();
    ys.sort_unstable();
    let (x0, x1) = padded_bounds(xs[0], xs[xs.len() - 1], min_half);
    let (y0, y1) = padded_bounds(ys[0], ys[ys.len() - 1], min_half);
    (x0, x1, y0, y1)
}

fn padded_bounds(lo: i64, hi: i64, min_half: i64) -> (i64, i64) {
    let lo = lo.min(0);
    let hi = hi.max(0);
    let span = hi.saturating_sub(lo);
    if span < min_half {
        let mid = lo.saturating_add(hi) / 2;
        return (mid.saturating_sub(min_half), mid.saturating_add(min_half));
    }
    let pad = (span / 6).max(PLOT_MICRO_SCALE / 2);
    (lo.saturating_sub(pad), hi.saturating_add(pad))
}

fn build_function_plot(
    solution: &Solution,
    report: &Report,
    analysis: &FunctionAnalysis,
    locale: LocaleDto,
) -> PlotDataDto {
    let vertical_poles: Vec<i64> = analysis
        .asymptotes
        .iter()
        .filter(|a| a.kind == AsymptoteKind::Vertical)
        .filter_map(|a| {
            let rhs = match &a.expr {
                Expr::Rel(RelOp::Eq, _, right) => right.as_ref(),
                other => other,
            };
            eval_const_micros(rhs)
        })
        .collect();
    let mut segments = split_function_samples(&analysis.graph_samples, &vertical_poles);
    let mut all_points: Vec<PlotPointDto> = segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    let analysis_step = proved_step_by_rule(solution, report, "func_analyze_properties");
    let mut markers = function_markers(analysis, locale, analysis_step);
    for marker in &markers {
        all_points.push(PlotPointDto::new(marker.x_micros, marker.y_micros));
    }
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&all_points, DEFAULT_HALF_SPAN);
    for asymptote in &analysis.asymptotes {
        if let Some(seg) = asymptote_segment(asymptote, &analysis.var, x_min, x_max, y_min, y_max) {
            segments.push(seg);
        }
    }
    markers.truncate(24);
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale
            .pick([
                "Function Graph",
                "График функции",
                "Gráfica de la función",
                "Courbe de la fonction",
                "Funktionsgraph",
                "الرسم البياني للدالة",
                "函数图像",
                "Gráfico da função",
            ])
            .to_owned(),
        x_label: analysis.var.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: false,
        segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: None,
    }
}

fn function_markers(
    analysis: &FunctionAnalysis,
    locale: LocaleDto,
    step_index: Option<u32>,
) -> Vec<PlotMarkerDto> {
    let mut markers = Vec::new();
    for root in &analysis.x_intercepts {
        if let Some(x) = eval_const_micros(root) {
            markers.push(PlotMarkerDto {
                x_micros: x,
                y_micros: 0,
                label: format!("({root}, 0)"),
                kind: PlotMarkerKindDto::Intercept,
                step_index,
                open: false,
            });
        }
    }
    if let Some(y_expr) = &analysis.y_intercept
        && let Some(y) = eval_const_micros(y_expr)
    {
        markers.push(PlotMarkerDto {
            x_micros: 0,
            y_micros: y,
            label: format!("(0, {y_expr})"),
            kind: PlotMarkerKindDto::Intercept,
            step_index,
            open: false,
        });
    }
    push_extrema_and_inflections(analysis, locale, step_index, &mut markers);
    markers
}

fn push_extrema_and_inflections(
    analysis: &FunctionAnalysis,
    locale: LocaleDto,
    step_index: Option<u32>,
    markers: &mut Vec<PlotMarkerDto>,
) {
    for ext in &analysis.extrema {
        if let (Some(x), Some(y)) = (eval_const_micros(&ext.x), eval_const_micros(&ext.y)) {
            let (kind, prefix) = match ext.kind {
                ExtremumKind::LocalMin => (
                    PlotMarkerKindDto::LocalMin,
                    locale.pick(["min", "мин", "mín", "min", "Min.", "صغرى", "极小值", "mín"]),
                ),
                ExtremumKind::LocalMax => (
                    PlotMarkerKindDto::LocalMax,
                    locale.pick(["max", "макс", "máx", "max", "Max.", "عظمى", "极大值", "máx"]),
                ),
                _ => (PlotMarkerKindDto::LocalMin, locale.pick(EXTREMUM)),
            };
            markers.push(PlotMarkerDto {
                x_micros: x,
                y_micros: y,
                label: format!("{prefix} ({}, {})", ext.x, ext.y),
                kind,
                step_index,
                open: false,
            });
        }
    }
    for infl in &analysis.inflection_points {
        if let Some(x) = eval_const_micros(infl) {
            let y = sample_y_near(&analysis.graph_samples, x).unwrap_or(0);
            markers.push(PlotMarkerDto {
                x_micros: x,
                y_micros: y,
                label: format!("{} x={infl}", locale.pick(INFLECTION)),
                kind: PlotMarkerKindDto::Inflection,
                step_index,
                open: false,
            });
        }
    }
}

fn sample_y_near(samples: &[Vec<(i64, i64)>], target_x: i64) -> Option<i64> {
    samples
        .iter()
        .flatten()
        .min_by_key(|&&(x, _)| (x - target_x).abs())
        .map(|&(_, y)| y)
}

fn asymptote_segment(
    asymptote: &math_core::ast::Asymptote,
    var: &SymbolId,
    x_min: i64,
    x_max: i64,
    y_min: i64,
    y_max: i64,
) -> Option<PlotSegmentDto> {
    let rhs = match &asymptote.expr {
        Expr::Rel(RelOp::Eq, _, right) => right.as_ref(),
        other => other,
    };
    let points = match asymptote.kind {
        AsymptoteKind::Vertical => {
            let x = eval_const_micros(rhs)?;
            vec![PlotPointDto::new(x, y_min), PlotPointDto::new(x, y_max)]
        }
        AsymptoteKind::Horizontal => {
            let y = eval_const_micros(rhs)?;
            vec![PlotPointDto::new(x_min, y), PlotPointDto::new(x_max, y)]
        }
        AsymptoteKind::Oblique => {
            let y0 = fixed_eval::eval(rhs, var, x_min).ok()?;
            let y1 = fixed_eval::eval(rhs, var, x_max).ok()?;
            vec![PlotPointDto::new(x_min, y0), PlotPointDto::new(x_max, y1)]
        }
        _ => return None,
    };
    Some(PlotSegmentDto {
        points,
        closed: false,
        style: PlotStrokeDto::Asymptote,
    })
}
