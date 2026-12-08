//! Projects verified `math-core` solutions into deterministic 2D [`PlotDataDto`] payloads.

use math_core::ast::{
    Answer, AsymptoteKind, Expr, ExtremumKind, FunctionAnalysis, MethodId, RelOp, Solution,
    SymbolId,
};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotShadedRegionDto, PlotStrokeDto,
};

const MAX_ABS_COORD: i64 = 100 * PLOT_MICRO_SCALE;
const DEFAULT_HALF_SPAN: i64 = 6 * PLOT_MICRO_SCALE;
const AREA_SAMPLES: i64 = 96;

/// Builds an optional 2D plot payload for solutions that have a natural geometric view.
#[must_use]
pub(crate) fn build_plot(solution: &Solution, locale: LocaleDto) -> Option<PlotDataDto> {
    match &solution.answer {
        Answer::FunctionAnalysis(analysis) => Some(build_function_plot(analysis, locale)),
        Answer::Conic(conic) => crate::plot_conic::build_conic_plot(conic, locale),
        Answer::Complex(form) => {
            crate::plot_argand::build_complex_form_plot(&solution.problem, form, locale)
        }
        _ => match solution.method {
            MethodId::IntegralDefinite | MethodId::AreaSplitZeros => {
                build_definite_area_plot(solution, locale)
            }
            MethodId::ComplexArith | MethodId::ComplexPolar | MethodId::ComplexPolyRoots => {
                crate::plot_argand::build_complex_solution_plot(solution, locale)
            }
            _ => None,
        },
    }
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

pub(crate) fn localized(locale: LocaleDto, en: &str, ru: &str) -> String {
    match locale {
        LocaleDto::En => en.to_owned(),
        LocaleDto::Ru => ru.to_owned(),
    }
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

fn build_function_plot(analysis: &FunctionAnalysis, locale: LocaleDto) -> PlotDataDto {
    let mut segments = Vec::new();
    let mut all_points = Vec::new();
    for seg in &analysis.graph_samples {
        let pts: Vec<PlotPointDto> = seg
            .iter()
            .filter(|(_, y)| y.abs() <= MAX_ABS_COORD)
            .map(|&(x, y)| PlotPointDto::new(x, y))
            .collect();
        if pts.len() >= 2 {
            all_points.extend_from_slice(&pts);
            segments.push(PlotSegmentDto {
                points: pts,
                closed: false,
                style: PlotStrokeDto::Primary,
            });
        }
    }
    let mut markers = function_markers(analysis, locale);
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
        title: localized(locale, "Function Graph", "График функции"),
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
    }
}

fn function_markers(analysis: &FunctionAnalysis, locale: LocaleDto) -> Vec<PlotMarkerDto> {
    let mut markers = Vec::new();
    for root in &analysis.x_intercepts {
        if let Some(x) = eval_const_micros(root) {
            markers.push(PlotMarkerDto {
                x_micros: x,
                y_micros: 0,
                label: format!("({root}, 0)"),
                kind: PlotMarkerKindDto::Intercept,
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
        });
    }
    for ext in &analysis.extrema {
        if let (Some(x), Some(y)) = (eval_const_micros(&ext.x), eval_const_micros(&ext.y)) {
            let (kind, prefix) = match ext.kind {
                ExtremumKind::LocalMin => {
                    (PlotMarkerKindDto::LocalMin, localized(locale, "min", "мин"))
                }
                ExtremumKind::LocalMax => (
                    PlotMarkerKindDto::LocalMax,
                    localized(locale, "max", "макс"),
                ),
                _ => (PlotMarkerKindDto::LocalMin, "ext".to_owned()),
            };
            markers.push(PlotMarkerDto {
                x_micros: x,
                y_micros: y,
                label: format!("{prefix} ({}, {})", ext.x, ext.y),
                kind,
            });
        }
    }
    for infl in &analysis.inflection_points {
        if let Some(x) = eval_const_micros(infl) {
            let y = sample_y_near(&analysis.graph_samples, x).unwrap_or(0);
            markers.push(PlotMarkerDto {
                x_micros: x,
                y_micros: y,
                label: format!("{} x={infl}", localized(locale, "infl", "перег.")),
                kind: PlotMarkerKindDto::Inflection,
            });
        }
    }
    markers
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

fn build_definite_area_plot(solution: &Solution, locale: LocaleDto) -> Option<PlotDataDto> {
    let Expr::Integral {
        body,
        var,
        bounds: Some((lo_expr, hi_expr)),
    } = &solution.problem
    else {
        return None;
    };
    let var = var.clone().unwrap_or_else(|| SymbolId::new("x"));
    let (a, b) = ordered_bounds(eval_const_micros(lo_expr)?, eval_const_micros(hi_expr)?)?;
    let pad = ((b - a) / 3).max(PLOT_MICRO_SCALE);
    let curve_segments = sample_curve_segments(
        body,
        &var,
        a.saturating_sub(pad),
        b.saturating_add(pad),
        120,
    );
    if curve_segments.is_empty() {
        return None;
    }
    let (shaded, mut markers) = build_shaded_regions(body, &var, a, b);
    markers.push(endpoint_marker(a, "a", lo_expr));
    markers.push(endpoint_marker(b, "b", hi_expr));
    let mut all_pts: Vec<PlotPointDto> = curve_segments
        .iter()
        .flat_map(|s| s.points.iter().copied())
        .collect();
    all_pts.extend([PlotPointDto::new(a, 0), PlotPointDto::new(b, 0)]);
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&all_pts, PLOT_MICRO_SCALE * 2);
    let title = if solution.method == MethodId::AreaSplitZeros {
        localized(locale, "Geometric Area", "Площадь фигуры")
    } else {
        localized(locale, "Definite Integral", "Определённый интеграл")
    };
    Some(PlotDataDto {
        kind: PlotKindDto::DefiniteArea,
        title,
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: false,
        segments: curve_segments,
        shaded,
        markers,
        vectors: Vec::new(),
        circles: Vec::new(),
    })
}

fn ordered_bounds(lo: i64, hi: i64) -> Option<(i64, i64)> {
    let (a, b) = if lo <= hi { (lo, hi) } else { (hi, lo) };
    (a != b && (b - a) <= MAX_ABS_COORD).then_some((a, b))
}

fn endpoint_marker(x_micros: i64, prefix: &str, expr: &Expr) -> PlotMarkerDto {
    PlotMarkerDto {
        x_micros,
        y_micros: 0,
        label: format!("{prefix}={expr}"),
        kind: PlotMarkerKindDto::SplitZero,
    }
}

fn sample_curve_segments(
    body: &Expr,
    var: &SymbolId,
    lo: i64,
    hi: i64,
    steps: i64,
) -> Vec<PlotSegmentDto> {
    let mut out = Vec::new();
    let mut current: Vec<PlotPointDto> = Vec::new();
    let jump = 40 * PLOT_MICRO_SCALE;
    for i in 0..=steps {
        let x = lo + (i128::from(hi - lo) * i128::from(i) / i128::from(steps)) as i64;
        let Ok(y) = fixed_eval::eval(body, var, x) else {
            flush_segment(&mut out, &mut current);
            continue;
        };
        if y.abs() > MAX_ABS_COORD {
            flush_segment(&mut out, &mut current);
            continue;
        }
        if let Some(prev) = current.last()
            && (y - prev.y_micros).abs() > jump
        {
            flush_segment(&mut out, &mut current);
        }
        current.push(PlotPointDto::new(x, y));
    }
    flush_segment(&mut out, &mut current);
    out
}

fn flush_segment(out: &mut Vec<PlotSegmentDto>, current: &mut Vec<PlotPointDto>) {
    if current.len() >= 2 {
        out.push(PlotSegmentDto {
            points: std::mem::take(current),
            closed: false,
            style: PlotStrokeDto::Primary,
        });
    } else {
        current.clear();
    }
}

fn build_shaded_regions(
    body: &Expr,
    var: &SymbolId,
    a: i64,
    b: i64,
) -> (Vec<PlotShadedRegionDto>, Vec<PlotMarkerDto>) {
    let mut regions = Vec::new();
    let mut zeros = Vec::new();
    let mut current: Vec<PlotPointDto> = Vec::new();
    let mut current_pos: Option<bool> = None;
    let mut prev: Option<(i64, i64)> = None;
    for i in 0..=AREA_SAMPLES {
        let x = a + (i128::from(b - a) * i128::from(i) / i128::from(AREA_SAMPLES)) as i64;
        let Ok(y) = fixed_eval::eval(body, var, x) else {
            flush_region(&mut regions, &mut current, &mut current_pos);
            prev = None;
            continue;
        };
        if y.abs() > MAX_ABS_COORD {
            flush_region(&mut regions, &mut current, &mut current_pos);
            prev = None;
            continue;
        }
        if y == 0 {
            if prev.is_some_and(|(_, py)| py != 0) {
                current.push(PlotPointDto::new(x, 0));
                flush_region(&mut regions, &mut current, &mut current_pos);
                zeros.push(zero_marker(x));
            }
            current.push(PlotPointDto::new(x, 0));
            prev = Some((x, 0));
            continue;
        }
        if let Some((px, py)) = prev
            && ((py > 0 && y < 0) || (py < 0 && y > 0))
        {
            let denom = i128::from(py) - i128::from(y);
            let zero_x = px + (i128::from(x - px) * i128::from(py) / denom) as i64;
            current.push(PlotPointDto::new(zero_x, 0));
            flush_region(&mut regions, &mut current, &mut current_pos);
            zeros.push(zero_marker(zero_x));
            current.push(PlotPointDto::new(zero_x, 0));
            current_pos = Some(y > 0);
        }
        if current_pos.is_none() {
            current_pos = Some(y > 0);
        }
        current.push(PlotPointDto::new(x, y));
        prev = Some((x, y));
    }
    flush_region(&mut regions, &mut current, &mut current_pos);
    (regions, zeros)
}

fn zero_marker(x_micros: i64) -> PlotMarkerDto {
    PlotMarkerDto {
        x_micros,
        y_micros: 0,
        label: format!("{:.2}", from_micros(x_micros)),
        kind: PlotMarkerKindDto::SplitZero,
    }
}

fn flush_region(
    regions: &mut Vec<PlotShadedRegionDto>,
    pts: &mut Vec<PlotPointDto>,
    positive: &mut Option<bool>,
) {
    if pts.len() >= 2
        && let (Some(first), Some(last)) = (pts.first().copied(), pts.last().copied())
    {
        let mut polygon = Vec::with_capacity(pts.len() + 2);
        polygon.push(PlotPointDto::new(first.x_micros, 0));
        polygon.extend(pts.iter().copied());
        polygon.push(PlotPointDto::new(last.x_micros, 0));
        regions.push(PlotShadedRegionDto {
            polygon,
            positive: positive.unwrap_or(true),
        });
    }
    pts.clear();
    *positive = None;
}
