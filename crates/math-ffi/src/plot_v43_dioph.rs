//! Step-linked 2D integer Diophantine lattice plots with constraint curves.

use std::collections::{BTreeMap, BTreeSet};
use std::f64::consts::TAU;

use math_core::ast::{Answer, BaseSet, Completeness, Expr, Report, Solution, SymbolId};
use math_core::poly::MultiPoly;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_algebra::CURVE_STEPS;
use crate::plot_builder::{
    DEFAULT_HALF_SPAN, MAX_ABS_COORD, from_micros, proved_last_step, to_micros,
    viewport_from_points,
};
use crate::plot_sampling::sample_curve;
use crate::plot_v43::{
    collect_math_symbols, diff_expr, eval_expr_micros, flatten_rel, func_call_args, ordered_xy,
    rat_to_f64,
};
use crate::plot_v43_labels::diophantine_title;

const EPS: f64 = 1e-9;
const ELLIPSE_STEPS: usize = 72;

#[derive(Debug, Default)]
struct DiophCanvas {
    segments: Vec<PlotSegmentDto>,
    circles: Vec<PlotCircleDto>,
    anchors: Vec<PlotPointDto>,
    equal_aspect: bool,
}

/// Builds a 2D integer lattice plot with constraint curves and discrete solution markers.
#[must_use]
pub(crate) fn build_diophantine_lattice_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let is_int = solution.domain.base_set == BaseSet::Integer || has_int_set_tag(&solution.problem);
    if !is_int || !report.passed() {
        return None;
    }
    let Answer::SolutionTuples {
        vars,
        tuples,
        completeness: Completeness::Complete,
    } = &solution.answer
    else {
        return None;
    };
    if vars.len() != 2 || tuples.is_empty() {
        return None;
    }
    let (x_var, y_var) = ordered_xy(vars);
    let step_index = proved_last_step(solution, report)?;
    let markers = dioph_markers(tuples, &x_var, &y_var, step_index)?;
    let mut canvas = DiophCanvas {
        anchors: markers
            .iter()
            .map(|m| PlotPointDto::new(m.x_micros, m.y_micros))
            .collect(),
        ..DiophCanvas::default()
    };
    let init_bounds = viewport_from_points(&canvas.anchors, DEFAULT_HALF_SPAN);
    for (idx, rel) in dioph_relations(&solution.problem).iter().enumerate() {
        let style = if idx == 0 {
            PlotStrokeDto::Primary
        } else {
            PlotStrokeDto::Secondary
        };
        render_dioph_curve(rel, (&x_var, &y_var), style, init_bounds, &mut canvas);
    }
    Some(assemble_dioph_dto(
        (&x_var, &y_var),
        canvas,
        markers,
        locale,
    ))
}

fn assemble_dioph_dto(
    axes: (&SymbolId, &SymbolId),
    mut canvas: DiophCanvas,
    markers: Vec<PlotMarkerDto>,
    locale: LocaleDto,
) -> PlotDataDto {
    let bounds = viewport_from_points(&canvas.anchors, DEFAULT_HALF_SPAN);
    if canvas.segments.is_empty() && canvas.circles.is_empty() {
        canvas.segments.push(PlotSegmentDto {
            points: vec![
                PlotPointDto::new(bounds.0, 0),
                PlotPointDto::new(bounds.1, 0),
            ],
            closed: false,
            style: PlotStrokeDto::Guide,
        });
    }
    PlotDataDto {
        kind: PlotKindDto::Function,
        title: diophantine_title(locale),
        x_label: axes.0.as_str().to_owned(),
        y_label: axes.1.as_str().to_owned(),
        x_min_micros: bounds.0,
        x_max_micros: bounds.1,
        y_min_micros: bounds.2,
        y_max_micros: bounds.3,
        equal_aspect: canvas.equal_aspect,
        segments: canvas.segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
        circles: canvas.circles,
        intervals: Vec::new(),
        param_slider: None,
    }
}

fn dioph_markers(
    tuples: &[BTreeMap<SymbolId, Expr>],
    x_var: &SymbolId,
    y_var: &SymbolId,
    step_index: u32,
) -> Option<Vec<PlotMarkerDto>> {
    tuples
        .iter()
        .take(32)
        .map(|map| {
            let (xe, ye) = (map.get(x_var)?, map.get(y_var)?);
            Some(PlotMarkerDto {
                x_micros: eval_expr_micros(xe)?,
                y_micros: eval_expr_micros(ye)?,
                label: format!("({xe}, {ye})"),
                kind: PlotMarkerKindDto::Intercept,
                step_index: Some(step_index),
                open: false,
            })
        })
        .collect()
}

fn dioph_relations(problem: &Expr) -> Vec<Expr> {
    let inner = match func_call_args(problem, "eval_where", 2) {
        Some([_, body]) => body,
        _ => problem,
    };
    let mut flat = Vec::new();
    flatten_rel(inner, &mut flat);
    flat.into_iter()
        .filter(|e| matches!(e, Expr::Rel(..)))
        .collect()
}

fn render_dioph_curve(
    rel: &Expr,
    axes: (&SymbolId, &SymbolId),
    style: PlotStrokeDto,
    bounds: (i64, i64, i64, i64),
    canvas: &mut DiophCanvas,
) {
    let Expr::Rel(_, lhs, rhs) = rel else {
        return;
    };
    let (x, y) = axes;
    if let Some(expr_y) = extract_cube_root_y(lhs, rhs, x, y) {
        for mut seg in sample_curve(&expr_y, x, (bounds.0, bounds.1), CURVE_STEPS, &[], &[]) {
            seg.style = style;
            canvas.segments.push(seg);
        }
        return;
    }
    let Ok(Some(poly)) = MultiPoly::from_expr(&diff_expr(lhs, rhs)) else {
        return;
    };
    let Some([a, b, c, d, e, f]) = quad_coeffs_2d(&poly, x, y) else {
        return;
    };
    if try_render_ellipse([a, b, c, d, e, f], style, canvas) {
        canvas.equal_aspect = true;
        return;
    }
    if c.abs() <= EPS && (b.abs() + e.abs()) > EPS {
        sample_rational_y(
            (a, b, d, e, f),
            style,
            (bounds.0, bounds.1),
            &mut canvas.segments,
        );
    } else if a.abs() <= EPS && b.abs() <= EPS && d.abs() > EPS {
        sample_explicit_x(
            (c, d, e, f),
            style,
            (bounds.2, bounds.3),
            &mut canvas.segments,
        );
    }
}

fn try_render_ellipse(coeffs: [f64; 6], style: PlotStrokeDto, canvas: &mut DiophCanvas) -> bool {
    let [a, b, c, d, e, f] = coeffs;
    if b.abs() > EPS || a * c <= EPS {
        return false;
    }
    let (cx, cy) = (-d / (2.0 * a), -e / (2.0 * c));
    let rhs_val = a * cx * cx + c * cy * cy - f;
    if rhs_val / a <= EPS || rhs_val / c <= EPS {
        return false;
    }
    let (rx, ry) = ((rhs_val / a).sqrt(), (rhs_val / c).sqrt());
    let (Some(cxm), Some(cym), Some(rxm), Some(rym)) =
        (to_micros(cx), to_micros(cy), to_micros(rx), to_micros(ry))
    else {
        return false;
    };
    canvas.anchors.push(PlotPointDto::new(cxm - rxm, cym - rym));
    canvas.anchors.push(PlotPointDto::new(cxm + rxm, cym + rym));
    if (rx - ry).abs() <= EPS * rx.max(1.0) {
        canvas.circles.push(PlotCircleDto {
            cx_micros: cxm,
            cy_micros: cym,
            radius_micros: rxm,
            style,
        });
        return true;
    }
    let pts: Vec<PlotPointDto> = (0..=ELLIPSE_STEPS)
        .filter_map(|i| {
            let th = TAU * (i as f64) / (ELLIPSE_STEPS as f64);
            Some(PlotPointDto::new(
                to_micros(cx + rx * th.cos())?,
                to_micros(cy + ry * th.sin())?,
            ))
        })
        .collect();
    if pts.len() >= 3 {
        canvas.segments.push(PlotSegmentDto {
            points: pts,
            closed: true,
            style,
        });
        true
    } else {
        false
    }
}

fn extract_cube_root_y(lhs: &Expr, rhs: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Expr> {
    let is_y_cube = |e: &Expr| matches!(e, Expr::Pow(b, p) if **b == Expr::Symbol(y.clone()) && **p == Expr::int(3));
    let other = if is_y_cube(lhs) {
        rhs
    } else if is_y_cube(rhs) {
        lhs
    } else {
        return None;
    };
    let mut syms = BTreeSet::new();
    collect_math_symbols(other, &mut syms);
    (syms.len() == 1 && syms.contains(x)).then(|| Expr::root(Expr::int(3), other.clone()))
}

fn quad_coeffs_2d(poly: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Option<[f64; 6]> {
    let mut out = [0.0; 6];
    for (mono, coeff) in poly.terms() {
        if !mono.keys().all(|s| s == x || s == y) {
            return None;
        }
        let v = rat_to_f64(coeff)?;
        match (
            mono.get(x).copied().unwrap_or(0),
            mono.get(y).copied().unwrap_or(0),
        ) {
            (2, 0) => out[0] += v,
            (1, 1) => out[1] += v,
            (0, 2) => out[2] += v,
            (1, 0) => out[3] += v,
            (0, 1) => out[4] += v,
            (0, 0) => out[5] += v,
            _ => return None,
        }
    }
    Some(out)
}

fn sample_rational_y(
    coeffs: (f64, f64, f64, f64, f64),
    style: PlotStrokeDto,
    range: (i64, i64),
    out: &mut Vec<PlotSegmentDto>,
) {
    let (a, b, d, e, f) = coeffs;
    let steps = 128_i64;
    let mut cur = Vec::new();
    for i in 0..=steps {
        let xm =
            range.0 + (i128::from(range.1 - range.0) * i128::from(i) / i128::from(steps)) as i64;
        let x = from_micros(xm);
        let den = b * x + e;
        if den.abs() <= 1e-6 {
            flush_seg(out, &mut cur, style);
            continue;
        }
        let Some(ym) =
            to_micros(-(a * x * x + d * x + f) / den).filter(|v| v.abs() <= MAX_ABS_COORD)
        else {
            flush_seg(out, &mut cur, style);
            continue;
        };
        if cur
            .last()
            .is_some_and(|p: &PlotPointDto| (ym - p.y_micros).abs() > 40 * PLOT_MICRO_SCALE)
        {
            flush_seg(out, &mut cur, style);
        }
        cur.push(PlotPointDto::new(xm, ym));
    }
    flush_seg(out, &mut cur, style);
}

fn sample_explicit_x(
    coeffs: (f64, f64, f64, f64),
    style: PlotStrokeDto,
    range: (i64, i64),
    out: &mut Vec<PlotSegmentDto>,
) {
    let (c, d, e, f) = coeffs;
    let steps = 128_i64;
    let mut cur = Vec::new();
    for i in 0..=steps {
        let ym =
            range.0 + (i128::from(range.1 - range.0) * i128::from(i) / i128::from(steps)) as i64;
        let y = from_micros(ym);
        let Some(xm) = to_micros(-(c * y * y + e * y + f) / d).filter(|v| v.abs() <= MAX_ABS_COORD)
        else {
            flush_seg(out, &mut cur, style);
            continue;
        };
        cur.push(PlotPointDto::new(xm, ym));
    }
    flush_seg(out, &mut cur, style);
}

fn flush_seg(out: &mut Vec<PlotSegmentDto>, cur: &mut Vec<PlotPointDto>, style: PlotStrokeDto) {
    if cur.len() >= 2 {
        out.push(PlotSegmentDto {
            points: std::mem::take(cur),
            closed: false,
            style,
        });
    } else {
        cur.clear();
    }
}

fn has_int_set_tag(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::FuncCall { name, order: 0, .. }
            if matches!(name.as_str(), "set_Z" | "set_N" | "set_N0" | "set_Z_pos" | "set_Z_nonneg")
    ) || expr.any_child(has_int_set_tag)
}
