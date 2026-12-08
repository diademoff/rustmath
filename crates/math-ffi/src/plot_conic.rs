//! Conic-section 2D geometry plot builder.

use std::f64::consts::TAU;

use math_core::ast::{ConicKind, ConicProperties, Expr, RelOp, SymbolId};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{
    eval_const_micros, from_micros, localized, to_micros, viewport_from_points,
};

const CONIC_STEPS: usize = 72;

type ConicPoints = (Option<(i64, i64)>, Vec<(i64, i64)>, Vec<(i64, i64)>);

/// Projects verified [`ConicProperties`] into a 2D geometric plot with foci, vertices, and guides.
#[must_use]
pub(crate) fn build_conic_plot(conic: &ConicProperties, locale: LocaleDto) -> Option<PlotDataDto> {
    if matches!(
        conic.kind,
        ConicKind::DegenerateEmpty | ConicKind::DegenerateLines | ConicKind::DegeneratePoint
    ) {
        return None;
    }
    let mut segments = Vec::new();
    let mut circles = Vec::new();
    let mut markers = Vec::new();
    let mut all_points = Vec::new();
    let (center, vertices, foci) = extract_features(conic, locale, &mut markers, &mut all_points);
    sample_conic_geometry(
        conic,
        center,
        &vertices,
        &foci,
        &mut segments,
        &mut circles,
        &mut all_points,
    );
    if segments.is_empty() && circles.is_empty() {
        return None;
    }
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&all_points, PLOT_MICRO_SCALE * 3);
    add_lines(
        &conic.asymptotes,
        PlotStrokeDto::Asymptote,
        (x_min, x_max, y_min, y_max),
        &mut segments,
    );
    add_lines(
        &conic.directrices,
        PlotStrokeDto::Directrix,
        (x_min, x_max, y_min, y_max),
        &mut segments,
    );
    Some(PlotDataDto {
        kind: PlotKindDto::Conic,
        title: conic_title(conic.kind, locale),
        x_label: "x".to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: true,
        segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
        circles,
    })
}

fn extract_features(
    conic: &ConicProperties,
    locale: LocaleDto,
    markers: &mut Vec<PlotMarkerDto>,
    all_points: &mut Vec<PlotPointDto>,
) -> ConicPoints {
    let center = conic
        .center
        .as_ref()
        .and_then(|(x, y)| Some((eval_const_micros(x)?, eval_const_micros(y)?)));
    if let Some((cx, cy)) = center {
        markers.push(PlotMarkerDto {
            x_micros: cx,
            y_micros: cy,
            label: localized(locale, "Center", "Центр"),
            kind: PlotMarkerKindDto::Center,
        });
        all_points.push(PlotPointDto::new(cx, cy));
    }
    let vertices: Vec<(i64, i64)> = conic
        .vertices
        .iter()
        .filter_map(|(x, y)| Some((eval_const_micros(x)?, eval_const_micros(y)?)))
        .collect();
    let foci: Vec<(i64, i64)> = conic
        .foci
        .iter()
        .filter_map(|(x, y)| Some((eval_const_micros(x)?, eval_const_micros(y)?)))
        .collect();
    push_labeled(
        &vertices,
        "V",
        PlotMarkerKindDto::Vertex,
        markers,
        all_points,
    );
    push_labeled(&foci, "F", PlotMarkerKindDto::Focus, markers, all_points);
    (center, vertices, foci)
}

fn push_labeled(
    coords: &[(i64, i64)],
    prefix: &str,
    kind: PlotMarkerKindDto,
    markers: &mut Vec<PlotMarkerDto>,
    all_points: &mut Vec<PlotPointDto>,
) {
    for (idx, &(x, y)) in coords.iter().enumerate() {
        markers.push(PlotMarkerDto {
            x_micros: x,
            y_micros: y,
            label: format!("{prefix}{}", idx + 1),
            kind,
        });
        all_points.push(PlotPointDto::new(x, y));
    }
}

fn conic_title(kind: ConicKind, locale: LocaleDto) -> String {
    match kind {
        ConicKind::Circle => localized(locale, "Circle", "Окружность"),
        ConicKind::Ellipse => localized(locale, "Ellipse", "Эллипс"),
        ConicKind::Parabola => localized(locale, "Parabola", "Парабола"),
        ConicKind::Hyperbola => localized(locale, "Hyperbola", "Гипербола"),
        _ => localized(locale, "Conic Section", "Коническое сечение"),
    }
}

fn sample_conic_geometry(
    conic: &ConicProperties,
    center: Option<(i64, i64)>,
    vertices: &[(i64, i64)],
    foci: &[(i64, i64)],
    segments: &mut Vec<PlotSegmentDto>,
    circles: &mut Vec<PlotCircleDto>,
    all_points: &mut Vec<PlotPointDto>,
) {
    match conic.kind {
        ConicKind::Circle => sample_circle(center, vertices, circles, all_points),
        ConicKind::Ellipse => sample_ellipse(center, vertices, foci, segments, all_points),
        ConicKind::Hyperbola => sample_hyperbola(center, vertices, foci, segments, all_points),
        ConicKind::Parabola => sample_parabola(vertices, foci, segments, all_points),
        _ => {}
    }
}

fn sample_circle(
    center: Option<(i64, i64)>,
    vertices: &[(i64, i64)],
    circles: &mut Vec<PlotCircleDto>,
    all_points: &mut Vec<PlotPointDto>,
) {
    if let (Some((cx, cy)), Some(&(vx, vy))) = (center, vertices.first()) {
        let r = from_micros(vx - cx).hypot(from_micros(vy - cy));
        if let Some(r_m) = to_micros(r)
            && r_m > 0
        {
            circles.push(PlotCircleDto {
                cx_micros: cx,
                cy_micros: cy,
                radius_micros: r_m,
                style: PlotStrokeDto::Primary,
            });
            all_points.push(PlotPointDto::new(cx - r_m, cy - r_m));
            all_points.push(PlotPointDto::new(cx + r_m, cy + r_m));
        }
    }
}

fn sample_ellipse(
    center: Option<(i64, i64)>,
    vertices: &[(i64, i64)],
    foci: &[(i64, i64)],
    segments: &mut Vec<PlotSegmentDto>,
    all_points: &mut Vec<PlotPointDto>,
) {
    let (Some((cx, cy)), Some(&(vx, vy))) = (center, vertices.first()) else {
        return;
    };
    let (cxf, cyf) = (from_micros(cx), from_micros(cy));
    let (dx, dy) = (from_micros(vx) - cxf, from_micros(vy) - cyf);
    let a = dx.hypot(dy);
    if a <= 1e-6 {
        return;
    }
    let (ux, uy) = (dx / a, dy / a);
    let c = foci.first().map_or(0.0, |&(fx, fy)| {
        (from_micros(fx) - cxf).hypot(from_micros(fy) - cyf)
    });
    let b = (a * a - c * c).max(1e-6).sqrt();
    let mut pts = Vec::with_capacity(CONIC_STEPS + 1);
    for i in 0..=CONIC_STEPS {
        let theta = TAU * (i as f64) / (CONIC_STEPS as f64);
        let (lx, ly) = (a * theta.cos(), b * theta.sin());
        if let (Some(px), Some(py)) = (
            to_micros(cxf + lx * ux - ly * uy),
            to_micros(cyf + lx * uy + ly * ux),
        ) {
            pts.push(PlotPointDto::new(px, py));
        }
    }
    if pts.len() >= 3 {
        all_points.extend_from_slice(&pts);
        segments.push(PlotSegmentDto {
            points: pts,
            closed: true,
            style: PlotStrokeDto::Primary,
        });
    }
}

fn sample_hyperbola(
    center: Option<(i64, i64)>,
    vertices: &[(i64, i64)],
    foci: &[(i64, i64)],
    segments: &mut Vec<PlotSegmentDto>,
    all_points: &mut Vec<PlotPointDto>,
) {
    let (Some((cx, cy)), Some(&(vx, vy)), Some(&(fx, fy))) =
        (center, vertices.first(), foci.first())
    else {
        return;
    };
    let (cxf, cyf) = (from_micros(cx), from_micros(cy));
    let (dx, dy) = (from_micros(vx) - cxf, from_micros(vy) - cyf);
    let a = dx.hypot(dy);
    let c = (from_micros(fx) - cxf).hypot(from_micros(fy) - cyf);
    if a <= 1e-6 || c <= a {
        return;
    }
    let b = (c * c - a * a).sqrt();
    let (ux, uy) = (dx / a, dy / a);
    for sign in [-1.0_f64, 1.0_f64] {
        let mut pts = Vec::with_capacity(49);
        for i in 0..=48 {
            let t = -1.6 + 3.2 * (i as f64) / 48.0;
            let (lx, ly) = (sign * a * t.cosh(), b * t.sinh());
            if let (Some(px), Some(py)) = (
                to_micros(cxf + lx * ux - ly * uy),
                to_micros(cyf + lx * uy + ly * ux),
            ) {
                pts.push(PlotPointDto::new(px, py));
            }
        }
        if pts.len() >= 2 {
            all_points.extend_from_slice(&pts);
            segments.push(PlotSegmentDto {
                points: pts,
                closed: false,
                style: PlotStrokeDto::Primary,
            });
        }
    }
}

fn sample_parabola(
    vertices: &[(i64, i64)],
    foci: &[(i64, i64)],
    segments: &mut Vec<PlotSegmentDto>,
    all_points: &mut Vec<PlotPointDto>,
) {
    let (Some(&(vx, vy)), Some(&(fx, fy))) = (vertices.first(), foci.first()) else {
        return;
    };
    let (vxf, vyf) = (from_micros(vx), from_micros(vy));
    let (dx, dy) = (from_micros(fx) - vxf, from_micros(fy) - vyf);
    let p = dx.hypot(dy);
    if p <= 1e-6 {
        return;
    }
    let (ux, uy) = (dx / p, dy / p);
    let max_t = (3.5 * p).clamp(2.5, 8.0);
    let mut pts = Vec::with_capacity(CONIC_STEPS + 1);
    for i in 0..=CONIC_STEPS {
        let ly = -max_t + 2.0 * max_t * (i as f64) / (CONIC_STEPS as f64);
        let lx = (ly * ly) / (4.0 * p);
        if let (Some(px), Some(py)) = (
            to_micros(vxf + lx * ux - ly * uy),
            to_micros(vyf + lx * uy + ly * ux),
        ) {
            pts.push(PlotPointDto::new(px, py));
        }
    }
    if pts.len() >= 2 {
        all_points.extend_from_slice(&pts);
        segments.push(PlotSegmentDto {
            points: pts,
            closed: false,
            style: PlotStrokeDto::Primary,
        });
    }
}

fn add_lines(
    lines: &[Expr],
    style: PlotStrokeDto,
    bounds: (i64, i64, i64, i64),
    segments: &mut Vec<PlotSegmentDto>,
) {
    let (x_min, x_max, y_min, y_max) = bounds;
    for line in lines {
        let residual = match line {
            Expr::Rel(RelOp::Eq, left, right) => Expr::add(vec![
                left.as_ref().clone(),
                Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
            ]),
            other => other.clone(),
        };
        let Some((a, b, c)) = linear_coeffs_xy(&residual) else {
            continue;
        };
        let points = if b.abs() < 1e-9 && a.abs() > 1e-9 {
            let Some(xv) = to_micros(-c / a) else {
                continue;
            };
            vec![PlotPointDto::new(xv, y_min), PlotPointDto::new(xv, y_max)]
        } else if b.abs() > 1e-9 {
            let (x0, x1) = (from_micros(x_min), from_micros(x_max));
            let (Some(y0), Some(y1)) = (to_micros((-c - a * x0) / b), to_micros((-c - a * x1) / b))
            else {
                continue;
            };
            vec![PlotPointDto::new(x_min, y0), PlotPointDto::new(x_max, y1)]
        } else {
            continue;
        };
        segments.push(PlotSegmentDto {
            points,
            closed: false,
            style,
        });
    }
}

fn linear_coeffs_xy(expr: &Expr) -> Option<(f64, f64, f64)> {
    let c = eval_xy(expr, 0.0, 0.0)?;
    let a = eval_xy(expr, 1.0, 0.0)? - c;
    let b = eval_xy(expr, 0.0, 1.0)? - c;
    (a.is_finite() && b.is_finite() && c.is_finite()).then_some((a, b, c))
}

fn eval_xy(expr: &Expr, x: f64, y: f64) -> Option<f64> {
    let x_sym = SymbolId::new("x");
    let y_sym = SymbolId::new("y");
    let substituted = substitute_xy(expr, &x_sym, x, &y_sym, y);
    eval_const_micros(&substituted).map(from_micros)
}

fn substitute_xy(expr: &Expr, x_sym: &SymbolId, x: f64, y_sym: &SymbolId, y: f64) -> Expr {
    match expr {
        Expr::Symbol(s) if s == x_sym => Expr::int(x as i64),
        Expr::Symbol(s) if s == y_sym => Expr::int(y as i64),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| substitute_xy(i, x_sym, x, y_sym, y))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| substitute_xy(i, x_sym, x, y_sym, y))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            substitute_xy(b, x_sym, x, y_sym, y),
            substitute_xy(e, x_sym, x, y_sym, y),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter()
                .map(|a| substitute_xy(a, x_sym, x, y_sym, y))
                .collect(),
        ),
        other => other.clone(),
    }
}
