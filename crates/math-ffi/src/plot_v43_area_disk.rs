//! Disk and half-plane chord region plotter for v4.3.0 planar areas.

use std::f64::consts::TAU;

use math_core::ast::{Expr, RelOp, SymbolId};
use math_core::poly::MultiPoly;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotShadedRegionDto, PlotStrokeDto,
};
use crate::plot_builder::{from_micros, to_micros, viewport_from_points};
use crate::plot_v43::{diff_expr, rat_to_f64};
use crate::plot_v43_area::{AreaPlotParts, assemble_area_dto};
use crate::plot_v43_labels::area_label;

const ARC_STEPS: usize = 48;
const EPS: f64 = 1e-9;

#[derive(Clone, Copy, Debug)]
struct Disk2D {
    cx: f64,
    cy: f64,
    r: f64,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct HalfPlane2D {
    pub(crate) a: f64,
    pub(crate) b: f64,
    pub(crate) c: f64,
}

/// Attempts to build a 2D disk + optional half-plane chord planar area plot.
pub(crate) fn try_disk_region_plot(
    rels: &[Expr],
    axes: (&SymbolId, &SymbolId),
    area_expr: &Expr,
    step_index: u32,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let (x, y) = axes;
    let (disk_idx, disk) = rels
        .iter()
        .enumerate()
        .find_map(|(i, r)| Some((i, parse_disk(r, x, y)?)))?;
    let (cx_m, cy_m, r_m) = (to_micros(disk.cx)?, to_micros(disk.cy)?, to_micros(disk.r)?);
    if r_m <= 0 {
        return None;
    }
    let hp = rels
        .iter()
        .enumerate()
        .find_map(|(i, r)| (i != disk_idx).then(|| parse_halfplane(r, x, y)).flatten());
    let (mut segments, mut shaded) = (Vec::new(), Vec::new());
    let mut markers = vec![center_marker(disk, cx_m, cy_m, step_index)];
    let (lx, ly) = if let Some(line) = hp {
        add_disk_chord(
            disk,
            line,
            step_index,
            &mut segments,
            &mut shaded,
            &mut markers,
        )?
    } else {
        shaded.push(full_disk_polygon(disk)?);
        (cx_m, cy_m)
    };
    markers.push(area_marker(lx, ly, area_expr, step_index, locale));
    Some(finish_disk_dto(
        axes,
        (cx_m, cy_m, r_m),
        hp,
        (segments, shaded, markers),
        locale,
    ))
}

fn finish_disk_dto(
    axes: (&SymbolId, &SymbolId),
    disk_m: (i64, i64, i64),
    hp: Option<HalfPlane2D>,
    (mut segments, shaded, markers): (
        Vec<PlotSegmentDto>,
        Vec<PlotShadedRegionDto>,
        Vec<PlotMarkerDto>,
    ),
    locale: LocaleDto,
) -> PlotDataDto {
    let (cx_m, cy_m, r_m) = disk_m;
    let anchors = [
        PlotPointDto::new(cx_m.saturating_sub(r_m), cy_m.saturating_sub(r_m)),
        PlotPointDto::new(cx_m.saturating_add(r_m), cy_m.saturating_add(r_m)),
    ];
    let bounds = viewport_from_points(&anchors, PLOT_MICRO_SCALE * 2);
    if let Some(line) = hp
        && let Some(ext) = clip_line(line, bounds)
    {
        segments.push(ext);
    }
    assemble_area_dto(
        AreaPlotParts {
            x_label: axes.0.as_str().to_owned(),
            y_label: axes.1.as_str().to_owned(),
            bounds,
            equal_aspect: true,
            segments,
            shaded,
            markers,
            circles: vec![PlotCircleDto {
                cx_micros: cx_m,
                cy_micros: cy_m,
                radius_micros: r_m,
                style: PlotStrokeDto::Primary,
            }],
        },
        locale,
    )
}

fn center_marker(disk: Disk2D, cx_m: i64, cy_m: i64, step_index: u32) -> PlotMarkerDto {
    PlotMarkerDto {
        x_micros: cx_m,
        y_micros: cy_m,
        label: format!("({:.1}, {:.1})", disk.cx, disk.cy),
        kind: PlotMarkerKindDto::Center,
        step_index: Some(step_index),
        open: false,
    }
}

fn area_marker(
    x_micros: i64,
    y_micros: i64,
    area_expr: &Expr,
    step_index: u32,
    locale: LocaleDto,
) -> PlotMarkerDto {
    PlotMarkerDto {
        x_micros,
        y_micros,
        label: format!("{} = {area_expr}", area_label(locale)),
        kind: PlotMarkerKindDto::SplitZero,
        step_index: Some(step_index),
        open: false,
    }
}

fn add_disk_chord(
    disk: Disk2D,
    line: HalfPlane2D,
    step_index: u32,
    segments: &mut Vec<PlotSegmentDto>,
    shaded: &mut Vec<PlotShadedRegionDto>,
    markers: &mut Vec<PlotMarkerDto>,
) -> Option<(i64, i64)> {
    let norm = line.a.hypot(line.b);
    if norm <= EPS {
        return None;
    }
    let (nx, ny) = (line.a / norm, line.b / norm);
    let s = (line.a * disk.cx + line.b * disk.cy + line.c) / norm;
    if s >= disk.r - EPS {
        shaded.push(full_disk_polygon(disk)?);
        return Some((to_micros(disk.cx)?, to_micros(disk.cy)?));
    }
    if s <= -disk.r + EPS {
        return None;
    }
    let (mx, my) = (disk.cx - s * nx, disk.cy - s * ny);
    let half = (disk.r * disk.r - s * s).max(0.0).sqrt();
    let (p1x, p1y) = (mx - half * ny, my + half * nx);
    let (p2x, p2y) = (mx + half * ny, my - half * nx);
    let p1 = PlotPointDto::new(to_micros(p1x)?, to_micros(p1y)?);
    let p2 = PlotPointDto::new(to_micros(p2x)?, to_micros(p2y)?);
    segments.push(PlotSegmentDto {
        points: vec![p1, p2],
        closed: false,
        style: PlotStrokeDto::Secondary,
    });
    for pt in [p1, p2] {
        markers.push(PlotMarkerDto {
            x_micros: pt.x_micros,
            y_micros: pt.y_micros,
            label: String::new(),
            kind: PlotMarkerKindDto::Intercept,
            step_index: Some(step_index),
            open: false,
        });
    }
    shaded.push(arc_segment_polygon(disk, line, (p1x, p1y), (p2x, p2y))?);
    let shift = 0.5 * (disk.r + s);
    Some((to_micros(mx + shift * nx)?, to_micros(my + shift * ny)?))
}

fn arc_segment_polygon(
    disk: Disk2D,
    line: HalfPlane2D,
    p1: (f64, f64),
    p2: (f64, f64),
) -> Option<PlotShadedRegionDto> {
    let a1 = (p1.1 - disk.cy).atan2(p1.0 - disk.cx);
    let mut a2 = (p2.1 - disk.cy).atan2(p2.0 - disk.cx);
    if a2 <= a1 {
        a2 += TAU;
    }
    let mid = 0.5 * (a1 + a2);
    let mid_in =
        line.a * (disk.cx + disk.r * mid.cos()) + line.b * (disk.cy + disk.r * mid.sin()) + line.c
            >= 0.0;
    let (start, end) = if mid_in { (a1, a2) } else { (a2, a1 + TAU) };
    let mut polygon = Vec::with_capacity(ARC_STEPS + 1);
    for i in 0..=ARC_STEPS {
        let th = start + (end - start) * (i as f64) / (ARC_STEPS as f64);
        polygon.push(PlotPointDto::new(
            to_micros(disk.cx + disk.r * th.cos())?,
            to_micros(disk.cy + disk.r * th.sin())?,
        ));
    }
    Some(PlotShadedRegionDto {
        polygon,
        positive: true,
    })
}

fn full_disk_polygon(disk: Disk2D) -> Option<PlotShadedRegionDto> {
    let mut polygon = Vec::with_capacity(ARC_STEPS + 1);
    for i in 0..=ARC_STEPS {
        let th = TAU * (i as f64) / (ARC_STEPS as f64);
        polygon.push(PlotPointDto::new(
            to_micros(disk.cx + disk.r * th.cos())?,
            to_micros(disk.cy + disk.r * th.sin())?,
        ));
    }
    Some(PlotShadedRegionDto {
        polygon,
        positive: true,
    })
}

fn clip_line(line: HalfPlane2D, bounds: (i64, i64, i64, i64)) -> Option<PlotSegmentDto> {
    let (x_min, x_max, y_min, y_max) = bounds;
    let pts = if line.b.abs() <= EPS && line.a.abs() > EPS {
        let x = to_micros(-line.c / line.a)?;
        vec![PlotPointDto::new(x, y_min), PlotPointDto::new(x, y_max)]
    } else if line.b.abs() > EPS {
        let (x0, x1) = (from_micros(x_min), from_micros(x_max));
        let y0 = to_micros(-(line.a * x0 + line.c) / line.b)?;
        let y1 = to_micros(-(line.a * x1 + line.c) / line.b)?;
        vec![PlotPointDto::new(x_min, y0), PlotPointDto::new(x_max, y1)]
    } else {
        return None;
    };
    Some(PlotSegmentDto {
        points: pts,
        closed: false,
        style: PlotStrokeDto::Directrix,
    })
}

fn parse_disk(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Disk2D> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    let le = match op {
        RelOp::Le | RelOp::Lt => diff_expr(lhs, rhs),
        RelOp::Ge | RelOp::Gt => diff_expr(rhs, lhs),
        _ => return None,
    };
    let poly = MultiPoly::from_expr(&le).ok()??;
    let (mut ax2, mut ay2, mut ax, mut ay, mut c0) = (0.0, 0.0, 0.0, 0.0, 0.0);
    for (mono, coeff) in poly.terms() {
        if !mono.keys().all(|s| s == x || s == y) {
            return None;
        }
        let v = rat_to_f64(coeff)?;
        match (
            mono.get(x).copied().unwrap_or(0),
            mono.get(y).copied().unwrap_or(0),
        ) {
            (2, 0) => ax2 += v,
            (0, 2) => ay2 += v,
            (1, 0) => ax += v,
            (0, 1) => ay += v,
            (0, 0) => c0 += v,
            _ => return None,
        }
    }
    if ax2 <= EPS || (ax2 - ay2).abs() > EPS * ax2.abs().max(1.0) {
        return None;
    }
    let (cx, cy) = (-ax / (2.0 * ax2), -ay / (2.0 * ax2));
    let r2 = cx * cx + cy * cy - c0 / ax2;
    (r2 > EPS).then(|| Disk2D {
        cx,
        cy,
        r: r2.sqrt(),
    })
}

pub(crate) fn parse_halfplane(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<HalfPlane2D> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    let ge = match op {
        RelOp::Ge | RelOp::Gt => diff_expr(lhs, rhs),
        RelOp::Le | RelOp::Lt => diff_expr(rhs, lhs),
        _ => return None,
    };
    let poly = MultiPoly::from_expr(&ge).ok()??;
    let (mut a, mut b, mut c) = (0.0, 0.0, 0.0);
    for (mono, coeff) in poly.terms() {
        if !mono.keys().all(|s| s == x || s == y) {
            return None;
        }
        let v = rat_to_f64(coeff)?;
        match (
            mono.get(x).copied().unwrap_or(0),
            mono.get(y).copied().unwrap_or(0),
        ) {
            (1, 0) => a += v,
            (0, 1) => b += v,
            (0, 0) => c += v,
            _ => return None,
        }
    }
    (a.hypot(b) > EPS).then_some(HalfPlane2D { a, b, c })
}
