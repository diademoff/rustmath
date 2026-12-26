//! Piecewise-linear, absolute-value, and radical strip plots for v4.3.0 planar areas.

use math_core::ast::{Expr, FuncKind, RelOp, SymbolId};
use math_core::num::{Rat, fixed_eval};
use math_core::poly::MultiPoly;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto, PlotSegmentDto,
    PlotShadedRegionDto, PlotStrokeDto,
};
use crate::plot_algebra::CURVE_STEPS;
use crate::plot_builder::{DEFAULT_HALF_SPAN, MAX_ABS_COORD, to_micros, viewport_from_points};
use crate::plot_param::rat_to_expr;
use crate::plot_sampling::sample_curve;
use crate::plot_v43::{diff_expr, has_math_var, rat_to_f64, rewrite_for_eval};
use crate::plot_v43_area::{AreaPlotParts, assemble_area_dto};
use crate::plot_v43_labels::area_label;

const STRIP_SCAN_STEPS: i64 = 400;
const STRIP_SCAN_HALF: i64 = 20 * PLOT_MICRO_SCALE;
const STRIP_SAMPLES: i64 = 88;
const EPS: f64 = 1e-9;

type StripBounds = (Vec<Expr>, Vec<Expr>, Option<i64>, Option<i64>);

/// Attempts to build a vertical (or swapped horizontal) strip area plot `L(t) <= d <= U(t)`.
pub(crate) fn try_strip_plot(
    rels: &[Expr],
    vars: (&SymbolId, &SymbolId),
    area_expr: &Expr,
    step_index: u32,
    locale: LocaleDto,
    swapped: bool,
) -> Option<PlotDataDto> {
    let (t_var, d_var) = vars;
    let (lowers, uppers, lo_x, hi_x) = parse_strip_bounds(rels, t_var, d_var)?;
    let (x0, x1) = locate_strip_span(&lowers, &uppers, t_var, (lo_x, hi_x))?;
    let xs = strip_grid(x0, x1, &lowers, &uppers, t_var);
    let (upper_pts, lower_pts) = sample_strip_band(&lowers, &uppers, t_var, &xs, swapped)?;
    let mut polygon = upper_pts.clone();
    polygon.extend(lower_pts.iter().rev().copied());
    let segments = sample_strip_curves(&lowers, &uppers, t_var, (x0, x1), swapped);
    let markers = build_strip_markers(&upper_pts, &lower_pts, area_expr, step_index, locale)?;
    let mut all_pts = polygon.clone();
    for seg in &segments {
        all_pts.extend(seg.points.iter().copied());
    }
    let (x_axis, y_axis) = if swapped {
        (d_var, t_var)
    } else {
        (t_var, d_var)
    };
    Some(assemble_area_dto(
        AreaPlotParts {
            x_label: x_axis.as_str().to_owned(),
            y_label: y_axis.as_str().to_owned(),
            bounds: viewport_from_points(&all_pts, DEFAULT_HALF_SPAN / 2),
            equal_aspect: false,
            segments,
            shaded: vec![PlotShadedRegionDto {
                polygon,
                positive: true,
            }],
            markers,
            circles: Vec::new(),
        },
        locale,
    ))
}

fn sample_strip_curves(
    lowers: &[Expr],
    uppers: &[Expr],
    t_var: &SymbolId,
    span: (i64, i64),
    swapped: bool,
) -> Vec<PlotSegmentDto> {
    let pad = ((span.1 - span.0) / 4).max(PLOT_MICRO_SCALE);
    let range = (span.0.saturating_sub(pad), span.1.saturating_add(pad));
    let mut segments = Vec::new();
    for (list, style) in [
        (uppers, PlotStrokeDto::Primary),
        (lowers, PlotStrokeDto::Secondary),
    ] {
        for bound_fn in list {
            for mut seg in sample_curve(bound_fn, t_var, range, CURVE_STEPS, &[], &[]) {
                if swapped {
                    seg.points = seg
                        .points
                        .into_iter()
                        .map(|p| PlotPointDto::new(p.y_micros, p.x_micros))
                        .collect();
                }
                seg.style = style;
                segments.push(seg);
            }
        }
    }
    segments
}

fn build_strip_markers(
    upper_pts: &[PlotPointDto],
    lower_pts: &[PlotPointDto],
    area_expr: &Expr,
    step_index: u32,
    locale: LocaleDto,
) -> Option<Vec<PlotMarkerDto>> {
    let mk = |p: PlotPointDto, label: String, kind: PlotMarkerKindDto| PlotMarkerDto {
        x_micros: p.x_micros,
        y_micros: p.y_micros,
        label,
        kind,
        step_index: Some(step_index),
        open: false,
    };
    let (first, last) = (*upper_pts.first()?, *upper_pts.last()?);
    let mid_i = upper_pts.len() / 2;
    let mid = PlotPointDto::new(
        (upper_pts[mid_i].x_micros + lower_pts[mid_i].x_micros) / 2,
        (upper_pts[mid_i].y_micros + lower_pts[mid_i].y_micros) / 2,
    );
    let label = format!("{} = {area_expr}", area_label(locale));
    Some(vec![
        mk(first, String::new(), PlotMarkerKindDto::SplitZero),
        mk(last, String::new(), PlotMarkerKindDto::SplitZero),
        mk(mid, label, PlotMarkerKindDto::Center),
    ])
}

fn parse_strip_bounds(rels: &[Expr], t_var: &SymbolId, d_var: &SymbolId) -> Option<StripBounds> {
    let (mut lowers, mut uppers) = (Vec::new(), Vec::new());
    let (mut lo_x, mut hi_x) = (None, None);
    for rel in rels {
        let Expr::Rel(op, lhs, rhs) = rel else {
            return None;
        };
        if matches!(op, RelOp::Eq | RelOp::Neq) {
            return None;
        }
        if !has_math_var(rel, d_var) {
            let (is_lo, v) = parse_const_bound(*op, lhs, rhs, t_var)?;
            let slot = if is_lo { &mut lo_x } else { &mut hi_x };
            *slot = Some(slot.map_or(v, |p: i64| if is_lo { p.max(v) } else { p.min(v) }));
            continue;
        }
        let (is_upper, bound_expr) = isolate_linear_var(*op, lhs, rhs, d_var)?;
        let dst = if is_upper { &mut uppers } else { &mut lowers };
        dst.push(rewrite_for_eval(&bound_expr));
    }
    (!lowers.is_empty() && !uppers.is_empty()).then_some((lowers, uppers, lo_x, hi_x))
}

fn parse_const_bound(op: RelOp, lhs: &Expr, rhs: &Expr, var: &SymbolId) -> Option<(bool, i64)> {
    let diff = match op {
        RelOp::Ge | RelOp::Gt => diff_expr(lhs, rhs),
        RelOp::Le | RelOp::Lt => diff_expr(rhs, lhs),
        _ => return None,
    };
    let poly = MultiPoly::from_expr(&diff).ok()??;
    let (mut a, mut b) = (0.0, 0.0);
    for (mono, c) in poly.terms() {
        if !mono.keys().all(|s| s == var) {
            return None;
        }
        match mono.get(var).copied().unwrap_or(0) {
            1 => a += rat_to_f64(c)?,
            0 => b += rat_to_f64(c)?,
            _ => return None,
        }
    }
    (a.abs() > EPS)
        .then(|| to_micros(-b / a).map(|v| (a > 0.0, v)))
        .flatten()
}

fn isolate_linear_var(op: RelOp, lhs: &Expr, rhs: &Expr, var: &SymbolId) -> Option<(bool, Expr)> {
    let norm = match op {
        RelOp::Le | RelOp::Lt => diff_expr(lhs, rhs),
        RelOp::Ge | RelOp::Gt => diff_expr(rhs, lhs),
        _ => return None,
    };
    let mut coeff = Rat::zero();
    let mut rest = Vec::new();
    split_linear_var(&norm, var, &Rat::one(), &mut coeff, &mut rest)?;
    if coeff.is_zero() {
        return None;
    }
    let rest_expr = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    let inv = coeff.neg_val().checked_recip().ok()?;
    Some((
        coeff.is_positive(),
        Expr::mul(vec![rat_to_expr(&inv), rest_expr]),
    ))
}

fn split_linear_var(
    expr: &Expr,
    var: &SymbolId,
    scale: &Rat,
    coeff: &mut Rat,
    rest: &mut Vec<Expr>,
) -> Option<()> {
    if !has_math_var(expr, var) {
        let term = if scale.is_one() {
            expr.clone()
        } else {
            Expr::mul(vec![rat_to_expr(scale), expr.clone()])
        };
        rest.push(term);
        return Some(());
    }
    match expr {
        Expr::Symbol(s) if s == var => {
            *coeff = coeff.checked_add(scale).ok()?;
            Some(())
        }
        Expr::Add(items) => {
            for it in items {
                split_linear_var(it, var, scale, coeff, rest)?;
            }
            Some(())
        }
        Expr::Mul(items) => {
            let (mut factor, mut var_it) = (scale.clone(), None);
            for it in items {
                if let Some(r) = const_rat_expr(it) {
                    factor = factor.checked_mul(&r).ok()?;
                } else if var_it.is_none() {
                    var_it = Some(it);
                } else {
                    return None;
                }
            }
            split_linear_var(var_it?, var, &factor, coeff, rest)
        }
        _ => None,
    }
}

fn const_rat_expr(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Pow(b, e) => {
            let bv = const_rat_expr(b)?;
            let ev = const_rat_expr(e)?;
            let p = ev
                .is_integer()
                .then(|| ev.numer().to_i64())
                .flatten()
                .and_then(|n| i32::try_from(n).ok())?;
            bv.checked_pow(p).ok()
        }
        _ => None,
    }
}

fn eval_strip_gap(lowers: &[Expr], uppers: &[Expr], var: &SymbolId, x: i64) -> Option<(i64, i64)> {
    let eval_bound = |exprs: &[Expr], is_min: bool| -> Option<i64> {
        let mut acc = if is_min { i64::MAX } else { i64::MIN };
        for e in exprs {
            let v = fixed_eval::eval(e, var, x).ok()?;
            if v.abs() > MAX_ABS_COORD {
                return None;
            }
            acc = if is_min { acc.min(v) } else { acc.max(v) };
        }
        Some(acc)
    };
    Some((eval_bound(lowers, false)?, eval_bound(uppers, true)?))
}

fn locate_strip_span(
    lowers: &[Expr],
    uppers: &[Expr],
    var: &SymbolId,
    bounds: (Option<i64>, Option<i64>),
) -> Option<(i64, i64)> {
    let (scan_lo, scan_hi) = (
        bounds.0.unwrap_or(-STRIP_SCAN_HALF),
        bounds.1.unwrap_or(STRIP_SCAN_HALF),
    );
    if scan_hi <= scan_lo {
        return None;
    }
    let inside = |x: i64| eval_strip_gap(lowers, uppers, var, x).is_some_and(|(l, u)| u >= l);
    let (mut first_in, mut prev_out, mut last_in, mut next_out) = (None, None, None, None);
    for i in 0..=STRIP_SCAN_STEPS {
        let x = scan_lo
            + (i128::from(scan_hi - scan_lo) * i128::from(i) / i128::from(STRIP_SCAN_STEPS)) as i64;
        if inside(x) {
            first_in.get_or_insert(x);
            last_in = Some(x);
            next_out = None;
        } else if first_in.is_none() {
            prev_out = Some(x);
        } else if next_out.is_none() {
            next_out = Some(x);
        }
    }
    let (first, last) = (first_in?, last_in?);
    let a = prev_out.map_or(first, |o| bisect_edge(&inside, o, first));
    let b = next_out.map_or(last, |o| bisect_edge(&inside, o, last));
    (b > a + 100).then_some((a, b))
}

fn bisect_edge(inside: &impl Fn(i64) -> bool, mut out_x: i64, mut in_x: i64) -> i64 {
    for _ in 0..18 {
        let mid = out_x + (in_x - out_x) / 2;
        if mid == out_x || mid == in_x {
            break;
        }
        if inside(mid) {
            in_x = mid;
        } else {
            out_x = mid;
        }
    }
    in_x
}

fn strip_grid(a: i64, b: i64, lowers: &[Expr], uppers: &[Expr], var: &SymbolId) -> Vec<i64> {
    let mut xs = Vec::with_capacity((STRIP_SAMPLES as usize) + 8);
    for i in 0..=STRIP_SAMPLES {
        xs.push(a + (i128::from(b - a) * i128::from(i) / i128::from(STRIP_SAMPLES)) as i64);
    }
    for e in lowers.iter().chain(uppers.iter()) {
        collect_abs_kinks(e, var, a, b, &mut xs);
    }
    xs.sort_unstable();
    xs.dedup();
    xs
}

fn collect_abs_kinks(expr: &Expr, var: &SymbolId, a: i64, b: i64, out: &mut Vec<i64>) {
    if let Expr::Func(FuncKind::Abs, args) = expr
        && let [inner] = args.as_slice()
        && let Some((_, x)) = parse_const_bound(RelOp::Ge, inner, &Expr::int(0), var)
        && x > a
        && x < b
    {
        out.push(x);
    }
    let _ = expr.any_child(|c| {
        collect_abs_kinks(c, var, a, b, out);
        false
    });
}

fn sample_strip_band(
    lowers: &[Expr],
    uppers: &[Expr],
    var: &SymbolId,
    xs: &[i64],
    swapped: bool,
) -> Option<(Vec<PlotPointDto>, Vec<PlotPointDto>)> {
    let mut upper = Vec::with_capacity(xs.len());
    let mut lower = Vec::with_capacity(xs.len());
    for &x in xs {
        if let Some((lo, hi)) = eval_strip_gap(lowers, uppers, var, x)
            && hi >= lo
        {
            let (up, dn) = if swapped {
                ((hi, x), (lo, x))
            } else {
                ((x, hi), (x, lo))
            };
            upper.push(PlotPointDto::new(up.0, up.1));
            lower.push(PlotPointDto::new(dn.0, dn.1));
        }
    }
    (upper.len() >= 2).then_some((upper, lower))
}
