//! Step-linked 2D planar region area dispatcher and L1-diamond plotter for v4.3.0.

use std::collections::BTreeSet;

use math_core::ast::{
    Answer, BaseSet, Completeness, Expr, FuncKind, Obligation, RelOp, Report, Solution, SymbolId,
};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotShadedRegionDto, PlotStrokeDto,
};
use crate::plot_builder::{
    from_micros, proved_last_step, proved_step_by_rule, to_micros, viewport_from_points,
};
use crate::plot_param::substitute;
use crate::plot_v43::{
    collect_math_symbols, eval_expr_micros, flatten_rel, func_call_args, ordered_xy,
};
use crate::plot_v43_area_disk::{HalfPlane2D, parse_halfplane, try_disk_region_plot};
use crate::plot_v43_area_strip::try_strip_plot;
use crate::plot_v43_labels::{area_label, planar_area_title};

const EPS: f64 = 1e-9;

#[derive(Debug)]
pub(crate) struct AreaPlotParts {
    pub(crate) x_label: String,
    pub(crate) y_label: String,
    pub(crate) bounds: (i64, i64, i64, i64),
    pub(crate) equal_aspect: bool,
    pub(crate) segments: Vec<PlotSegmentDto>,
    pub(crate) shaded: Vec<PlotShadedRegionDto>,
    pub(crate) markers: Vec<PlotMarkerDto>,
    pub(crate) circles: Vec<PlotCircleDto>,
}

/// Builds a verified 2D planar region plot for `area_of(...)`, `area_of(...) = A`, or `AreaCheck`.
#[must_use]
pub(crate) fn build_planar_area_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.domain.base_set != BaseSet::Real || !report.passed() {
        return None;
    }
    let (x, y, rels, area_expr, step_index) = extract_area_problem(solution, report)?;
    try_disk_region_plot(&rels, (&x, &y), &area_expr, step_index, locale)
        .or_else(|| try_diamond_plot(&rels, (&x, &y), &area_expr, step_index, locale))
        .or_else(|| try_strip_plot(&rels, (&x, &y), &area_expr, step_index, locale, false))
        .or_else(|| try_strip_plot(&rels, (&y, &x), &area_expr, step_index, locale, true))
}

pub(crate) fn assemble_area_dto(parts: AreaPlotParts, locale: LocaleDto) -> PlotDataDto {
    PlotDataDto {
        kind: PlotKindDto::DefiniteArea,
        title: planar_area_title(locale),
        x_label: parts.x_label,
        y_label: parts.y_label,
        x_min_micros: parts.bounds.0,
        x_max_micros: parts.bounds.1,
        y_min_micros: parts.bounds.2,
        y_max_micros: parts.bounds.3,
        equal_aspect: parts.equal_aspect,
        segments: parts.segments,
        shaded: parts.shaded,
        markers: parts.markers,
        vectors: Vec::new(),
        circles: parts.circles,
        intervals: Vec::new(),
        param_slider: None,
    }
}

type AreaProblem = (SymbolId, SymbolId, Vec<Expr>, Expr, u32);

fn extract_area_problem(solution: &Solution, report: &Report) -> Option<AreaProblem> {
    let has_area_check = solution
        .steps
        .iter()
        .any(|s| s.obligation == Obligation::AreaCheck);
    if has_area_check && let Answer::Expr(area_expr) = &solution.answer {
        let step_index = proved_step_by_rule(solution, report, "area_planar_region")
            .or_else(|| proved_last_step(solution, report))?;
        let (x, y, rels) = extract_region_rels(&solution.problem)?;
        return Some((x, y, rels, area_expr.clone(), step_index));
    }
    let Expr::Rel(RelOp::Eq, lhs, rhs) = &solution.problem else {
        return None;
    };
    let Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    } = &solution.answer
    else {
        return None;
    };
    let ([root], [param]) = (roots.as_slice(), solution.target_vars.as_slice()) else {
        return None;
    };
    let (region, target) = func_call_args(lhs, "area_of", 1)
        .map(|a| (&a[0], rhs.as_ref()))
        .or_else(|| func_call_args(rhs, "area_of", 1).map(|a| (&a[0], lhs.as_ref())))?;
    let step_index = proved_last_step(solution, report)?;
    let (x, y, raw_rels) = unwrap_set_builder_2d(region)?;
    let rels = raw_rels
        .iter()
        .map(|r| substitute(r, param, &root.expr))
        .collect();
    Some((x, y, rels, target.clone(), step_index))
}

fn extract_region_rels(problem: &Expr) -> Option<(SymbolId, SymbolId, Vec<Expr>)> {
    if let Some([region]) = func_call_args(problem, "area_of", 1) {
        return unwrap_set_builder_2d(region);
    }
    let Expr::System(items) = problem else {
        return None;
    };
    let mut rels = Vec::new();
    items.iter().for_each(|it| flatten_rel(it, &mut rels));
    let mut syms = BTreeSet::new();
    rels.iter().for_each(|r| collect_math_symbols(r, &mut syms));
    if syms.len() != 2 {
        return None;
    }
    let vars: Vec<SymbolId> = syms.into_iter().collect();
    let (x, y) = ordered_xy(&vars);
    Some((x, y, rels))
}

fn unwrap_set_builder_2d(expr: &Expr) -> Option<(SymbolId, SymbolId, Vec<Expr>)> {
    let [elem, cond] = func_call_args(expr, "set_builder", 2)? else {
        return None;
    };
    let (x, y) = unwrap_pair(elem)?;
    let mut rels = Vec::new();
    flatten_rel(cond, &mut rels);
    (!rels.is_empty()).then_some((x, y, rels))
}

fn unwrap_pair(expr: &Expr) -> Option<(SymbolId, SymbolId)> {
    if let Some([inner, _]) = func_call_args(expr, "set_in", 2) {
        return unwrap_pair(inner);
    }
    let [Expr::Symbol(x), Expr::Symbol(y)] = func_call_args(expr, "tuple_expr", 2)? else {
        return None;
    };
    (x != y).then(|| (x.clone(), y.clone()))
}

fn try_diamond_plot(
    rels: &[Expr],
    axes: (&SymbolId, &SymbolId),
    area_expr: &Expr,
    step_index: u32,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let (verts, center) = diamond_vertices(rels, axes)?;
    let markers = diamond_markers(&verts, center, area_expr, step_index, locale);
    let bounds = viewport_from_points(&verts, PLOT_MICRO_SCALE * 2);
    let outline = PlotSegmentDto {
        points: verts.clone(),
        closed: true,
        style: PlotStrokeDto::Primary,
    };
    let fill = PlotShadedRegionDto {
        polygon: verts,
        positive: true,
    };
    Some(assemble_area_dto(
        AreaPlotParts {
            x_label: axes.0.as_str().to_owned(),
            y_label: axes.1.as_str().to_owned(),
            bounds,
            equal_aspect: true,
            segments: vec![outline],
            shaded: vec![fill],
            markers,
            circles: Vec::new(),
        },
        locale,
    ))
}

fn diamond_vertices(
    rels: &[Expr],
    axes: (&SymbolId, &SymbolId),
) -> Option<(Vec<PlotPointDto>, PlotPointDto)> {
    let [Expr::Rel(op, lhs, rhs)] = rels else {
        return None;
    };
    let (sum_e, bound_e) = match op {
        RelOp::Le | RelOp::Lt => (lhs.as_ref(), rhs.as_ref()),
        RelOp::Ge | RelOp::Gt => (rhs.as_ref(), lhs.as_ref()),
        _ => return None,
    };
    let r = from_micros(eval_expr_micros(bound_e)?);
    if r <= EPS {
        return None;
    }
    let mut terms = Vec::new();
    flatten_add(sum_e, &mut terms);
    let [t0, t1] = terms.as_slice() else {
        return None;
    };
    let (l1, l2) = (
        parse_abs_affine(t0, axes.0, axes.1)?,
        parse_abs_affine(t1, axes.0, axes.1)?,
    );
    let det = l1.a * l2.b - l2.a * l1.b;
    if det.abs() <= EPS {
        return None;
    }
    let solve = |u: f64, v: f64| -> Option<PlotPointDto> {
        let (r1, r2) = (u - l1.c, v - l2.c);
        Some(PlotPointDto::new(
            to_micros((r1 * l2.b - r2 * l1.b) / det)?,
            to_micros((l1.a * r2 - l2.a * r1) / det)?,
        ))
    };
    let verts = vec![
        solve(r, 0.0)?,
        solve(0.0, r)?,
        solve(-r, 0.0)?,
        solve(0.0, -r)?,
    ];
    Some((verts, solve(0.0, 0.0)?))
}

fn diamond_markers(
    verts: &[PlotPointDto],
    center: PlotPointDto,
    area_expr: &Expr,
    step_index: u32,
    locale: LocaleDto,
) -> Vec<PlotMarkerDto> {
    let mut markers: Vec<PlotMarkerDto> = verts
        .iter()
        .map(|p| PlotMarkerDto {
            x_micros: p.x_micros,
            y_micros: p.y_micros,
            label: String::new(),
            kind: PlotMarkerKindDto::Vertex,
            step_index: Some(step_index),
            open: false,
        })
        .collect();
    markers.push(PlotMarkerDto {
        x_micros: center.x_micros,
        y_micros: center.y_micros,
        label: format!("{} = {area_expr}", area_label(locale)),
        kind: PlotMarkerKindDto::Center,
        step_index: Some(step_index),
        open: false,
    });
    markers
}

fn parse_abs_affine(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<HalfPlane2D> {
    let Expr::Func(FuncKind::Abs, args) = expr else {
        return None;
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    parse_halfplane(&Expr::rel(RelOp::Ge, inner.clone(), Expr::int(0)), x, y)
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|it| flatten_add(it, out)),
        other => out.push(other),
    }
}
