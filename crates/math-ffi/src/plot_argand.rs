//! Argand complex-plane 2D plot builder.

use math_core::ast::{Answer, ComplexForm, Expr, FuncKind, MathConst, Root, Solution};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotStrokeDto, PlotVectorDto,
};
use crate::plot_builder::{localized, to_micros, viewport_from_points};

/// Projects a verified complex polar form onto the Argand plane.
#[must_use]
pub(crate) fn build_complex_form_plot(
    _problem: &Expr,
    form: &ComplexForm,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    build_single_vector(&form.rectangular, form.rectangular.to_string(), locale)
}

/// Projects complex arithmetic or complex polynomial root sets onto the Argand plane.
#[must_use]
pub(crate) fn build_complex_solution_plot(
    solution: &Solution,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    match &solution.answer {
        Answer::Expr(expr) => build_single_vector(expr, format!("z = {expr}"), locale),
        Answer::RootSet { roots, .. } => build_roots_plot(roots, locale),
        _ => None,
    }
}

fn build_single_vector(expr: &Expr, label: String, locale: LocaleDto) -> Option<PlotDataDto> {
    let (re, im) = eval_complex(expr)?;
    #[allow(clippy::cast_possible_truncation)]
    let angle = (im.atan2(re).to_degrees() * 1000.0).round() as i64;
    let vector = PlotVectorDto {
        x_micros: to_micros(re)?,
        y_micros: to_micros(im)?,
        label,
        primary: true,
        angle_mdeg: Some(angle),
    };
    let mut circles = Vec::new();
    if let Some(rm) = to_micros(re.hypot(im))
        && rm > 0
    {
        circles.push(PlotCircleDto {
            cx_micros: 0,
            cy_micros: 0,
            radius_micros: rm,
            style: PlotStrokeDto::Guide,
        });
    }
    Some(finish_argand(vec![vector], Vec::new(), circles, locale))
}

fn build_roots_plot(roots: &[Root], locale: LocaleDto) -> Option<PlotDataDto> {
    let mut vectors = Vec::new();
    let mut markers = Vec::new();
    let mut radii = Vec::new();
    for (idx, root) in roots.iter().enumerate() {
        if let Some((re, im)) = eval_complex(&root.expr)
            && let (Some(xm), Some(ym)) = (to_micros(re), to_micros(im))
        {
            radii.push(re.hypot(im));
            #[allow(clippy::cast_possible_truncation)]
            let angle = (im.atan2(re).to_degrees() * 1000.0).round() as i64;
            vectors.push(PlotVectorDto {
                x_micros: xm,
                y_micros: ym,
                label: format!("z{}", idx + 1),
                primary: idx == 0,
                angle_mdeg: Some(angle),
            });
            markers.push(PlotMarkerDto {
                x_micros: xm,
                y_micros: ym,
                label: format!("z{} = {}", idx + 1, root.expr),
                kind: PlotMarkerKindDto::ComplexRoot,
            });
        }
    }
    if vectors.is_empty() {
        return None;
    }
    let mut circles = Vec::new();
    if let Some(&first_r) = radii.first()
        && first_r > 1e-6
        && radii.iter().all(|r| (r - first_r).abs() < 1e-4)
        && let Some(rm) = to_micros(first_r)
    {
        circles.push(PlotCircleDto {
            cx_micros: 0,
            cy_micros: 0,
            radius_micros: rm,
            style: PlotStrokeDto::Guide,
        });
    }
    Some(finish_argand(vectors, markers, circles, locale))
}

fn finish_argand(
    vectors: Vec<PlotVectorDto>,
    markers: Vec<PlotMarkerDto>,
    circles: Vec<PlotCircleDto>,
    locale: LocaleDto,
) -> PlotDataDto {
    let mut pts = vec![PlotPointDto::new(0, 0)];
    for v in &vectors {
        pts.push(PlotPointDto::new(v.x_micros, v.y_micros));
    }
    for c in &circles {
        pts.push(PlotPointDto::new(-c.radius_micros, -c.radius_micros));
        pts.push(PlotPointDto::new(c.radius_micros, c.radius_micros));
    }
    let (x0, x1, y0, y1) = viewport_from_points(&pts, PLOT_MICRO_SCALE * 2);
    let span = (x1 - x0).max(y1 - y0) / 2;
    let cx = (x0 + x1) / 2;
    let cy = (y0 + y1) / 2;
    PlotDataDto {
        kind: PlotKindDto::Argand,
        title: localized(locale, "Argand Complex Plane", "Комплексная плоскость"),
        x_label: "Re".to_owned(),
        y_label: "Im".to_owned(),
        x_min_micros: cx - span,
        x_max_micros: cx + span,
        y_min_micros: cy - span,
        y_max_micros: cy + span,
        equal_aspect: true,
        segments: Vec::new(),
        shaded: Vec::new(),
        markers,
        vectors,
        circles,
    }
}

fn eval_complex(expr: &Expr) -> Option<(f64, f64)> {
    match expr {
        Expr::Int(v) => Some((v.to_i64()? as f64, 0.0)),
        Expr::Rat(q) => Some((q.numer().to_i64()? as f64 / q.denom().to_i64()? as f64, 0.0)),
        Expr::Const(MathConst::Pi) => Some((std::f64::consts::PI, 0.0)),
        Expr::Const(MathConst::E) => Some((std::f64::consts::E, 0.0)),
        Expr::Const(MathConst::I) => Some((0.0, 1.0)),
        Expr::Add(items) => eval_complex_add(items),
        Expr::Mul(items) => eval_complex_mul(items),
        Expr::Pow(base, exp) => eval_complex_pow(base, exp),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let (a, b) = eval_complex(&args[0])?;
            let mag = a.hypot(b).sqrt();
            let half = b.atan2(a) / 2.0;
            Some((mag * half.cos(), mag * half.sin()))
        }
        _ => None,
    }
}

fn eval_complex_add(items: &[Expr]) -> Option<(f64, f64)> {
    let (mut re, mut im) = (0.0, 0.0);
    for item in items {
        let (a, b) = eval_complex(item)?;
        re += a;
        im += b;
    }
    Some((re, im))
}

fn eval_complex_mul(items: &[Expr]) -> Option<(f64, f64)> {
    let (mut re, mut im) = (1.0, 0.0);
    for item in items {
        let (a, b) = eval_complex(item)?;
        (re, im) = (re * a - im * b, re * b + im * a);
    }
    Some((re, im))
}

fn eval_complex_pow(base: &Expr, exp: &Expr) -> Option<(f64, f64)> {
    let (br, bi) = eval_complex(base)?;
    let (er, ei) = eval_complex(exp)?;
    if ei.abs() > 1e-12 {
        return None;
    }
    let r = br.hypot(bi);
    if r == 0.0 {
        return (er > 0.0).then_some((0.0, 0.0));
    }
    let mag = r.powf(er);
    let ang = bi.atan2(br) * er;
    Some((mag * ang.cos(), mag * ang.sin()))
}
