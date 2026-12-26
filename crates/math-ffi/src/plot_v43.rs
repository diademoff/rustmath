//! Top-level dispatcher and shared helpers for v4.3.0 step-linked 2D plots.

use std::collections::BTreeSet;

use math_core::ast::{
    Bound, Endpoint, Expr, FuncKind, Interval, MethodId, Report, Solution, SymbolId,
};
use math_core::num::Rat;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotIntervalDto, PlotMarkerDto, PlotMarkerKindDto,
};
use crate::plot_builder::eval_const_micros;

/// Handles v4.3.0 plots that must take precedence over generic M1–M4 fallbacks.
#[must_use]
pub(crate) fn build_v43_priority_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if !report.passed() {
        return None;
    }
    if crate::plot_v43_opt::is_opt_problem(&solution.problem) {
        return crate::plot_v43_opt::build_opt_plot(solution, report, locale);
    }
    if solution.method == MethodId::TrigInequality && matches!(solution.problem, Expr::System(_)) {
        return crate::plot_v43_trig::build_interval_trig_plot(solution, report, locale);
    }
    None
}

/// Builds a verified v4.3.0 2D plot when M1–M4 plot builders return `None`.
#[must_use]
pub(crate) fn build_v43_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if !report.passed() {
        return None;
    }
    crate::plot_v43_opt::build_opt_plot(solution, report, locale)
        .or_else(|| crate::plot_v43_area::build_planar_area_plot(solution, report, locale))
        .or_else(|| crate::plot_v43_trig::build_interval_trig_plot(solution, report, locale))
        .or_else(|| {
            crate::plot_v43_param_dioph::build_param_quantifier_plot(solution, report, locale)
        })
        .or_else(|| crate::plot_v43_dioph::build_diophantine_lattice_plot(solution, report, locale))
}

pub(crate) fn func_call_args<'a>(expr: &'a Expr, tag: &str, arity: usize) -> Option<&'a [Expr]> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == tag && args.len() == arity => Some(args.as_slice()),
        _ => None,
    }
}

pub(crate) fn flatten_rel(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::System(items) => items.iter().for_each(|item| flatten_rel(item, out)),
        Expr::Rel(op, left, right) => match (left.as_ref(), right.as_ref()) {
            (Expr::Rel(op1, a, b), c) => {
                flatten_rel(&Expr::rel(*op1, (**a).clone(), (**b).clone()), out);
                flatten_rel(&Expr::rel(*op, (**b).clone(), c.clone()), out);
            }
            (a, Expr::Rel(op2, b, c)) => {
                flatten_rel(&Expr::rel(*op, a.clone(), (**b).clone()), out);
                flatten_rel(&Expr::rel(*op2, (**b).clone(), (**c).clone()), out);
            }
            _ => out.push(expr.clone()),
        },
        other => out.push(other.clone()),
    }
}

pub(crate) fn diff_expr(lhs: &Expr, rhs: &Expr) -> Expr {
    Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ])
}

/// Collects mathematical variable symbols, excluding `FuncCall` operator tags.
pub(crate) fn collect_math_symbols(expr: &Expr, out: &mut BTreeSet<SymbolId>) {
    match expr {
        Expr::Symbol(s) => {
            out.insert(s.clone());
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|it| collect_math_symbols(it, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_math_symbols(a, out);
            collect_math_symbols(b, out);
        }
        Expr::FuncCall { args, .. } => {
            args.iter().for_each(|arg| collect_math_symbols(arg, out));
        }
        _ => {}
    }
}

pub(crate) fn only_math_var(expr: &Expr, var: &SymbolId) -> bool {
    let mut syms = BTreeSet::new();
    collect_math_symbols(expr, &mut syms);
    syms.len() == 1 && syms.contains(var)
}

pub(crate) fn has_math_var(expr: &Expr, var: &SymbolId) -> bool {
    let mut syms = BTreeSet::new();
    collect_math_symbols(expr, &mut syms);
    syms.contains(var)
}

/// Rewrites `cot`, `sec`, and `csc` into `sin`/`cos` quotients for `fixed_eval`.
pub(crate) fn rewrite_for_eval(expr: &Expr) -> Expr {
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(rewrite_for_eval).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(rewrite_for_eval).collect()),
        Expr::Pow(b, e) => Expr::pow(rewrite_for_eval(b), rewrite_for_eval(e)),
        Expr::Func(FuncKind::Cot, args) if args.len() == 1 => {
            let u = rewrite_for_eval(&args[0]);
            Expr::mul(vec![
                Expr::func(FuncKind::Cos, vec![u.clone()]),
                Expr::pow(Expr::func(FuncKind::Sin, vec![u]), Expr::int(-1)),
            ])
        }
        Expr::Func(FuncKind::Sec, args) if args.len() == 1 => {
            let u = rewrite_for_eval(&args[0]);
            Expr::pow(Expr::func(FuncKind::Cos, vec![u]), Expr::int(-1))
        }
        Expr::Func(FuncKind::Csc, args) if args.len() == 1 => {
            let u = rewrite_for_eval(&args[0]);
            Expr::pow(Expr::func(FuncKind::Sin, vec![u]), Expr::int(-1))
        }
        Expr::Func(kind, args) => Expr::func(*kind, args.iter().map(rewrite_for_eval).collect()),
        other => other.clone(),
    }
}

pub(crate) fn eval_expr_micros(expr: &Expr) -> Option<i64> {
    eval_const_micros(&rewrite_for_eval(expr))
}

pub(crate) fn rat_to_f64(value: &Rat) -> Option<f64> {
    let n = value.numer().to_i64()? as f64;
    let d = value.denom().to_i64()? as f64;
    (d != 0.0 && n.is_finite() && d.is_finite()).then_some(n / d)
}

pub(crate) fn ordered_xy(vars: &[SymbolId]) -> (SymbolId, SymbolId) {
    if vars.len() >= 2 && vars[1].as_str() == "x" && vars[0].as_str() == "y" {
        (vars[1].clone(), vars[0].clone())
    } else if vars.len() >= 2 {
        (vars[0].clone(), vars[1].clone())
    } else {
        (SymbolId::new("x"), SymbolId::new("y"))
    }
}

/// Converts verified `Interval`s into `PlotIntervalDto`s and open/closed endpoint markers.
pub(crate) fn extract_interval_geometry(
    intervals: &[Interval],
    var: &SymbolId,
    step_index: Option<u32>,
) -> Option<(Vec<PlotIntervalDto>, Vec<PlotMarkerDto>)> {
    let mut out_ivs = Vec::with_capacity(intervals.len());
    let mut markers: Vec<PlotMarkerDto> = Vec::new();
    for iv in intervals {
        let lo = bound_micros(iv.lower(), true)?;
        let hi = bound_micros(iv.upper(), false)?;
        out_ivs.push(PlotIntervalDto {
            left_micros: lo,
            right_micros: hi,
        });
        push_bound_marker(iv.lower(), lo, var, step_index, &mut markers);
        push_bound_marker(iv.upper(), hi, var, step_index, &mut markers);
    }
    markers.sort_by_key(|m| m.x_micros);
    Some((out_ivs, markers))
}

fn bound_micros(bound: &Bound, is_lower: bool) -> Option<Option<i64>> {
    match bound.endpoint() {
        Endpoint::NegInf if is_lower => Some(None),
        Endpoint::PosInf if !is_lower => Some(None),
        Endpoint::Finite(expr) => {
            let v = eval_expr_micros(expr)?;
            (v.abs() <= 80 * PLOT_MICRO_SCALE).then_some(Some(v))
        }
        _ => None,
    }
}

fn push_bound_marker(
    bound: &Bound,
    micros: Option<i64>,
    var: &SymbolId,
    step_index: Option<u32>,
    markers: &mut Vec<PlotMarkerDto>,
) {
    let (Some(x_micros), Endpoint::Finite(expr)) = (micros, bound.endpoint()) else {
        return;
    };
    let open = !bound.is_inclusive();
    if let Some(existing) = markers.iter_mut().find(|m| m.x_micros == x_micros) {
        existing.open = existing.open && open;
        return;
    }
    markers.push(PlotMarkerDto {
        x_micros,
        y_micros: 0,
        label: format!("{var} = {expr}"),
        kind: PlotMarkerKindDto::Intercept,
        step_index,
        open,
    });
}
