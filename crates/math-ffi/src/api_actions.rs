//! Deterministic, server-driven action hints derived from the request shape.
//!
//! The hints are pure functions of the parsed expression, the effective options
//! and the produced solution. They never solve, never allocate solver state and
//! never panic.

use math_core::{AnalysisMode, Answer, BaseSet, Expr, MathConst, Opts, RelOp, Solution};

use crate::dto::LocaleDto;
use crate::dto_detail::{ActionHintDto, SolveModePatchDto};

/// Builds the localized action chips offered for the current request.
pub(crate) fn available_actions(
    expr: &Expr,
    opts: &Opts,
    locale: LocaleDto,
    solution: Option<&Solution>,
) -> Vec<ActionHintDto> {
    let mut actions = Vec::new();
    if is_definite_integral(expr) {
        let mut patch = empty_patch();
        patch.area_mode = Some(!opts.area_mode());
        let label = localized(locale, "Geometric area", "Геометрическая площадь");
        actions.push(hint("area_mode", label, opts.area_mode(), patch));
    }
    if is_equation(expr) && (no_real_solution(solution) || opts.allow_complex()) {
        let mut patch = empty_patch();
        patch.allow_complex = Some(!opts.allow_complex());
        let label = localized(locale, "Complex roots", "Комплексные корни");
        actions.push(hint("allow_complex", label, opts.allow_complex(), patch));
    }
    if !is_relation(expr) && contains_imaginary(expr) {
        let active = opts.analysis_mode() == Some(AnalysisMode::ComplexPolar);
        let mut patch = empty_patch();
        if !active {
            patch.analysis_mode = Some("polar".to_owned());
        }
        let label = localized(locale, "Polar form", "Полярная форма");
        actions.push(hint("polar", label, active, patch));
    }
    if is_conic_candidate(expr) {
        let active = opts.analysis_mode() == Some(AnalysisMode::ConicSection);
        let mut patch = empty_patch();
        patch.analysis_mode = Some("conic".to_owned());
        patch.clear_target_var = true;
        let label = localized(locale, "Conic analysis", "Анализ коники");
        actions.push(hint("conic", label, active, patch));
    }
    if is_function_candidate(expr) {
        let active = opts.analysis_mode() == Some(AnalysisMode::FunctionProperties);
        let mut patch = empty_patch();
        patch.analysis_mode = Some("function".to_owned());
        patch.clear_target_var = true;
        let label = localized(locale, "Function analysis", "Исследование функции");
        actions.push(hint("function", label, active, patch));
    }
    actions
}

fn empty_patch() -> SolveModePatchDto {
    SolveModePatchDto {
        method: None,
        allow_complex: None,
        analysis_mode: None,
        area_mode: None,
        deriv_order: None,
        clear_target_var: false,
    }
}

fn hint(id: &str, label: String, active: bool, patch: SolveModePatchDto) -> ActionHintDto {
    ActionHintDto {
        id: id.to_owned(),
        label,
        active,
        patch,
    }
}

fn localized(locale: LocaleDto, en: &str, ru: &str) -> String {
    match locale {
        LocaleDto::En => en.to_owned(),
        LocaleDto::Ru => ru.to_owned(),
    }
}

fn is_relation(expr: &Expr) -> bool {
    matches!(expr, Expr::Rel(..))
}

fn is_equation(expr: &Expr) -> bool {
    matches!(expr, Expr::Rel(RelOp::Eq, ..))
}

fn is_definite_integral(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Integral {
            bounds: Some(_),
            ..
        }
    )
}

fn no_real_solution(solution: Option<&Solution>) -> bool {
    solution.is_some_and(|solution| {
        matches!(
            &solution.answer,
            Answer::NoSolution { base_set } if *base_set == BaseSet::Real
        )
    })
}

fn contains_imaginary(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::I)) || expr.any_child(contains_imaginary)
}

fn contains_square(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Pow(base, exponent)
            if matches!(**base, Expr::Symbol(_)) && is_two(exponent)
    ) || expr.any_child(contains_square)
}

fn is_two(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.to_i64() == Some(2))
}

fn is_conic_candidate(expr: &Expr) -> bool {
    is_equation(expr) && expr.free_symbols().len() == 2 && contains_square(expr)
}

fn is_function_candidate(expr: &Expr) -> bool {
    match expr {
        Expr::Rel(RelOp::Eq, lhs, _) => {
            matches!(**lhs, Expr::Symbol(_)) && (1..=2).contains(&expr.free_symbols().len())
        }
        Expr::Rel(..) => false,
        _ => expr.free_symbols().len() == 1,
    }
}
