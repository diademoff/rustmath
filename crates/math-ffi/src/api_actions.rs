//! Deterministic, server-driven action hints derived from the request shape.
//!
//! The hints are pure functions of the parsed expression, the effective options
//! and the produced solution. They never solve, never allocate solver state and
//! never panic.

use math_core::{AnalysisMode, Answer, BaseSet, Expr, MathConst, MethodId, Opts, RelOp, Solution};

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
        let label = localized(locale, "Solve over ℂ", "Решить в ℂ");
        actions.push(hint("allow_complex", label, opts.allow_complex(), patch));
    }
    push_analysis_actions(&mut actions, expr, opts, locale);
    if is_binomial_candidate(expr) || opts.method() == Some(MethodId::BinomialExpansion) {
        let active = opts.method() == Some(MethodId::BinomialExpansion);
        let mut patch = empty_patch();
        if active {
            patch.clear_method = true;
        } else {
            patch.method = Some("binomial_expansion".to_owned());
        }
        let label = localized(locale, "Expand binomial", "Разложить бином");
        actions.push(hint("binomial", label, active, patch));
    }
    if is_square_matrix(expr) {
        push_matrix_actions(&mut actions, opts, locale);
    }
    actions
}

fn push_analysis_actions(
    actions: &mut Vec<ActionHintDto>,
    expr: &Expr,
    opts: &Opts,
    locale: LocaleDto,
) {
    if (!is_relation(expr) && contains_imaginary(expr))
        || opts.analysis_mode() == Some(AnalysisMode::ComplexPolar)
    {
        let label = localized(locale, "Polar form", "Полярная форма");
        push_analysis_hint(
            actions,
            opts,
            AnalysisMode::ComplexPolar,
            "polar",
            label,
            false,
        );
    }
    if is_conic_candidate(expr) || opts.analysis_mode() == Some(AnalysisMode::ConicSection) {
        let label = localized(locale, "Classify conic", "Классифицировать конику");
        push_analysis_hint(
            actions,
            opts,
            AnalysisMode::ConicSection,
            "conic",
            label,
            true,
        );
    }
    if is_function_candidate(expr) || opts.analysis_mode() == Some(AnalysisMode::FunctionProperties)
    {
        let label = localized(locale, "Analyze function", "Исследовать функцию");
        push_analysis_hint(
            actions,
            opts,
            AnalysisMode::FunctionProperties,
            "function",
            label,
            true,
        );
    }
}

fn push_analysis_hint(
    actions: &mut Vec<ActionHintDto>,
    opts: &Opts,
    mode: AnalysisMode,
    id: &str,
    label: String,
    clear_target_var: bool,
) {
    let active = opts.analysis_mode() == Some(mode);
    let mut patch = empty_patch();
    if active {
        patch.clear_analysis_mode = true;
    } else {
        patch.analysis_mode = Some(id.to_owned());
        patch.clear_target_var = clear_target_var;
    }
    actions.push(hint(id, label, active, patch));
}

fn push_matrix_actions(actions: &mut Vec<ActionHintDto>, opts: &Opts, locale: LocaleDto) {
    let candidates = [
        (
            "matrix_inverse",
            MethodId::MatrixInverse,
            "Inverse",
            "Обратная матрица",
        ),
        ("matrix_rank", MethodId::MatrixRank, "Rank", "Ранг"),
        (
            "matrix_eigen",
            MethodId::MatrixEigen,
            "Eigenvalues",
            "Собственные значения",
        ),
        (
            "matrix_det",
            MethodId::MatrixDet,
            "Determinant",
            "Определитель",
        ),
    ];
    for (id, method, en, ru) in candidates {
        let active = opts.method() == Some(method);
        let mut patch = empty_patch();
        if active {
            patch.clear_method = true;
        } else {
            patch.method = Some(method.as_str().to_owned());
        }
        let label = localized(locale, en, ru);
        actions.push(hint(id, label, active, patch));
    }
}

fn empty_patch() -> SolveModePatchDto {
    SolveModePatchDto {
        method: None,
        allow_complex: None,
        analysis_mode: None,
        area_mode: None,
        deriv_order: None,
        clear_target_var: false,
        clear_analysis_mode: false,
        clear_method: false,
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

fn is_binomial_candidate(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Pow(base, exponent)
            if matches!(base.as_ref(), Expr::Add(terms) if terms.len() == 2)
                && matches!(exponent.as_ref(), Expr::Int(value) if value.to_i64().is_some_and(|n| (2..=12).contains(&n)))
    )
}

fn is_square_matrix(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Matrix(rows) if !rows.is_empty() && rows.iter().all(|row| row.len() == rows.len())
    )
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
