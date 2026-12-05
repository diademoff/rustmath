//! Pass-through functions from flat DTOs to `math-core` and `math-steps`.
//!
//! The flow is strictly: parse -> convert -> solve -> verify -> render -> map
//! into DTOs. No math logic lives here.

use math_core::{
    AlternativeSolution, Confidence, Expr, MethodId, Opts, ParseError, Report, Solution, SymbolId,
    Unsupported, parse_protocol, solve, to_expr, verify,
};
use math_steps::{AlternativeCard, Locale, StepCard, render_solution, render_unsupported};

use crate::dto::{
    AlternativeDto, ErrorCodeDto, LocaleDto, ParseResponse, SolveErrorDto, SolveRequest,
    SolveResponse, StepCardDto, VerifySummaryDto,
};

/// Parses a protocol input without solving it.
#[must_use]
pub fn ffi_parse(protocol_input: &str) -> ParseResponse {
    let node = match parse_protocol(protocol_input) {
        Ok(node) => node,
        Err(error) => return parse_failure(&error, LocaleDto::En),
    };
    let expr = match to_expr(&node) {
        Ok(expr) => expr,
        Err(error) => return parse_failure(&error, LocaleDto::En),
    };
    ParseResponse {
        ok: true,
        canonical_display: Some(node.to_string()),
        node_kind: Some(node.kind.as_str().to_owned()),
        contains_opaque: contains_opaque(&expr),
        error: None,
    }
}

/// Solves a protocol request and renders the result in the requested locale.
#[must_use]
pub fn ffi_solve(request: &SolveRequest) -> SolveResponse {
    let locale = locale_of(request.locale);
    match solve_checked(request) {
        Ok((solution, report)) => match render_solution(&solution, locale) {
            Ok(didactic) => {
                let alternative_forms =
                    crate::alt_forms::alternative_forms(&solution.answer, &didactic.answer);
                SolveResponse {
                    ok: true,
                    problem: didactic.problem,
                    method_id: solution.method.as_str().to_owned(),
                    method_label: didactic.method_label,
                    answer: didactic.answer,
                    alternative_forms,
                    domain: didactic.domain,
                    steps: map_steps(&didactic.steps),
                    alternatives: map_alternatives(&solution.alternatives, &didactic.alternatives),
                    verify: VerifySummaryDto {
                        passed: report.passed(),
                        step_count: to_u32(total_step_count(&report)),
                        overall_confidence: confidence_label(report.overall_confidence()),
                        confidence_label: didactic.confidence_label,
                    },
                    error: None,
                }
            }
            Err(error) => error_response(
                request,
                ErrorCodeDto::InternalRenderError,
                fixed_message(ErrorCodeDto::InternalRenderError, request.locale),
                error.to_string(),
            ),
        },
        Err(error) => error_response(request, error.code, error.message, error.detail),
    }
}

/// Convenience JSON-in/JSON-out bridge for headless tooling and tests.
///
/// Never panics: malformed request JSON becomes a `ParseError` response.
#[must_use]
pub fn ffi_solve_json(request_json: &str) -> String {
    let response = match serde_json::from_str::<SolveRequest>(request_json) {
        Ok(request) => ffi_solve(&request),
        Err(error) => error_response(
            &SolveRequest::default(),
            ErrorCodeDto::ParseError,
            fixed_message(ErrorCodeDto::ParseError, LocaleDto::En),
            error.to_string(),
        ),
    };
    serde_json::to_string(&response).unwrap_or_else(|_| "{\"ok\":false}".to_owned())
}

fn solve_checked(request: &SolveRequest) -> Result<(Solution, Report), SolveErrorDto> {
    let node =
        parse_protocol(&request.protocol_input).map_err(|e| parse_error(&e, request.locale))?;
    let expr = to_expr(&node).map_err(|e| parse_error(&e, request.locale))?;
    let opts = build_opts(request)?;
    let solution = solve(&expr, &opts).map_err(|e| unsupported_error(&e, request.locale))?;
    let report = verify(&solution);
    if !report.passed() {
        return Err(SolveErrorDto {
            code: ErrorCodeDto::VerificationFailed,
            message: fixed_message(ErrorCodeDto::VerificationFailed, request.locale),
            detail: format!("{} step reports rejected", report.step_reports.len()),
        });
    }
    Ok((solution, report))
}

fn build_opts(request: &SolveRequest) -> Result<Opts, SolveErrorDto> {
    let mut opts = Opts::new();
    if let Some(name) = request.target_var.as_deref() {
        let name = name.trim();
        if !name.is_empty() {
            opts = opts.with_target_var(SymbolId::new(name));
        }
    }
    if let Some(names) = request.system_vars.as_ref() {
        let vars = names
            .iter()
            .map(|name| name.trim())
            .filter(|name| !name.is_empty())
            .map(SymbolId::new)
            .collect::<Vec<_>>();
        if !vars.is_empty() {
            opts = opts.with_system_vars(vars);
        }
    }
    if let Some(name) = request.method.as_deref() {
        let name = name.trim();
        if !name.is_empty() {
            let method = MethodId::from_str_name(name).ok_or_else(|| SolveErrorDto {
                code: ErrorCodeDto::ParseError,
                message: fixed_message(ErrorCodeDto::ParseError, request.locale),
                detail: format!("unknown method {name:?}"),
            })?;
            opts = opts.with_method(method);
        }
    }
    if request.area_mode {
        opts = opts.with_area_mode(true);
    }
    if let Some(order) = request.deriv_order {
        opts = opts.with_deriv_order(order);
    }
    if request.allow_complex {
        opts = opts.with_allow_complex(true);
    }
    if let Some(mode) = request
        .analysis_mode
        .as_deref()
        .map(str::trim)
        .filter(|m| !m.is_empty())
    {
        let analysis = match mode.to_lowercase().as_str() {
            "conic" => math_core::AnalysisMode::ConicSection,
            "function" => math_core::AnalysisMode::FunctionProperties,
            "polar" => math_core::AnalysisMode::ComplexPolar,
            _ => {
                return Err(SolveErrorDto {
                    code: ErrorCodeDto::ParseError,
                    message: fixed_message(ErrorCodeDto::ParseError, request.locale),
                    detail: format!("unknown analysis_mode {mode:?}"),
                });
            }
        };
        opts = opts.with_analysis_mode(analysis);
    }
    Ok(opts)
}

fn parse_failure(error: &ParseError, locale: LocaleDto) -> ParseResponse {
    ParseResponse {
        ok: false,
        canonical_display: None,
        node_kind: None,
        contains_opaque: false,
        error: Some(parse_error(error, locale)),
    }
}

fn parse_error(error: &ParseError, locale: LocaleDto) -> SolveErrorDto {
    SolveErrorDto {
        code: ErrorCodeDto::ParseError,
        message: parse_message(error, locale),
        detail: error.to_string(),
    }
}

fn unsupported_error(error: &Unsupported, locale: LocaleDto) -> SolveErrorDto {
    let code = match error {
        Unsupported::OutOfScope(_) => ErrorCodeDto::OutOfScope,
        Unsupported::NeedsAssumption { .. } => ErrorCodeDto::NeedsAssumption,
        Unsupported::StepLimitExceeded { .. } => ErrorCodeDto::StepLimitExceeded,
        Unsupported::VerificationFailed { .. } => ErrorCodeDto::VerificationFailed,
        Unsupported::ParseFailure(_) => ErrorCodeDto::ParseError,
        _ => ErrorCodeDto::OutOfScope,
    };
    let message = match error {
        Unsupported::ParseFailure(parse) => parse_message(parse, locale),
        _ => render_unsupported(error, locale_of(locale)),
    };
    SolveErrorDto {
        code,
        message,
        detail: unsupported_detail(error),
    }
}

fn unsupported_detail(error: &Unsupported) -> String {
    match error {
        Unsupported::OutOfScope(reason) => (*reason).to_owned(),
        Unsupported::NeedsAssumption { reason, symbols } => {
            let names = symbols
                .iter()
                .map(SymbolId::as_str)
                .collect::<Vec<_>>()
                .join(", ");
            format!("{reason}: {names}")
        }
        Unsupported::StepLimitExceeded { method, limit } => {
            format!("{} (limit {limit})", method.as_str())
        }
        Unsupported::VerificationFailed { rule, failure } => {
            format!("{}: {failure:?}", rule.as_str())
        }
        Unsupported::ParseFailure(parse) => parse.to_string(),
        _ => String::new(),
    }
}

fn error_response(
    request: &SolveRequest,
    code: ErrorCodeDto,
    message: String,
    detail: String,
) -> SolveResponse {
    SolveResponse {
        ok: false,
        problem: request.protocol_input.clone(),
        method_id: String::new(),
        method_label: String::new(),
        answer: String::new(),
        alternative_forms: Vec::new(),
        domain: String::new(),
        steps: Vec::new(),
        alternatives: Vec::new(),
        verify: VerifySummaryDto {
            passed: false,
            step_count: 0,
            overall_confidence: "none".to_owned(),
            confidence_label: match request.locale {
                LocaleDto::En => "Unverified".to_owned(),
                LocaleDto::Ru => "Не проверено".to_owned(),
            },
        },
        error: Some(SolveErrorDto {
            code,
            message,
            detail,
        }),
    }
}

fn map_steps(cards: &[StepCard]) -> Vec<StepCardDto> {
    cards
        .iter()
        .map(|card| StepCardDto {
            index: to_u32(card.index),
            rule_id: card.rule_id.clone(),
            explain_key: card.explain_key.clone(),
            text: card.text.clone(),
            before: card.before.clone(),
            after: card.after.clone(),
            verified: card.verified,
            confidence: confidence_label(Some(card.confidence)),
            confidence_label: card.confidence_label.clone(),
        })
        .collect()
}

fn map_alternatives(
    solutions: &[AlternativeSolution],
    cards: &[AlternativeCard],
) -> Vec<AlternativeDto> {
    cards
        .iter()
        .enumerate()
        .map(|(idx, card)| {
            let alternative_forms = solutions
                .get(idx)
                .map(|sol| crate::alt_forms::alternative_forms(&sol.answer, &card.answer))
                .unwrap_or_default();
            AlternativeDto {
                method_id: card.method_id.as_str().to_owned(),
                method_label: card.method_label.clone(),
                steps: map_steps(&card.steps),
                answer: card.answer.clone(),
                alternative_forms,
            }
        })
        .collect()
}

fn contains_opaque(expr: &Expr) -> bool {
    expr.contains_opaque()
}

fn locale_of(locale: LocaleDto) -> Locale {
    match locale {
        LocaleDto::Ru => Locale::Ru,
        LocaleDto::En => Locale::En,
    }
}

fn total_step_count(report: &Report) -> usize {
    let branch_steps = report
        .branch_reports
        .iter()
        .map(|branch| branch.step_reports.len())
        .sum::<usize>();
    report.step_reports.len() + branch_steps
}

fn confidence_label(confidence: Option<Confidence>) -> String {
    match confidence {
        Some(Confidence::Proved) => "proved".to_owned(),
        Some(Confidence::Numeric) => "numeric".to_owned(),
        Some(_) | None => "none".to_owned(),
    }
}

fn to_u32(count: usize) -> u32 {
    u32::try_from(count).unwrap_or(u32::MAX)
}

fn parse_message(error: &ParseError, locale: LocaleDto) -> String {
    match locale {
        LocaleDto::En => format!("Parse error: {error}"),
        LocaleDto::Ru => format!("Ошибка разбора: {error}"),
    }
}

fn fixed_message(code: ErrorCodeDto, locale: LocaleDto) -> String {
    let english = match code {
        ErrorCodeDto::ParseError => "The input could not be parsed",
        ErrorCodeDto::OutOfScope => "This problem is outside the supported scope",
        ErrorCodeDto::NeedsAssumption => "Additional assumptions are required",
        ErrorCodeDto::StepLimitExceeded => "The step limit was reached",
        ErrorCodeDto::VerificationFailed => "The result could not be verified",
        ErrorCodeDto::InternalRenderError => "The result could not be rendered",
    };
    match locale {
        LocaleDto::En => english.to_owned(),
        LocaleDto::Ru => match code {
            ErrorCodeDto::ParseError => "Не удалось разобрать ввод".to_owned(),
            ErrorCodeDto::OutOfScope => "Эта задача выходит за рамки поддерживаемых".to_owned(),
            ErrorCodeDto::NeedsAssumption => "Требуются дополнительные предположения".to_owned(),
            ErrorCodeDto::StepLimitExceeded => "Достигнут предел числа шагов".to_owned(),
            ErrorCodeDto::VerificationFailed => "Не удалось проверить результат".to_owned(),
            ErrorCodeDto::InternalRenderError => "Не удалось отобразить результат".to_owned(),
        },
    }
}
