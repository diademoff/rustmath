//! Pass-through functions from flat DTOs to `math-core` and `math-steps`.
//!
//! The flow is strictly: parse -> convert -> solve -> verify -> render -> map
//! into DTOs. No math logic lives here.

use math_core::{
    Expr, MethodId, Opts, ParseError, Report, Solution, SymbolId, Unsupported, parse_protocol,
    solve_with_report, to_expr, to_expr_for_solve,
};
use math_steps::{
    Locale, RenderOpts, render_preview_with_report_opts, render_solution_with_report_opts,
    render_unsupported,
};

use crate::api_actions::available_actions;
use crate::api_errors::{error_response, fixed_message, parse_message};
use crate::api_map::map_didactic;
use crate::dto::{
    ErrorCodeDto, LocaleDto, ParseResponse, SolveErrorDto, SolveRequest, SolveResponse,
};
use crate::dto_detail::ActionHintDto;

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
        contains_opaque: expr.contains_opaque(),
        error: None,
    }
}

/// Solves a protocol request and renders the result in the requested locale.
#[must_use]
pub fn ffi_solve(request: &SolveRequest) -> SolveResponse {
    let (expr, opts) = match prepare(request) {
        Ok(prepared) => prepared,
        Err(response) => return *response,
    };
    match solve_with_report(&expr, &opts) {
        Ok((solution, report)) => render_success(request, &expr, &opts, &solution, &report),
        Err(error) => solve_failure(request, &expr, &opts, &error),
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
            Vec::new(),
        ),
    };
    serde_json::to_string(&response).unwrap_or_else(|_| "{\"ok\":false}".to_owned())
}

fn prepare(request: &SolveRequest) -> Result<(Expr, Opts), Box<SolveResponse>> {
    let node = parse_protocol(&request.protocol_input)
        .map_err(|error| Box::new(parse_failure_response(request, &error)))?;
    let expr = to_expr_for_solve(&node)
        .map_err(|error| Box::new(parse_failure_response(request, &error)))?;
    let opts =
        build_opts(request).map_err(|error| Box::new(error_from(request, error, Vec::new())))?;
    Ok((expr, opts))
}

fn render_success(
    request: &SolveRequest,
    expr: &Expr,
    opts: &Opts,
    solution: &Solution,
    report: &Report,
) -> SolveResponse {
    let locale = locale_of(request.locale);
    let render_opts = RenderOpts {
        mixed_answers: request.mixed_answers,
    };
    let rendered = if request.preview_only {
        render_preview_with_report_opts(solution, report, locale, render_opts)
    } else {
        render_solution_with_report_opts(solution, report, locale, render_opts)
    };
    match rendered {
        Ok(didactic) => {
            let actions = available_actions(expr, opts, request.locale, Some(solution));
            map_didactic(solution, report, didactic, request, actions)
        }
        Err(error) => error_from(
            request,
            SolveErrorDto {
                code: ErrorCodeDto::InternalRenderError,
                message: fixed_message(ErrorCodeDto::InternalRenderError, request.locale),
                detail: error.to_string(),
            },
            Vec::new(),
        ),
    }
}

fn solve_failure(
    request: &SolveRequest,
    expr: &Expr,
    opts: &Opts,
    error: &Unsupported,
) -> SolveResponse {
    // Keep mode toggle chips visible when a user-selected mode fails so the UI can switch back.
    let keep_actions = matches!(error, Unsupported::NeedsAssumption { .. })
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
        || opts.allow_complex()
        || opts.area_mode();
    let actions = if keep_actions {
        available_actions(expr, opts, request.locale, None)
    } else {
        Vec::new()
    };
    error_from(request, unsupported_error(error, request.locale), actions)
}

fn error_from(
    request: &SolveRequest,
    error: SolveErrorDto,
    available_actions: Vec<ActionHintDto>,
) -> SolveResponse {
    error_response(
        request,
        error.code,
        error.message,
        error.detail,
        available_actions,
    )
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
    opts = opts.with_preview_only(request.preview_only);
    Ok(opts)
}

fn parse_failure_response(request: &SolveRequest, error: &ParseError) -> SolveResponse {
    error_from(request, parse_error(error, request.locale), Vec::new())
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

fn locale_of(locale: LocaleDto) -> Locale {
    match locale {
        LocaleDto::Ru => Locale::Ru,
        LocaleDto::En => Locale::En,
    }
}
