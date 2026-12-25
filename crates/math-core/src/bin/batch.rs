//! Headless JSONL batch mode for `math-core` CLI.
//!
//! Reads one JSON object per stdin line (`id`, `protocol`, optional `method`,
//! `var`, `vars`, `allow_complex`, `analyze`, `area`) and emits one compact
//! JSON result per line to stdout.

use std::io::{self, BufRead, Write};

use math_core::ast::{AnalysisMode, Opts, SymbolId, Unsupported};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};
use serde_json::{Value, json};

use crate::json_out::{EXIT_OK, EXIT_USAGE};
use crate::{json_out, json_out_m2, json_out_m3};

pub fn run_batch() -> u8 {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in stdin.lock().lines() {
        let Ok(raw) = line else {
            return EXIT_USAGE;
        };
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let result = match serde_json::from_str::<Value>(trimmed) {
            Ok(req) => eval_one(&req),
            Err(err) => json!({
                "id": "",
                "ok": false,
                "verified": false,
                "error_code": "BAD_REQUEST",
                "detail": err.to_string(),
            }),
        };
        if writeln!(out, "{result}").is_err() {
            return EXIT_USAGE;
        }
    }
    let _ = out.flush();
    EXIT_OK
}

fn eval_one(req: &Value) -> Value {
    let id = req.get("id").and_then(Value::as_str).unwrap_or("");
    let proto = req.get("protocol").and_then(Value::as_str).unwrap_or("");
    if proto.is_empty() {
        return err_row(id, "PARSE_ERROR", None);
    }
    let expr = match parse_protocol(proto).and_then(|node| to_expr_for_solve(&node)) {
        Ok(expr) => expr,
        Err(err) => return err_row(id, "PARSE_ERROR", Some(err.to_string())),
    };
    let opts = match build_opts(req) {
        Ok(opts) => opts,
        Err(msg) => return err_row(id, "BAD_OPTS", Some(msg)),
    };
    match solve(&expr, &opts) {
        Ok(sol) => {
            let passed = verify(&sol).passed();
            json!({
                "id": id,
                "ok": passed,
                "verified": passed,
                "error_code": if passed { Value::Null } else { json!("VERIFICATION_FAILED") },
                "method_id": json_out::method_name(sol.method),
                "answer": json_out_m3::answer_text(&sol.answer),
                "step_count": sol.steps.len(),
            })
        }
        Err(err) => unsupported_row(id, &err),
    }
}

fn err_row(id: &str, code: &str, detail: Option<String>) -> Value {
    match detail {
        Some(detail) => {
            json!({ "id": id, "ok": false, "verified": false, "error_code": code, "detail": detail })
        }
        None => json!({ "id": id, "ok": false, "verified": false, "error_code": code }),
    }
}

fn build_opts(req: &Value) -> Result<Opts, String> {
    let mut opts = Opts::new();
    if let Some(var) = req.get("var").and_then(Value::as_str)
        && !var.is_empty()
    {
        opts = opts.with_target_var(SymbolId::new(var.to_owned()));
    }
    if let Some(vars) = req.get("vars").and_then(Value::as_array) {
        let list: Vec<SymbolId> = vars
            .iter()
            .filter_map(Value::as_str)
            .map(|s| SymbolId::new(s.to_owned()))
            .collect();
        if !list.is_empty() {
            opts = opts.with_system_vars(list);
        }
    }
    if let Some(method) = req.get("method").and_then(Value::as_str)
        && !method.is_empty()
    {
        opts = opts.with_method(json_out_m2::parse_method(method)?);
    }
    if req.get("allow_complex").and_then(Value::as_bool) == Some(true) {
        opts = opts.with_allow_complex(true);
    }
    if req.get("area").and_then(Value::as_bool) == Some(true) {
        opts = opts.with_area_mode(true);
    }
    if req.get("analyze").and_then(Value::as_bool) == Some(true) {
        opts = opts.with_analysis_mode(AnalysisMode::FunctionProperties);
    }
    Ok(opts)
}

fn unsupported_row(id: &str, err: &Unsupported) -> Value {
    let code = match err {
        Unsupported::NeedsAssumption { .. } => "NEEDS_ASSUMPTION",
        Unsupported::VerificationFailed { .. } => "VERIFICATION_FAILED",
        Unsupported::StepLimitExceeded { .. } => "STEP_LIMIT",
        _ => "OUT_OF_SCOPE",
    };
    json!({
        "id": id,
        "ok": false,
        "verified": false,
        "error_code": code,
        "detail": json_out_m3::unsupported_text(err),
    })
}
