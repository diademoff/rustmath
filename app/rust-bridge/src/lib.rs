//! Thin native bridge for RustMath UI platforms (Android/JVM via JNI and future C-ABI targets).
//!
//! All mathematical parsing, solving, verification, and localization stay inside `math-ffi`.
//! This crate only marshals UTF-8 JSON strings safely across FFI boundaries.

use std::panic::{AssertUnwindSafe, catch_unwind};

use math_ffi::{ffi_parse, ffi_solve_json};

#[cfg(feature = "c-abi")]
pub mod c_abi;
#[cfg(feature = "jni-bridge")]
pub mod jni_exports;

const FALLBACK_SOLVE_ERROR: &str = r#"{"ok":false,"problem":"","method_id":"","method_label":"","answer":"","domain":"","steps":[],"alternatives":[],"verify":{"passed":false,"step_count":0,"overall_confidence":"none"},"error":{"code":"internal_render_error","message":"Internal solver error","detail":"bridge panic"}}"#;

const FALLBACK_PARSE_ERROR: &str = r#"{"ok":false,"canonical_display":null,"node_kind":null,"contains_opaque":false,"error":{"code":"parse_error","message":"Internal parse error","detail":"bridge serialization failure"}}"#;

/// Returns the semantic version of the native bridge crate.
#[must_use]
pub fn bridge_version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

/// Solves a JSON-encoded `SolveRequest` and returns a JSON-encoded `SolveResponse`.
#[must_use]
pub fn solve_json(request_json: &str) -> String {
    catch_unwind(AssertUnwindSafe(|| ffi_solve_json(request_json)))
        .unwrap_or_else(|_| FALLBACK_SOLVE_ERROR.to_owned())
}

/// Parses a protocol expression string and returns a JSON-encoded `ParseResponse`.
#[must_use]
pub fn parse_json(protocol_input: &str) -> String {
    catch_unwind(AssertUnwindSafe(|| {
        let response = ffi_parse(protocol_input);
        serde_json::to_string(&response).unwrap_or_else(|_| FALLBACK_PARSE_ERROR.to_owned())
    }))
    .unwrap_or_else(|_| FALLBACK_PARSE_ERROR.to_owned())
}
