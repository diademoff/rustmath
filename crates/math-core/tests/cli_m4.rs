//! End-to-end headless CLI integration tests for Milestone 4 topics.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::process::{Command, Output};

use serde_json::Value;

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_math-core"))
        .args(args)
        .output()
        .expect("math-core binary must run")
}

fn stdout(output: &Output) -> String {
    String::from_utf8(output.stdout.clone()).expect("stdout must be UTF-8")
}

fn payload(output: &Output) -> Value {
    serde_json::from_str(&stdout(output)).expect("stdout must be valid JSON")
}

fn solve_json(args: &[&str]) -> Value {
    let mut full = vec!["solve"];
    full.extend_from_slice(args);
    full.push("--json");
    let out = run(&full);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let val = payload(&out);
    assert_eq!(val["status"], "solved");
    assert_eq!(val["verified"], true);
    val
}

fn solve_text(args: &[&str]) -> String {
    let mut full = vec!["solve"];
    full.extend_from_slice(args);
    let out = run(&full);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    stdout(&out)
}

#[test]
fn cli_complex_arith_json_and_text() {
    let val = solve_json(&["{(1+2*imag({}))+(3+4*imag({}))}"]);
    assert_eq!(val["method"], "complex_arith");
    assert_eq!(val["answer"]["kind"], "expr");
    assert_eq!(val["steps"][0]["obligation"]["kind"], "complex_identity");
    let text = solve_text(&["{(1+2*imag({}))+(3+4*imag({}))}"]);
    assert!(text.contains("method: complex_arith"), "{text}");
    assert!(text.contains("answer: "), "{text}");
}

#[test]
fn cli_complex_polar_flag() {
    let val = solve_json(&["{(1+imag({}))}", "--polar"]);
    assert_eq!(val["method"], "complex_polar");
    assert_eq!(val["answer"]["kind"], "complex");
    assert!(val["answer"]["rectangular"].is_object());
    assert!(val["answer"]["modulus"].is_object());
    assert!(val["answer"]["argument"].is_object());
    assert!(val["answer"]["polar"].is_object());
    assert!(val["answer"]["exponential"].is_object());
    let text = solve_text(&["{(1+imag({}))}", "--polar"]);
    assert!(text.contains("rectangular: "), "{text}");
    assert!(text.contains("modulus: "), "{text}");
}

#[test]
fn cli_complex_roots_with_complex_flag() {
    let val = solve_json(&["{x^2+1=0}", "--complex"]);
    assert_eq!(val["method"], "complex_poly_roots");
    assert_eq!(val["answer"]["kind"], "root_set");
    assert_eq!(val["answer"]["completeness"], "complete");
    let text = solve_text(&["{x^2+1=0}", "--complex"]);
    assert!(text.contains("method: complex_poly_roots"), "{text}");
}

#[test]
fn cli_combinatorics_eval_and_binomial() {
    let val = solve_json(&["{factorial({5})}"]);
    assert_eq!(val["method"], "combinatorics_eval");
    assert_eq!(val["answer"]["expr"]["int"], "120");
    assert_eq!(val["steps"][0]["obligation"]["kind"], "combinatorics_check");
    let binom = solve_json(&["{(x+1)^2}", "--method", "binomial_expansion"]);
    assert_eq!(binom["method"], "binomial_expansion");
    assert_eq!(binom["answer"]["kind"], "expr");
}

#[test]
fn cli_matrix_det_and_eigen_json() {
    let det = solve_json(&["{det({mat({mat_row({1},{2})},{mat_row({3},{4})})})}"]);
    assert_eq!(det["method"], "matrix_det");
    assert_eq!(det["answer"]["expr"]["int"], "-2");
    assert_eq!(det["steps"][0]["obligation"]["kind"], "matrix_check");
    let eigen = solve_json(&[
        "{mat({mat_row({2},{0})},{mat_row({0},{3})})}",
        "--method",
        "matrix_eigen",
    ]);
    assert_eq!(eigen["method"], "matrix_eigen");
    assert_eq!(eigen["answer"]["kind"], "eigen");
    assert_eq!(eigen["answer"]["pairs"].as_array().map(Vec::len), Some(2));
    let text = solve_text(&[
        "{mat({mat_row({2},{0})},{mat_row({0},{3})})}",
        "--method",
        "matrix_eigen",
    ]);
    assert!(text.contains("char_poly: "), "{text}");
}

#[test]
fn cli_series_finite_convergence_radius() {
    let finite = solve_json(&["{sigma_def({i},{1},{5},{i})}"]);
    assert_eq!(finite["method"], "sum_finite");
    assert_eq!(finite["answer"]["expr"]["int"], "15");
    let conv = solve_json(&["{sigma_def({n},{1},{inf},{frac({1},{n^2})})}"]);
    assert_eq!(conv["method"], "series_convergence");
    assert_eq!(conv["answer"]["kind"], "series");
    assert_eq!(conv["answer"]["verdict"], "converges_absolutely");
    assert!(conv["answer"]["test"].is_string());
    let radius = solve_json(&["{sigma_def({n},{0},{inf},{x^n})}"]);
    assert_eq!(radius["method"], "series_radius");
    assert_eq!(radius["answer"]["kind"], "series");
    assert!(radius["answer"]["radius"].is_object());
    let text = solve_text(&["{sigma_def({n},{1},{inf},{frac({1},{n^2})})}"]);
    assert!(text.contains("verdict: "), "{text}");
}

#[test]
fn cli_conic_flag_json_and_text() {
    let val = solve_json(&["{x^2+y^2-1=0}", "--conic"]);
    assert_eq!(val["method"], "conic_classify");
    assert_eq!(val["answer"]["kind"], "conic");
    assert_eq!(val["answer"]["conic_kind"], "circle");
    assert!(val["answer"]["canonical_eq"].is_object());
    let text = solve_text(&["{x^2+y^2-1=0}", "--conic"]);
    assert!(text.contains("kind: circle"), "{text}");
    assert!(text.contains("center: "), "{text}");
}

#[test]
fn cli_function_analyze_flag() {
    let val = solve_json(&["{x^2-2*x+1}", "--analyze"]);
    assert_eq!(val["method"], "function_analyze");
    assert_eq!(val["answer"]["kind"], "function_analysis");
    assert_eq!(val["answer"]["var"], "x");
    assert_eq!(val["answer"]["parity"], "neither");
    let text = solve_text(&["{x^2-2*x+1}", "--analyze"]);
    assert!(text.contains("parity: neither"), "{text}");
}

#[test]
fn cli_ode_first_order_json_and_text() {
    let val = solve_json(&["{derivation_diff({x},{y})=y}"]);
    assert_eq!(val["method"], "ode_first_order");
    assert_eq!(val["answer"]["kind"], "ode");
    assert_eq!(val["answer"]["form"], "explicit");
    assert_eq!(val["answer"]["completeness"], "sound_only");
    assert!(val["answer"]["relation"].is_object());
    let text = solve_text(&["{derivation_diff({x},{y})=y}"]);
    assert!(text.contains("form: explicit"), "{text}");
    assert!(text.contains("singular: "), "{text}");
}

#[test]
fn cli_conflicting_analysis_flags_rejected() {
    let out = run(&["solve", "{x^2+y^2-1=0}", "--conic", "--analyze"]);
    assert_eq!(out.status.code(), Some(1));
    let out = run(&["solve", "{x^2+y^2-1=0}", "--conic", "--analyze", "--json"]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(payload(&out)["status"], "usage_error");
}

#[test]
fn cli_area_conic_conflict() {
    let out = run(&["solve", "{x^2+y^2-1=0}", "--conic", "--area", "--json"]);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(payload(&out)["error"]["reason"], "area_conic_conflict");
}

#[test]
fn cli_method_problem_mismatch_rejected() {
    let out = run(&["solve", "{x^2+1=0}", "--method", "matrix_det", "--json"]);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(payload(&out)["error"]["reason"], "method_problem_mismatch");
    let out = run(&[
        "solve",
        "{det({mat({mat_row({1},{2})},{mat_row({3},{4})})})}",
        "--method",
        "complex_arith",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(payload(&out)["error"]["reason"], "method_problem_mismatch");
}

#[test]
fn cli_ode_deriv_order_conflict() {
    let out = run(&[
        "solve",
        "{derivation_diff({x},{y})=y}",
        "--deriv-order",
        "1",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(2));
    assert!(
        payload(&out)["error"]["reason"]
            .as_str()
            .unwrap_or("")
            .contains("deriv_order")
    );
}

#[test]
fn cli_help_mentions_m4_flags() {
    let out = run(&["--help"]);
    assert_eq!(out.status.code(), Some(0));
    let text = stdout(&out);
    assert!(text.contains("--complex"), "{text}");
    assert!(text.contains("--polar"), "{text}");
    assert!(text.contains("--conic"), "{text}");
    assert!(text.contains("--analyze"), "{text}");
    assert!(text.contains("complex_arith"), "{text}");
    assert!(text.contains("conic_classify"), "{text}");
}

#[test]
fn cli_m1_snapshots_unchanged() {
    let linear = solve_json(&["{2x+3=7}"]);
    assert_eq!(linear["method"], "linear_standard");
    assert_eq!(linear["answer"]["kind"], "root_set");
    assert_eq!(linear["answer"]["roots"][0]["expr"]["int"], "2");
    assert!(linear["answer"].get("conic_kind").is_none());
    let quad = solve_json(&["{x^2-5x+6=0}"]);
    assert_eq!(quad["method"], "quadratic_factoring");
    assert_eq!(quad["answer"]["kind"], "root_set");
    assert!(quad["answer"].get("verdict").is_none());
}

#[test]
fn cli_m2_m3_snapshots_unchanged() {
    let ineq = solve_json(&["{2x+1<5}"]);
    assert_eq!(ineq["answer"]["kind"], "interval_set");
    assert!(ineq["answer"].get("kind").is_some());
    let trig = solve_json(&["{sin({frac({pi},{6})})}"]);
    assert_eq!(trig["method"], "trig_standard");
    assert_eq!(trig["answer"]["expr"]["rat"]["num"], "1");
    assert_eq!(trig["answer"]["expr"]["rat"]["den"], "2");
    let deriv = solve_json(&["{derivation_diff({x},{x^3})}"]);
    assert_eq!(deriv["method"], "deriv_standard");
    assert_eq!(deriv["steps"][0]["obligation"]["kind"], "derivative_check");
}
