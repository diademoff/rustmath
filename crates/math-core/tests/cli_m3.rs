//! End-to-end headless CLI integration tests for Milestone 3 calculus.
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
fn cli_trig_exact_json_and_text() {
    let val = solve_json(&["{sin({frac({pi},{6})})}"]);
    assert_eq!(val["method"], "trig_standard");
    assert_eq!(val["answer"]["expr"]["rat"]["num"], "1");
    assert_eq!(val["answer"]["expr"]["rat"]["den"], "2");
    assert!(solve_text(&["{cos({0})}"]).contains("answer: 1"));
}

#[test]
fn cli_trig_degree_and_hyperbolic() {
    let deg = solve_json(&["{sin({deg({30})})}"]);
    assert_eq!(deg["answer"]["expr"]["rat"]["num"], "1");
    let hyp = solve_json(&["{cosh({0})}"]);
    assert_eq!(hyp["answer"]["expr"]["int"], "1");
}

#[test]
fn cli_derivative_first_order_json() {
    let val = solve_json(&["{derivation_diff({x},{x^3})}"]);
    assert_eq!(val["method"], "deriv_standard");
    assert_eq!(val["steps"][0]["obligation"]["kind"], "derivative_check");
    assert_eq!(val["steps"][0]["confidence"], "proved");
}

#[test]
fn cli_derivative_with_deriv_order_flag() {
    let val = solve_json(&["{x^4}", "--deriv-order", "2"]);
    assert_eq!(val["method"], "deriv_higher_order");
    let text = solve_text(&["{x^4}", "--deriv-order", "3", "--steps"]);
    assert!(text.contains("method: deriv_higher_order"));
    assert!(text.contains("verified: true"));
}

#[test]
fn cli_derivative_order_zero_and_invalid_flag() {
    let val = solve_json(&["{x^2+1}", "--deriv-order", "0"]);
    assert_eq!(val["method"], "deriv_standard");
    let bad = run(&["solve", "{x^2}", "--deriv-order", "abc"]);
    assert_eq!(bad.status.code(), Some(1));
}

#[test]
fn cli_derivative_order_budget_rejected() {
    let out = run(&["solve", "{x^8}", "--deriv-order", "7", "--json"]);
    assert_eq!(out.status.code(), Some(2));
    let val = payload(&out);
    assert_eq!(val["error"]["reason"], "deriv_order_budget");
}

#[test]
fn cli_derivative_func_json_serializes_m3_function_names() {
    let val = solve_json(&["{derivation_diff({x},{sin({x})})}"]);
    assert_eq!(val["answer"]["expr"]["func"]["kind"], "cos");
}

#[test]
fn cli_limit_direct_and_remarkable_proved() {
    let direct = solve_json(&["{lim({2},{x^2+1})}"]);
    assert_eq!(direct["answer"]["expr"]["int"], "5");
    assert_eq!(direct["steps"][0]["obligation"]["kind"], "limit_check");
    let rem = solve_json(&["{lim({0},{frac({sin({x})},{x})})}"]);
    assert_eq!(rem["answer"]["expr"]["int"], "1");
    assert_eq!(rem["steps"][0]["confidence"], "proved");
}

#[test]
fn cli_limit_lhopital_method_flag() {
    let val = solve_json(&[
        "{lim({0},{frac({1-cos({x})},{x^2})})}",
        "--method",
        "limit_lhopital",
    ]);
    assert_eq!(val["method"], "limit_lhopital");
    assert_eq!(val["answer"]["expr"]["rat"]["num"], "1");
    assert_eq!(val["answer"]["expr"]["rat"]["den"], "2");
}

#[test]
fn cli_limit_numeric_confidence_is_explicit_in_json_and_text() {
    let val = solve_json(&["{lim({inf},{(1+frac({1},{x}))^x})}"]);
    assert_eq!(val["confidence"], "numeric");
    assert_eq!(val["steps"][0]["confidence"], "numeric");
    assert_ne!(val["confidence"], "proved");
    let text = solve_text(&["{lim({inf},{(1+frac({1},{x}))^x})}"]);
    assert!(text.contains("confidence: numeric"));
    assert!(!text.to_lowercase().contains("proved"));
}

#[test]
fn cli_limit_diverges_pos_neg_and_dne() {
    let pos = solve_json(&["{lim_right({0},{frac({1},{x})})}"]);
    assert_eq!(pos["answer"]["kind"], "diverges");
    assert_eq!(pos["answer"]["divergence"], "pos_infinity");
    assert!(solve_text(&["{lim_right({0},{frac({1},{x})})}"]).contains("+∞"));
    let neg = solve_json(&["{lim_left({0},{frac({1},{x})})}"]);
    assert_eq!(neg["answer"]["divergence"], "neg_infinity");
    assert!(solve_text(&["{lim_left({0},{frac({1},{x})})}"]).contains("-∞"));
    let dne = solve_json(&["{lim({0},{frac({1},{x})})}"]);
    assert_eq!(dne["answer"]["divergence"], "does_not_exist");
    assert!(solve_text(&["{lim({0},{frac({1},{x})})}"]).contains("does not exist"));
}

#[test]
fn cli_indefinite_integral_table_and_substitution() {
    let table = solve_json(&["{integral({x^2})}"]);
    assert_eq!(table["answer"]["kind"], "antiderivative");
    assert_eq!(table["answer"]["var"], "x");
    assert_eq!(table["answer"]["constant"], "C");
    assert!(solve_text(&["{integral({x^2})}"]).contains("+ C"));
    let sub = solve_json(&[
        "{integral({x*\\e^(x^2)})}",
        "--method",
        "integral_substitution",
    ]);
    assert_eq!(sub["method"], "integral_substitution");
}

#[test]
fn cli_indefinite_integral_by_parts_and_partial_fractions() {
    let parts = solve_json(&["{integral({x*\\e^x})}", "--method", "integral_by_parts"]);
    assert_eq!(parts["method"], "integral_by_parts");
    assert_eq!(
        parts["steps"][0]["obligation"]["kind"],
        "antiderivative_check"
    );
    let pf = solve_json(&[
        "{integral({frac({1},{x^2-1})})}",
        "--method",
        "integral_partial_fractions",
    ]);
    assert_eq!(pf["method"], "integral_partial_fractions");
}

#[test]
fn cli_definite_integral_and_eval_bar() {
    let def = solve_json(&["{integral_def({0},{2},{x^2})}"]);
    assert_eq!(def["method"], "integral_definite");
    assert_eq!(def["answer"]["expr"]["rat"]["num"], "8");
    assert_eq!(def["answer"]["expr"]["rat"]["den"], "3");
    let bar = solve_json(&["{integralrightdash({x^2},{0},{1})}"]);
    assert_eq!(bar["answer"]["expr"]["int"], "1");
    assert_eq!(bar["steps"][0]["rule"], "eval_bar_solve");
}

#[test]
fn cli_improper_convergent_and_divergent() {
    let conv = solve_json(&["{integral_def({1},{inf},{frac({1},{x^2})})}"]);
    assert_eq!(conv["method"], "integral_improper");
    assert_eq!(conv["answer"]["expr"]["int"], "1");
    let div = solve_json(&["{integral_def({1},{inf},{frac({1},{x})})}"]);
    assert_eq!(div["answer"]["kind"], "diverges");
    assert_eq!(div["answer"]["divergence"], "pos_infinity");
}

#[test]
fn cli_iterated_double_integral() {
    let val = solve_json(&["{integral_def({0},{1},{integral_def({0},{2},{x*y^2})})}"]);
    assert_eq!(val["answer"]["expr"]["rat"]["num"], "4");
    assert_eq!(val["answer"]["expr"]["rat"]["den"], "3");
}

#[test]
fn cli_area_mode_polynomial_and_sine() {
    let odd = solve_json(&["{integral_def({-1},{1},{x^3})}", "--area"]);
    assert_eq!(odd["method"], "area_split_zeros");
    assert_eq!(odd["steps"][0]["obligation"]["kind"], "area_check");
    assert_eq!(odd["answer"]["expr"]["rat"]["num"], "1");
    assert_eq!(odd["answer"]["expr"]["rat"]["den"], "2");
    let sine = solve_json(&["{integral_def({0},{2*pi},{sin({x})})}", "--area"]);
    assert_eq!(sine["answer"]["expr"]["int"], "4");
    assert!(solve_text(&["{integral_def({-2},{2},{x^2-1})}", "--area"]).contains("answer: 4"));
}

#[test]
fn cli_area_mode_rejects_non_integral() {
    let out = run(&["solve", "{x^2}", "--area", "--json"]);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(
        payload(&out)["error"]["reason"],
        "area_requires_definite_integral"
    );
}

#[test]
fn cli_verify_subcommand_works_on_calculus() {
    let out = run(&["verify", "{derivation_diff({x},{sin({x})})}"]);
    assert_eq!(out.status.code(), Some(0));
    let val = payload(&out);
    assert_eq!(val["verified"], true);
}

#[test]
fn cli_help_mentions_area_and_deriv_order() {
    let out = run(&["--help"]);
    assert_eq!(out.status.code(), Some(0));
    let text = stdout(&out);
    assert!(text.contains("--area"));
    assert!(text.contains("--deriv-order"));
}

#[test]
fn cli_interior_singularity_rejected_cleanly() {
    let out = run(&[
        "solve",
        "{integral_def({-1},{1},{frac({1},{x^2})})}",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(payload(&out)["error"]["reason"], "interior_singularity");
}

#[test]
fn cli_non_elementary_integral_rejected() {
    let out = run(&["solve", r"{integral({\e^(x^2)})}", "--json"]);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(payload(&out)["error"]["reason"], "non_elementary_integral");
}

#[test]
fn cli_deriv_var_flag_disambiguates_multivar() {
    let val = solve_json(&["{a*x^2}", "--deriv-order", "1", "--var", "x"]);
    assert_eq!(val["verified"], true);
}

#[test]
fn cli_definite_method_flag() {
    let val = solve_json(&[
        "{integral_def({0},{pi},{sin({x})})}",
        "--method",
        "integral_definite",
    ]);
    assert_eq!(val["answer"]["expr"]["int"], "2");
}

#[test]
fn cli_area_and_deriv_order_edge_rejections() {
    for args in [
        vec!["solve", "{integral({x^2})}", "--area", "--json"],
        vec![
            "solve",
            "{integralrightdash({x^2},{0},{1})}",
            "--area",
            "--json",
        ],
        vec!["solve", "{x=1}", "--deriv-order", "2", "--json"],
        vec![
            "solve",
            "{derivation_diff({x},{x^2})}",
            "--deriv-order",
            "2",
            "--json",
        ],
        vec![
            "solve",
            "{integral_def({0},{1},{x})}",
            "--area",
            "--method",
            "integral_definite",
            "--json",
        ],
    ] {
        let out = run(&args);
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected rejection for {args:?}"
        );
    }
}

#[test]
fn cli_all_14_m3_method_names_parse() {
    for method in [
        "trig_standard",
        "deriv_standard",
        "deriv_higher_order",
        "limit_direct",
        "limit_algebraic",
        "limit_lhopital",
        "limit_taylor",
        "integral_table",
        "integral_substitution",
        "integral_by_parts",
        "integral_partial_fractions",
        "integral_definite",
        "integral_improper",
        "area_split_zeros",
    ] {
        let out = run(&["solve", "{x}", "--method", method, "--json"]);
        assert_ne!(out.status.code(), Some(1), "unknown method {method}");
    }
}
