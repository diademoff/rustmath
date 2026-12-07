#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

//! End-to-end CLI snapshots for the M1 demo gate.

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

fn stderr(output: &Output) -> String {
    String::from_utf8(output.stderr.clone()).expect("stderr must be UTF-8")
}

fn exit_code(output: &Output) -> i32 {
    output.status.code().unwrap_or(-1)
}

fn payload(output: &Output) -> Value {
    serde_json::from_str(&stdout(output)).expect("stdout must be JSON")
}

fn assert_exit(output: &Output, expected: i32) {
    assert_eq!(exit_code(output), expected, "stderr: {}", stderr(output));
}

#[test]
fn arithmetic_fraction_json() {
    let output = run(&["solve", "{frac({2},{3})+frac({5},{6})}", "--json"]);
    assert_exit(&output, 0);
    let value = payload(&output);
    assert_eq!(value["status"], "solved");
    assert_eq!(value["problem"], "2/3 + 5/6");
    assert_eq!(value["answer"]["expr"]["rat"]["num"], "3");
    assert_eq!(value["answer"]["expr"]["rat"]["den"], "2");
    assert_eq!(value["verified"], true);
    insta::assert_snapshot!("arithmetic_fraction_json", stdout(&output));
}

#[test]
fn arithmetic_fraction_text_steps() {
    let output = run(&["solve", "{frac({2},{3})+frac({5},{6})}", "--steps"]);
    assert_exit(&output, 0);
    assert!(stdout(&output).contains("answer: 3/2"));
    insta::assert_snapshot!("arithmetic_fraction_text_steps", stdout(&output));
}

#[test]
fn linear_json() {
    let output = run(&["solve", "{2x+3=7}", "--json"]);
    assert_exit(&output, 0);
    insta::assert_snapshot!("linear_json", stdout(&output));
}

#[test]
fn linear_text_steps() {
    let output = run(&["solve", "{2x+3=7}", "--steps"]);
    assert_exit(&output, 0);
    insta::assert_snapshot!("linear_text_steps", stdout(&output));
}

#[test]
fn linear_answer_is_single_verified_root() {
    let value = payload(&run(&["solve", "{2x+3=7}", "--json"]));
    assert_eq!(value["method"], "linear_standard");
    assert_eq!(value["answer"]["kind"], "root_set");
    assert_eq!(value["answer"]["roots"][0]["expr"]["int"], "2");
    assert_eq!(value["answer"]["roots"][0]["multiplicity"], 1);
    assert_eq!(value["steps"][1]["obligation"]["kind"], "root_isolation");
}

#[test]
fn quadratic_factorable_json() {
    let output = run(&["solve", "{x^2-5x+6=0}", "--json"]);
    assert_exit(&output, 0);
    insta::assert_snapshot!("quadratic_factorable_json", stdout(&output));
}

#[test]
fn quadratic_factorable_has_four_methods() {
    let value = payload(&run(&["solve", "{x^2-5x+6=0}", "--json"]));
    assert_eq!(value["method"], "quadratic_factoring");
    assert_eq!(value["alternatives"].as_array().map(Vec::len), Some(3));
    assert_eq!(value["alternatives"][0]["method"], "quadratic_formula");
    assert_eq!(value["alternatives"][1]["method"], "quadratic_vieta");
    assert_eq!(
        value["alternatives"][2]["method"],
        "quadratic_completing_square"
    );
    assert_eq!(value["answer"]["roots"][0]["expr"]["int"], "2");
    assert_eq!(value["answer"]["roots"][1]["expr"]["int"], "3");
    assert_eq!(value["verified"], true);
}

#[test]
fn quadratic_irrational_json() {
    let output = run(&["solve", "{x^2-2x-1=0}", "--json"]);
    assert_exit(&output, 0);
    insta::assert_snapshot!("quadratic_irrational_json", stdout(&output));
}

#[test]
fn quadratic_irrational_roots_are_proved() {
    let value = payload(&run(&["solve", "{x^2-2x-1=0}", "--json"]));
    assert_eq!(value["answer"]["kind"], "root_set");
    assert_eq!(value["answer"]["completeness"], "complete");
    assert_eq!(value["answer"]["roots"].as_array().map(Vec::len), Some(2));
    let steps = value["steps"].as_array().expect("steps array");
    assert!(steps.iter().all(|step| step["confidence"] == "proved"));
    assert!(steps.iter().all(|step| step["verify_ok"] == true));
}

#[test]
fn quadratic_no_real_solution_json() {
    let output = run(&["solve", "{x^2+1=0}", "--json"]);
    assert_exit(&output, 0);
    let value = payload(&output);
    assert_eq!(value["answer"]["kind"], "no_solution");
    assert_eq!(value["answer"]["base_set"], "real");
    insta::assert_snapshot!("quadratic_no_real_solution_json", stdout(&output));
}

#[test]
fn out_of_scope_json() {
    let output = run(&["solve", "{sin({x})=x}", "--json"]);
    assert_exit(&output, 2);
    let value = payload(&output);
    assert_eq!(value["status"], "unsupported");
    assert_eq!(value["error"]["kind"], "out_of_scope");
    assert_eq!(value["verified"], false);
    insta::assert_snapshot!("out_of_scope_json", stdout(&output));
}

#[test]
fn parse_error_json() {
    let output = run(&["solve", "{2+", "--json"]);
    assert_exit(&output, 1);
    let value = payload(&output);
    assert_eq!(value["status"], "parse_error");
    assert_eq!(value["error"]["kind"], "parse_error");
    insta::assert_snapshot!("parse_error_json", stdout(&output));
}

#[test]
fn parse_error_text_goes_to_stderr() {
    let output = run(&["solve", "{2+"]);
    assert_exit(&output, 1);
    assert!(stdout(&output).is_empty());
    insta::assert_snapshot!("parse_error_text_stderr", stderr(&output));
}

#[test]
fn usage_error_json() {
    let output = run(&["solve", "{2+3}", "--bogus", "--json"]);
    assert_exit(&output, 1);
    assert_eq!(payload(&output)["status"], "usage_error");
    insta::assert_snapshot!("usage_error_json", stdout(&output));
}

#[test]
fn unknown_method_json() {
    let output = run(&["solve", "{2+3}", "--method", "magic", "--json"]);
    assert_exit(&output, 1);
    assert_eq!(payload(&output)["error"]["kind"], "usage_error");
    insta::assert_snapshot!("unknown_method_json", stdout(&output));
}

#[test]
fn verify_pass_json() {
    let output = run(&["verify", "{2x+3=7}"]);
    assert_exit(&output, 0);
    let value = payload(&output);
    assert_eq!(value["verified"], true);
    assert!(
        value["cross_step_failures"]
            .as_array()
            .is_some_and(Vec::is_empty)
    );
    insta::assert_snapshot!("verify_pass_json", stdout(&output));
}

#[test]
fn verify_report_covers_every_step() {
    let solved = payload(&run(&["solve", "{x^2-5x+6=0}", "--json"]));
    let verified = payload(&run(&["verify", "{x^2-5x+6=0}"]));
    let step_count = solved["steps"].as_array().map(Vec::len).unwrap_or(0);
    let alternative_count = solved["alternatives"][0]["steps"]
        .as_array()
        .map(Vec::len)
        .unwrap_or(0);
    let report_count = verified["step_reports"]
        .as_array()
        .map(Vec::len)
        .unwrap_or(0);
    assert_eq!(report_count, step_count);
    assert_eq!(
        verified["alternative_reports"][0]["step_reports"]
            .as_array()
            .map(Vec::len)
            .unwrap_or(0),
        alternative_count
    );
    assert!(
        verified["step_reports"]
            .as_array()
            .expect("reports")
            .iter()
            .all(|report| report["failure"].is_null())
    );
}

#[test]
fn verify_out_of_scope_exits_two() {
    let output = run(&["verify", "{sin({x})=x}"]);
    assert_exit(&output, 2);
    assert_eq!(payload(&output)["status"], "unsupported");
    insta::assert_snapshot!("verify_out_of_scope_json", stdout(&output));
}

#[test]
fn var_flag_rejects_foreign_target() {
    let output = run(&["solve", "{2x+3=7}", "--var", "y", "--json"]);
    assert_exit(&output, 2);
    assert_eq!(
        payload(&output)["error"]["reason"],
        "parametric_equations: M2"
    );
    insta::assert_snapshot!("var_foreign_target_json", stdout(&output));
}

#[test]
fn var_flag_accepts_matching_target() {
    let value = payload(&run(&["solve", "{2x+3=7}", "--var", "x", "--json"]));
    assert_eq!(value["status"], "solved");
    assert_eq!(value["verified"], true);
}

#[test]
fn method_flag_forces_formula() {
    let value = payload(&run(&[
        "solve",
        "{x^2-5x+6=0}",
        "--method",
        "quadratic_formula",
        "--json",
    ]));
    assert_eq!(value["method"], "quadratic_formula");
    assert_eq!(value["alternatives"].as_array().map(Vec::len), Some(0));
    assert_eq!(value["verified"], true);
}

#[test]
fn method_flag_forces_factoring() {
    let output = run(&[
        "solve",
        "{x^2-5x+6=0}",
        "--method",
        "quadratic_factoring",
        "--json",
    ]);
    assert_exit(&output, 0);
    assert_eq!(payload(&output)["method"], "quadratic_factoring");
    insta::assert_snapshot!("method_forced_factoring_json", stdout(&output));
}

#[test]
fn method_flag_forces_linear() {
    let value = payload(&run(&[
        "solve",
        "{2x+3=7}",
        "--method",
        "linear_standard",
        "--json",
    ]));
    assert_eq!(value["method"], "linear_standard");
    assert_eq!(value["verified"], true);
}

#[test]
fn method_flag_forces_arithmetic() {
    let value = payload(&run(&[
        "solve",
        "{2+3}",
        "--method",
        "arithmetic_standard",
        "--json",
    ]));
    assert_eq!(value["method"], "arithmetic_standard");
    assert_eq!(value["answer"]["expr"]["int"], "5");
}

#[test]
fn json_is_byte_deterministic() {
    let first = stdout(&run(&["solve", "{x^2-5x+6=0}", "--json"]));
    let second = stdout(&run(&["solve", "{x^2-5x+6=0}", "--json"]));
    assert_eq!(first, second);
}

#[test]
fn text_with_steps_is_byte_deterministic() {
    let first = stdout(&run(&["solve", "{2x+3=7}", "--steps"]));
    let second = stdout(&run(&["solve", "{2x+3=7}", "--steps"]));
    assert_eq!(first, second);
}

#[test]
fn text_without_steps_has_no_step_trace() {
    let text = stdout(&run(&["solve", "{2x+3=7}"]));
    assert!(!text.contains("step 1:"));
    assert!(text.contains("verified: true"));
}

#[test]
fn json_always_includes_steps() {
    let value = payload(&run(&["solve", "{2x+3=7}", "--json"]));
    assert!(
        value["steps"]
            .as_array()
            .is_some_and(|steps| !steps.is_empty())
    );
}

#[test]
fn steps_flag_does_not_change_json() {
    let plain = stdout(&run(&["solve", "{2x+3=7}", "--json"]));
    let with_steps = stdout(&run(&["solve", "{2x+3=7}", "--steps", "--json"]));
    assert_eq!(plain, with_steps);
}

#[test]
fn alternatives_have_verified_steps() {
    let value = payload(&run(&["solve", "{x^2-5x+6=0}", "--json"]));
    let steps = value["alternatives"][0]["steps"]
        .as_array()
        .expect("alternative steps");
    assert!(!steps.is_empty());
    assert!(steps.iter().all(|step| step["verify_ok"] == true));
}
