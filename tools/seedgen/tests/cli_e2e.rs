//! Subprocess end-to-end tests for the `seedgen` CLI flags, JSON output, and exit codes.

#![forbid(unsafe_code)]

use std::process::{Command, Output};

use serde_json::Value;

type TestResult = Result<(), String>;

fn run(args: &[&str]) -> Result<Output, String> {
    Command::new(env!("CARGO_BIN_EXE_seedgen"))
        .args(args)
        .output()
        .map_err(|e| format!("failed to spawn seedgen: {e}"))
}

fn stdout(out: &Output) -> String {
    String::from_utf8(out.stdout.clone()).unwrap_or_default()
}

fn parse_json(out: &Output) -> Result<Value, String> {
    let text = stdout(out);
    serde_json::from_str(&text).map_err(|e| format!("invalid JSON ({e}):\n{text}"))
}

#[test]
fn help_and_invalid_cli_exit_codes() -> TestResult {
    let help = run(&["--help"])?;
    assert_eq!(help.status.code(), Some(0));
    assert!(stdout(&help).contains("--coverage"));
    assert!(stdout(&help).contains("--export-corpus"));

    for bad in [
        &["--unknown-flag"][..],
        &["--family", "does_not_exist"][..],
        &["--family", "m1_arith_basic", "--var", "t"][..],
        &["--family", "m1_linear_one_step", "--var", "z"][..],
        &["--range", "50..10"][..],
        &["--shrink", "--sweep", "5"][..],
    ] {
        let out = run(bad)?;
        assert_eq!(out.status.code(), Some(2), "expected exit 2 for {bad:?}");
    }
    Ok(())
}

#[test]
fn single_seed_json_and_replay_triple_round_trip() -> TestResult {
    let out = run(&["0", "--lang", "en", "--json"])?;
    assert_eq!(out.status.code(), Some(0));
    let val = parse_json(&out)?;
    assert_eq!(val["status"], "ok");
    assert_eq!(val["verify_passed"], true);
    assert_eq!(val["oracle_passed"], true);
    assert_eq!(val["problem"]["family_id"], "m1_arith_basic");
    assert_eq!(val["problem"]["protocol"], "{2+3}");
    assert!(val["complexity"]["expr_nodes"].as_u64().is_some());

    let t7 = run(&["123456789", "--lang", "en", "--json"])?;
    assert_eq!(t7.status.code(), Some(0));
    let v7 = parse_json(&t7)?;
    assert_eq!(v7["status"], "ok");
    assert_eq!(v7["problem"]["tier"], "T7");
    assert_eq!(v7["oracle_passed"], true);
    Ok(())
}

#[test]
fn family_var_axis_and_deterministic_random_flags() -> TestResult {
    let fam = run(&[
        "--family",
        "m1_linear_two_step",
        "--seed",
        "4",
        "--scale",
        "3500",
        "--var",
        "t",
        "--json",
    ])?;
    assert_eq!(fam.status.code(), Some(0));
    let v = parse_json(&fam)?;
    assert_eq!(v["oracle_passed"], true);
    assert_eq!(v["problem"]["var"], "t");
    assert_eq!(v["problem"]["scale_bps"], 3500);

    let r1 = run(&[
        "--random",
        "--tier",
        "T2",
        "--count",
        "3",
        "--rng-seed",
        "42",
        "--only-gen",
        "--json",
    ])?;
    let r2 = run(&[
        "--random",
        "--tier",
        "T2",
        "--count",
        "3",
        "--rng-seed",
        "42",
        "--only-gen",
        "--json",
    ])?;
    assert_eq!(r1.status.code(), Some(0));
    assert_eq!(stdout(&r1), stdout(&r2));
    assert_eq!(parse_json(&r1)?.as_array().map(Vec::len), Some(3));
    Ok(())
}

#[test]
fn list_families_tag_topic_range_sweep_and_shrink() -> TestResult {
    let lf = run(&["--list-families", "--tier", "T1", "--json"])?;
    assert_eq!(lf.status.code(), Some(0));
    assert!(parse_json(&lf)?.as_array().is_some_and(|a| !a.is_empty()));

    let tag = run(&["--tag", "no_solution", "--seed", "1", "--summary"])?;
    assert_eq!(tag.status.code(), Some(0));
    assert!(stdout(&tag).contains("FAMILY"));

    let top = run(&[
        "--topic",
        "quadratic",
        "--seed",
        "2",
        "--var",
        "s",
        "--json",
    ])?;
    assert_eq!(top.status.code(), Some(0));
    assert_eq!(parse_json(&top)?["oracle_passed"], true);

    let rng = run(&["--range", "0..4", "--step", "2", "--json"])?;
    assert_eq!(rng.status.code(), Some(0));
    assert_eq!(parse_json(&rng)?.as_array().map(Vec::len), Some(3));

    let sw = run(&["--sweep", "8", "--only-gen", "--json"])?;
    assert_eq!(sw.status.code(), Some(0));
    assert_eq!(parse_json(&sw)?.as_array().map(Vec::len), Some(8));

    let sh = run(&[
        "--family",
        "m1_quad_monic",
        "--seed",
        "1",
        "--shrink",
        "--json",
    ])?;
    assert_eq!(sh.status.code(), Some(0));
    assert_eq!(parse_json(&sh)?["shrunk"], false);
    Ok(())
}

#[test]
fn coverage_and_export_corpus_cli() -> TestResult {
    let cov = run(&[
        "--coverage",
        "--samples",
        "16",
        "--diversity",
        "50",
        "--json",
    ])?;
    assert_eq!(
        cov.status.code(),
        Some(0),
        "coverage CLI failed:\n{}",
        stdout(&cov)
    );
    let cv = parse_json(&cov)?;
    assert_eq!(cv["passed"], true);
    assert_eq!(cv["hard_errors"], 0);
    assert!(cv["xfail_gaps"].as_array().is_some());

    let exp = run(&["--export-corpus", "--samples", "1", "--tier", "T1"])?;
    assert_eq!(exp.status.code(), Some(0));
    let ev = parse_json(&exp)?;
    let cases = ev["cases"].as_array();
    assert!(cases.is_some_and(|c| c.len() >= 4));
    if let Some(first) = cases.and_then(|c| c.first()) {
        assert!(first["id"].as_str().is_some());
        assert!(first["topic"].as_str().is_some());
        assert!(first["input"].as_str().is_some());
    }

    // By pigeonhole principle, finite-pool families cannot hit 90% distinct at N=1000 -> exit 1.
    let fail_cov = run(&[
        "--coverage",
        "--samples",
        "1",
        "--diversity",
        "1000",
        "--json",
    ])?;
    assert_eq!(fail_cov.status.code(), Some(1));
    assert_eq!(parse_json(&fail_cov)?["passed"], false);
    Ok(())
}
