//! Offline SymPy gate for the Steps-First real-world clean-room shards.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::path::PathBuf;

use math_oracle::{CorpusCase, run_cases};
use serde::Deserialize;

#[derive(Deserialize)]
struct ViewCase {
    id: String,
    status: String,
    input: String,
    #[serde(default)]
    oracle_check: Option<bool>,
    #[serde(default)]
    target_var: Option<String>,
    #[serde(default)]
    system_vars: Option<Vec<String>>,
    #[serde(default)]
    area_mode: bool,
    #[serde(default)]
    deriv_order: Option<u8>,
    #[serde(default)]
    allow_complex: bool,
    #[serde(default)]
    analysis_mode: Option<String>,
    #[serde(default)]
    method: Option<String>,
    #[serde(default)]
    required_alternatives: Vec<String>,
}

#[derive(Deserialize)]
struct ViewCorpus {
    cases: Vec<ViewCase>,
}

fn base_case(case: &ViewCase) -> CorpusCase {
    CorpusCase {
        id: case.id.clone(),
        topic: "realworld".to_owned(),
        input: case.input.clone(),
        target_var: case.target_var.clone(),
        system_vars: case.system_vars.clone(),
        area_mode: case.area_mode,
        deriv_order: case.deriv_order,
        allow_complex: case.allow_complex,
        analysis_mode: case.analysis_mode.clone(),
        method: case.method.clone(),
    }
}

fn load_cases() -> Vec<CorpusCase> {
    let mut cases = Vec::new();
    for milestone in 1..=4 {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!(
            "../../tools/seedgen/corpora/realworld_m{milestone}.json"
        ));
        let text = std::fs::read_to_string(&path).expect("real-world shard");
        let view: ViewCorpus = serde_json::from_str(&text).expect("real-world shard JSON");
        for case in view.cases {
            if case.status != "active" || !case.oracle_check.unwrap_or(true) {
                continue;
            }
            cases.push(base_case(&case));
            for method in &case.required_alternatives {
                let mut forced = base_case(&case);
                forced.id = format!("{}::alt::{method}", case.id);
                forced.method = Some(method.clone());
                cases.push(forced);
            }
        }
    }
    cases
}

#[test]
fn realworld_corpora_agree_with_sympy() {
    let cases = load_cases();
    assert!(!cases.is_empty(), "no active oracle cases found");
    let summary = run_cases(&cases).expect("real-world oracle run should succeed");
    assert_eq!(summary.sympy_version, "1.14.0");
    for disagreement in &summary.disagreements {
        eprintln!("disagreement {}: {}", disagreement.id, disagreement.detail);
    }
    if !cases.is_empty() {
        assert!(
            summary.all_agreed(),
            "{} of {} cases disagreed",
            summary.disagreements.len(),
            summary.total
        );
    }
    println!(
        "real-world oracle: {}/{} cases agree",
        summary.agreed, summary.total
    );
}
