//! Offline SymPy 1.14.0 differential gate for the curated M3 calculus corpus.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;

use math_oracle::run_corpus;
use serde_json::Value;

const CORPUS: &str = include_str!("../fixtures/m3_corpus.json");

const TOPICS: [&str; 7] = [
    "trigonometry",
    "derivatives",
    "higher_derivatives",
    "limits",
    "indefinite_integrals",
    "definite_improper_integrals",
    "area_under_curve",
];

fn topic_counts() -> BTreeMap<String, usize> {
    let corpus: Value = serde_json::from_str(CORPUS).expect("M3 corpus should be valid JSON");
    let mut counts = BTreeMap::new();
    for case in corpus["cases"].as_array().expect("cases array") {
        let topic = case["topic"].as_str().expect("topic").to_owned();
        *counts.entry(topic).or_insert(0) += 1;
    }
    counts
}

#[test]
fn m3_corpus_covers_every_calculus_topic() {
    let counts = topic_counts();
    let total: usize = counts.values().sum();
    assert!(total >= 250, "expected >= 250 M3 cases, got {total}");
    for topic in TOPICS {
        let count = counts.get(topic).copied().unwrap_or(0);
        assert!(count >= 25, "topic {topic} has only {count} cases");
    }
    assert_eq!(counts.len(), TOPICS.len(), "unexpected topic in M3 corpus");
}

#[test]
fn m3_corpus_verifies_and_agrees_with_sympy() {
    let summary = run_corpus(CORPUS).expect("M3 oracle run should succeed");
    assert!(
        summary.total >= 250,
        "expected >= 250 M3 corpus cases, got {}",
        summary.total
    );
    assert_eq!(summary.sympy_version, "1.14.0");
    if !summary.disagreements.is_empty() {
        for disagreement in &summary.disagreements {
            eprintln!("disagreement {}: {}", disagreement.id, disagreement.detail);
        }
    }
    println!(
        "m3 oracle: {}/{} cases agree with SymPy {}",
        summary.agreed, summary.total, summary.sympy_version
    );
    assert!(
        summary.agreed * 100 >= summary.total * 98,
        "{} of {} cases agreed, expected >= 98%",
        summary.agreed,
        summary.total
    );
    assert!(
        summary.disagreements.is_empty(),
        "expected zero unexplained disagreements, got {:?}",
        summary.disagreements
    );
}
