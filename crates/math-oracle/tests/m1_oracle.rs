//! Offline SymPy 1.14.0 differential gate for the curated M1 corpus.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_oracle::run_corpus;

const CORPUS: &str = include_str!("../fixtures/m1_corpus.json");

#[test]
fn m1_corpus_verifies_and_agrees_with_sympy() {
    let summary = run_corpus(CORPUS).expect("oracle run should succeed");
    assert!(
        summary.total >= 80,
        "expected at least 80 corpus cases, got {}",
        summary.total
    );
    assert_eq!(summary.sympy_version, "1.14.0");
    assert!(
        summary.all_agreed(),
        "{} of {} cases disagreed: {:?}",
        summary.disagreements.len(),
        summary.total,
        summary.disagreements
    );
    println!(
        "oracle: {}/{} cases agree with SymPy {}",
        summary.agreed, summary.total, summary.sympy_version
    );
}
