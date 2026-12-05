//! Offline SymPy 1.14.0 differential check for the stratified `seedgen --export-corpus` fixture.
//!
//! Comparison rules enforced by `crates/math-oracle/python/oracle.py`:
//! - Antiderivatives are compared by differentiating the claimed primitive and matching the
//!   integrand (up to integration constant `C`).
//! - Roots, interval sets, systems, limits, divergences, definite/improper/iterated integrals,
//!   and geometric areas are verified symbolically against SymPy 1.14.0 (`acot` uses SymPy's
//!   standard branch; `real_root(u^3, 3)` `Piecewise` zero-equality branches are verified by
//!   exact substitution; parametric `Answer::Conditional` is excluded from the wire format).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_oracle::run_corpus;

const CORPUS: &str = include_str!("../fixtures/seedgen_corpus.json");

#[test]
fn seedgen_stratified_corpus_agrees_with_sympy() {
    let summary = run_corpus(CORPUS).expect("seedgen stratified oracle run should succeed");
    assert!(
        summary.total >= 150,
        "expected >= 150 stratified cases, got {}",
        summary.total
    );
    assert_eq!(summary.sympy_version, "1.14.0");
    for disagreement in &summary.disagreements {
        eprintln!("disagreement {}: {}", disagreement.id, disagreement.detail);
    }
    println!(
        "seedgen oracle: {}/{} cases agree with SymPy {}",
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
