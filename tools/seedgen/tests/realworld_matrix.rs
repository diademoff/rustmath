//! Integration gate for the Steps-First real-world corpus and topic matrix.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeSet;

use seedgen::eval_corpus::{default_corpus_paths, evaluate_paths, load_corpus};
use seedgen::eval_schema::{
    CaseStatus, DetailSelector, ObligationSelector, RealWorldCorpus, StageVersion,
};
use seedgen::topic_matrix::{check_docs, load_matrix, render_markdown};

#[test]
fn corpora_join_the_matrix_and_pass_three_way_rules() {
    let matrix = load_matrix().expect("topic matrix");
    let subtopics: BTreeSet<&str> = matrix.subtopics.iter().map(|s| s.id.as_str()).collect();
    for path in default_corpus_paths() {
        let corpus = load_corpus(&path).expect("corpus shard");
        for case in &corpus.cases {
            assert!(
                subtopics.contains(case.subtopic_id.as_str()),
                "unknown subtopic {}",
                case.subtopic_id
            );
        }
    }
    let stage = StageVersion::parse("v1.3.0").expect("stage");
    let report = evaluate_paths(&default_corpus_paths(), Some(&stage)).expect("evaluation");
    assert!(report.cases.iter().any(|c| c.status == CaseStatus::Active));
    assert!(report.cases.iter().any(|c| c.status == CaseStatus::Xfail));
    assert!(
        report
            .cases
            .iter()
            .any(|c| c.status == CaseStatus::OutOfScope)
    );
    assert_eq!(report.overdue().len(), 0, "v1.3.0 gate has overdue xfails");
    assert_eq!(
        report.hard_failures(),
        0,
        "hard failures: {}",
        report.hard_failures()
    );
    for case in report.cases.iter().filter(|c| c.is_hard_failure()) {
        eprintln!(
            "{} {:?}: {}",
            case.id,
            case.verdict,
            case.failures.join("; ")
        );
    }
}

#[test]
fn checked_in_docs_match_generated_markdown() {
    let matrix = load_matrix().expect("topic matrix");
    let report = evaluate_paths(&default_corpus_paths(), None).expect("evaluation");
    let markdown = render_markdown(&matrix, &report);
    check_docs(&markdown).expect("docs/TOPIC-COVERAGE.md must be up to date");
    assert_eq!(markdown, include_str!("../../../docs/TOPIC-COVERAGE.md"));
}

#[test]
fn invalid_selectors_are_rejected_on_parse() {
    let detail = r#"{"cases":[{"id":"x","subtopic_id":"m1.arith.integers","target_stage":"v1.3.0","status":"xfail","input":"{x=1}","rubric":{"required_details":["calculations:typo"]}}]}"#;
    assert!(serde_json::from_str::<RealWorldCorpus>(detail).is_err());
    let obligation = r#"{"cases":[{"id":"x","subtopic_id":"m1.arith.integers","target_stage":"v1.3.0","status":"xfail","input":"{x=1}","rubric":{"required_obligations":["limit_step:typo"]}}]}"#;
    assert!(serde_json::from_str::<RealWorldCorpus>(obligation).is_err());
}

#[test]
fn every_selector_round_trips() {
    for selector in DetailSelector::ALL {
        assert_eq!(DetailSelector::parse(selector.as_str()), Some(*selector));
    }
    for selector in ObligationSelector::ALL {
        assert_eq!(
            ObligationSelector::parse(selector.as_str()),
            Some(*selector)
        );
    }
}

#[test]
fn stage_comparison_is_numeric() {
    let parse = |text| StageVersion::parse(text).expect("stage");
    assert!(parse("v1.10.0") > parse("v1.9.0"));
    assert!(parse("v1.4.0") > parse("v1.3.0"));
    assert!(parse("v2.1+") > parse("v2.0.9"));
    assert!(parse("v1.3.0") <= parse("v1.3.0"));
}
