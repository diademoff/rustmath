//! M5 stratified export contract: per-tier quotas, determinism, and no solver leakage.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::{BTreeMap, BTreeSet};

use seedgen::export::{ExportCase, ExportCorpus, export_stratified_corpus, tier_quota_cap};
use seedgen::{Tier, find_family};
use serde_json::Value;

const REFERENCE_SAMPLES: usize = 45;
const FIXTURE: &str =
    include_str!("../../../crates/math-oracle/fixtures/m5_stratified_corpus.json");
const ALLOWED_KEYS: [&str; 10] = [
    "id",
    "topic",
    "input",
    "target_var",
    "system_vars",
    "area_mode",
    "deriv_order",
    "allow_complex",
    "analysis_mode",
    "method",
];

fn reference() -> ExportCorpus {
    export_stratified_corpus(REFERENCE_SAMPLES, None, None, None)
}

fn family_id(case: &ExportCase) -> &str {
    case.id
        .rsplitn(3, '_')
        .nth(2)
        .expect("family prefix")
        .trim_start_matches("seedgen_")
}

fn tier_of(case: &ExportCase) -> Tier {
    find_family(family_id(case))
        .expect("registered family")
        .tier
}

fn counts_by_tier(corpus: &ExportCorpus) -> BTreeMap<Tier, usize> {
    let mut counts = BTreeMap::new();
    for case in &corpus.cases {
        *counts.entry(tier_of(case)).or_insert(0) += 1;
    }
    counts
}

#[test]
fn tier_quota_caps_are_explicit() {
    assert_eq!(tier_quota_cap(Tier::T0), 60);
    assert_eq!(tier_quota_cap(Tier::T1), 50);
    assert_eq!(tier_quota_cap(Tier::T2), 60);
    assert_eq!(tier_quota_cap(Tier::T3), 585);
    assert_eq!(tier_quota_cap(Tier::T4), 675);
    assert_eq!(tier_quota_cap(Tier::T5), 630);
    assert_eq!(tier_quota_cap(Tier::T6), 630);
    assert_eq!(tier_quota_cap(Tier::T7), 1_260);
    assert_eq!(tier_quota_cap(Tier::T8), 175);
}

#[test]
fn easy_tier_caps_stay_small_and_hard_tier_caps_stay_large() {
    for easy in [Tier::T0, Tier::T1, Tier::T2] {
        assert!(tier_quota_cap(easy) <= 100, "{easy:?} cap is not small");
    }
    for hard in [Tier::T3, Tier::T4, Tier::T5, Tier::T6, Tier::T7] {
        assert!(tier_quota_cap(hard) >= 500, "{hard:?} cap is not large");
    }
    assert!(
        tier_quota_cap(Tier::T8) <= 200,
        "T8 stress cap is not bounded"
    );
}

#[test]
fn reference_export_reaches_minimum_size() {
    let total = reference().cases.len();
    assert!(total >= 3_700, "reference export has only {total} cases");
}

#[test]
fn export_respects_every_tier_quota_cap_at_high_requests() {
    let corpus = export_stratified_corpus(200, None, None, None);
    for (tier, count) in counts_by_tier(&corpus) {
        assert!(
            count <= tier_quota_cap(tier),
            "{tier:?} exported {count} cases above its cap"
        );
    }
}

#[test]
fn export_is_deterministic() {
    assert_eq!(reference(), reference());
}

#[test]
fn export_ids_are_unique() {
    let corpus = reference();
    let ids: BTreeSet<&str> = corpus.cases.iter().map(|case| case.id.as_str()).collect();
    assert_eq!(ids.len(), corpus.cases.len(), "duplicate case id");
}

#[test]
fn export_covers_t0_through_t8() {
    let counts = counts_by_tier(&reference());
    for tier in Tier::ALL {
        assert!(
            counts.get(&tier).copied().unwrap_or(0) > 0,
            "missing {tier:?}"
        );
    }
}

#[test]
fn t7_methods_use_the_oracle_field_name() {
    let corpus = reference();
    let with_method = corpus
        .cases
        .iter()
        .filter(|case| case.forced_method.is_some())
        .count();
    assert!(with_method > 0, "expected forced-method T7 cases");
    let value = serde_json::to_value(&corpus).expect("serialize export");
    let first = &value["cases"][0];
    assert!(
        !first
            .as_object()
            .expect("object")
            .contains_key("forced_method")
    );
    for case in value["cases"].as_array().expect("cases") {
        assert!(
            !case
                .as_object()
                .expect("object")
                .contains_key("forced_method"),
            "forced_method must serialize as the oracle's method field"
        );
    }
}

#[test]
fn fixture_matches_the_reference_export() {
    let exported = serde_json::to_value(reference()).expect("serialize export");
    let fixture: Value = serde_json::from_str(FIXTURE).expect("fixture JSON");
    assert_eq!(
        exported, fixture,
        "fixture drifted from the reference export"
    );
}

#[test]
fn tier_filter_keeps_the_tier_cap() {
    let corpus = export_stratified_corpus(200, Some(Tier::T7), None, None);
    assert!(!corpus.cases.is_empty());
    assert!(corpus.cases.len() <= tier_quota_cap(Tier::T7));
    for case in &corpus.cases {
        assert_eq!(tier_of(case), Tier::T7);
    }
}

#[test]
fn export_cases_only_carry_planted_input_fields() {
    let value = serde_json::to_value(reference()).expect("serialize export");
    for case in value["cases"].as_array().expect("cases") {
        let object = case.as_object().expect("case object");
        for key in object.keys() {
            assert!(
                ALLOWED_KEYS.contains(&key.as_str()),
                "unexpected corpus field {key:?}"
            );
        }
        for forbidden in ["answer", "solution", "steps", "truth", "expected"] {
            assert!(
                !object.contains_key(forbidden),
                "solver-derived field {forbidden} leaked into the corpus"
            );
        }
    }
}

#[test]
fn export_family_ids_are_registered() {
    for case in reference().cases {
        assert!(
            find_family(family_id(&case)).is_some(),
            "unregistered family in {}",
            case.id
        );
        assert!(!case.input.is_empty(), "empty protocol in {}", case.id);
    }
}

#[test]
fn parametric_families_stay_excluded_as_conditional() {
    let corpus = reference();
    assert!(
        !corpus
            .cases
            .iter()
            .any(|case| family_id(case).starts_with("m2_param_")),
        "conditional parametric answers cannot use the oracle wire format"
    );
    for spec in seedgen::families_for_topic(seedgen::Topic::Parametric) {
        let (_, built) = seedgen::registry::build_family(spec, 0, 5_000, None, None)
            .expect("parametric family builds");
        assert!(matches!(
            built.expected,
            seedgen::ExpectedOutcome::Solved(seedgen::AnswerKind::Conditional)
        ));
    }
}
