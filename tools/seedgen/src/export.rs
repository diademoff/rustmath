//! Corpus exporter emitting `math-oracle`-compatible JSON fixtures (`--export-corpus`).

use serde::Serialize;

use math_core::ast::AnalysisMode;

use crate::coverage::scale_for_sample;
use crate::known_gaps::match_known_gap;
use crate::registry::{all_families, build_family};
use crate::truth::{AnswerKind, ExpectedOutcome};
use crate::types::{GeneratedProblem, Tier, Topic};

/// One `math-oracle` `CorpusCase` record.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ExportCase {
    pub id: String,
    pub topic: &'static str,
    pub input: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_var: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub system_vars: Option<Vec<String>>,
    #[serde(skip_serializing_if = "is_false")]
    pub area_mode: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub deriv_order: Option<u8>,
    #[serde(skip_serializing_if = "is_false")]
    pub allow_complex: bool,
    #[serde(
        serialize_with = "crate::types::ser_analysis_mode",
        skip_serializing_if = "Option::is_none"
    )]
    pub analysis_mode: Option<AnalysisMode>,
    #[serde(rename = "method", skip_serializing_if = "Option::is_none")]
    pub forced_method: Option<&'static str>,
}

/// Top-level `math-oracle` `Corpus` payload (`{ "cases": [...] }`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ExportCorpus {
    pub cases: Vec<ExportCase>,
}

fn is_false(value: &bool) -> bool {
    !*value
}

/// Converts a solvable [`GeneratedProblem`] into one [`ExportCase`].
#[must_use]
pub fn problem_to_export_case(problem: &GeneratedProblem) -> ExportCase {
    ExportCase {
        id: format!(
            "seedgen_{}_{}_{}",
            problem.family_id, problem.local_seed, problem.scale_bps
        ),
        topic: problem.topic.slug(),
        input: problem.protocol.clone(),
        target_var: problem.opts.target_var.clone(),
        system_vars: problem.opts.system_vars.clone(),
        area_mode: problem.opts.area_mode,
        deriv_order: problem.opts.deriv_order,
        allow_complex: problem.opts.allow_complex,
        analysis_mode: problem.opts.analysis_mode,
        forced_method: problem.opts.forced_method,
    }
}

/// Explicit per-tier case quota caps. Hard strata get the largest budgets so
/// easy tiers cannot drown them out at high `--samples` requests.
#[must_use]
pub const fn tier_quota_cap(tier: Tier) -> usize {
    match tier {
        Tier::T0 => 60,
        Tier::T1 => 50,
        Tier::T2 => 60,
        Tier::T3 => 585,
        Tier::T4 => 675,
        Tier::T5 => 630,
        Tier::T6 => 630,
        Tier::T7 => 1_260,
        Tier::T8 => 175,
    }
}

fn tier_sample_count(tier: Tier, requested: usize) -> usize {
    let families = all_families().iter().filter(|f| f.tier == tier).count();
    requested.min((tier_quota_cap(tier) / families.max(1)).max(1))
}

/// Exports a stratified solvable corpus across matching active families.
///
/// `samples_per_family` is an upper bound: each tier is additionally capped by
/// [`tier_quota_cap`] so easy strata never dominate the exported corpus.
#[must_use]
pub fn export_stratified_corpus(
    samples_per_family: usize,
    tier_filter: Option<Tier>,
    topic_filter: Option<Topic>,
    family_filter: Option<&str>,
) -> ExportCorpus {
    export_stratified_corpus_offset(
        samples_per_family,
        0,
        tier_filter,
        topic_filter,
        family_filter,
    )
}

/// Exports a stratified solvable corpus starting at `seed_offset` for each family.
#[must_use]
pub fn export_stratified_corpus_offset(
    samples_per_family: usize,
    seed_offset: u64,
    tier_filter: Option<Tier>,
    topic_filter: Option<Topic>,
    family_filter: Option<&str>,
) -> ExportCorpus {
    let mut cases = Vec::new();
    for &spec in all_families() {
        if tier_filter.is_some_and(|t| spec.tier != t) {
            continue;
        }
        if topic_filter.is_some_and(|t| spec.topic != t) {
            continue;
        }
        if family_filter.is_some_and(|id| spec.id != id) {
            continue;
        }
        let count = tier_sample_count(spec.tier, samples_per_family.max(1));
        for k in 0..count {
            let scale = scale_for_sample(k, count);
            // Skip pending, out-of-scope, parametric Conditional (unencoded by math-oracle), and tracked solver gaps.
            if let Ok((problem, built)) = build_family(
                spec,
                seed_offset.saturating_add(k as u64),
                scale,
                None,
                None,
            ) && !matches!(
                built.expected,
                ExpectedOutcome::Pending
                    | ExpectedOutcome::OutOfScope
                    | ExpectedOutcome::Solved(AnswerKind::Conditional)
            ) && match_known_gap(&problem, &built).is_none()
            {
                cases.push(problem_to_export_case(&problem));
            }
        }
    }
    ExportCorpus { cases }
}
