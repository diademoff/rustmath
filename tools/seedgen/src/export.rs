//! Corpus exporter emitting `math-oracle`-compatible JSON fixtures (`--export-corpus`).

use serde::Serialize;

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
    }
}

/// Exports `samples_per_family` stratified solvable cases across matching active families.
#[must_use]
pub fn export_stratified_corpus(
    samples_per_family: usize,
    tier_filter: Option<Tier>,
    topic_filter: Option<Topic>,
    family_filter: Option<&str>,
) -> ExportCorpus {
    let mut cases = Vec::new();
    for &spec in all_families() {
        if spec.tier == Tier::T7 {
            continue;
        }
        if tier_filter.is_some_and(|t| spec.tier != t) {
            continue;
        }
        if topic_filter.is_some_and(|t| spec.topic != t) {
            continue;
        }
        if family_filter.is_some_and(|id| spec.id != id) {
            continue;
        }
        let count = samples_per_family.max(1);
        for k in 0..count {
            let scale = scale_for_sample(k, count);
            // Skip pending, out-of-scope, parametric Conditional (unencoded by math-oracle), and tracked solver gaps.
            if let Ok((problem, built)) = build_family(spec, k as u64, scale, None, None)
                && !matches!(
                    built.expected,
                    ExpectedOutcome::Pending
                        | ExpectedOutcome::OutOfScope
                        | ExpectedOutcome::Solved(AnswerKind::Conditional)
                )
                && match_known_gap(&problem, &built).is_none()
            {
                cases.push(problem_to_export_case(&problem));
            }
        }
    }
    ExportCorpus { cases }
}
