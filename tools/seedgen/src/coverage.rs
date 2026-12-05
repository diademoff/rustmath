//! Coverage, diversity, method/rule audit, xfail enforcement, and per-tier latency cockpit.

use std::collections::{BTreeMap, BTreeSet};

use math_core::MethodId;
use math_core::rules::RuleRegistry;
use math_steps::Locale;

pub use crate::coverage_dto::{
    CoverageReport, DiversityViolation, GapSummary, RULE_ZERO_HIT_ALLOWLIST,
    STAGE2_METHOD_ALLOWLIST, TierLatency, format_coverage,
};
use crate::coverage_dto::{audit_methods, summarize_latency};
use crate::inspect::audit_case;
use crate::known_gaps::{KNOWN_SOLVER_GAPS, KnownSolverGap, match_known_gap};
use crate::registry::{
    FamilySpec, Tag, all_families, build_family, default_scale_bps, find_family,
};
use crate::types::Tier;

const FULL_SWEEP_SAMPLES: usize = 16;

/// Maps sample index `k` in `0..samples` evenly across `0..=10_000` basis points.
#[must_use]
pub fn scale_for_sample(k: usize, samples: usize) -> u32 {
    if samples <= 1 {
        return 5_000;
    }
    (((k as u128) * 10_000) / ((samples - 1) as u128)) as u32
}

/// Runs the full family, method, rule, xfail, variable-axis, diversity, and latency audit.
///
/// `strict` enforces the full rule audit even below `FULL_SWEEP_SAMPLES`
/// (used by `--coverage --strict`).
#[must_use]
pub fn run_coverage(samples_per_family: usize, diversity_n: usize, strict: bool) -> CoverageReport {
    // Warm up one-time builtin rule registry init so T0 latency matches steady-state tiers.
    let _ = RuleRegistry::builtin_ref();
    let samples = samples_per_family.max(1);
    let div_n = diversity_n.max(1);
    let full = strict || samples >= FULL_SWEEP_SAMPLES;
    let mut acc = AuditAcc::default();
    for &spec in all_families() {
        acc.active += 1;
        audit_family_samples(spec, samples, full, &mut acc);
        audit_family_vars(spec, &mut acc);
        audit_family_diversity(spec, div_n, &mut acc);
    }
    audit_known_gap_witnesses(&mut acc);
    finalize_report(acc, samples, div_n, full)
}

#[derive(Default)]
struct AuditAcc {
    active: usize,
    pending: usize,
    total_runs: usize,
    hard_errors: usize,
    oracle_failures: usize,
    var_axis_failures: usize,
    xfail_hits: usize,
    gap_hits: BTreeMap<&'static str, usize>,
    xfail_unexpected_passes: Vec<String>,
    methods_seen: BTreeSet<MethodId>,
    expected_method_violations: Vec<String>,
    rules_seen: BTreeSet<String>,
    latencies: BTreeMap<Tier, Vec<u64>>,
    diversity_violations: Vec<DiversityViolation>,
}

fn audit_family_samples(spec: &'static FamilySpec, samples: usize, full: bool, acc: &mut AuditAcc) {
    let mut fam_methods: BTreeSet<MethodId> = BTreeSet::new();
    for k in 0..samples {
        let scale = scale_for_sample(k, samples);
        let Ok((problem, built)) = build_family(spec, k as u64, scale, None, None) else {
            acc.hard_errors += 1;
            continue;
        };
        let gap = match_known_gap(&problem, &built);
        let outcome = audit_case(problem, &built, Locale::En);
        acc.total_runs += 1;
        acc.latencies
            .entry(spec.tier)
            .or_default()
            .push(outcome.report.elapsed_us);
        let hard_err = outcome.report.is_hard_error();
        let oracle_ok = outcome.report.oracle_passed;
        record_outcome(
            spec,
            gap,
            hard_err,
            oracle_ok,
            &outcome.report.problem.protocol,
            false,
            acc,
        );
        if !hard_err && oracle_ok {
            acc.methods_seen.extend(&outcome.methods);
            fam_methods.extend(&outcome.methods);
            acc.rules_seen.extend(outcome.rules);
            check_primary_method(spec, &outcome.methods, acc);
        }
    }
    if full {
        for &want in spec.expected_methods {
            if !fam_methods.contains(&want) {
                acc.expected_method_violations.push(format!(
                    "{}: expected method {} never observed in {samples} samples",
                    spec.id,
                    want.as_str()
                ));
            }
        }
    }
}

fn audit_family_vars(spec: &'static FamilySpec, acc: &mut AuditAcc) {
    for &var in spec.allowed_vars {
        if var == "x" {
            continue;
        }
        for (idx, local_seed) in [0u64, 1, 2].into_iter().enumerate() {
            let scale = scale_for_sample(idx, 3);
            let Ok((problem, built)) = build_family(spec, local_seed, scale, Some(var), None)
            else {
                acc.var_axis_failures += 1;
                continue;
            };
            let gap = match_known_gap(&problem, &built);
            let outcome = audit_case(problem, &built, Locale::En);
            acc.total_runs += 1;
            let hard_err = outcome.report.is_hard_error();
            let oracle_ok = outcome.report.oracle_passed;
            record_outcome(
                spec,
                gap,
                hard_err,
                oracle_ok,
                &outcome.report.problem.protocol,
                true,
                acc,
            );
            if !hard_err && oracle_ok {
                acc.methods_seen.extend(outcome.methods);
                acc.rules_seen.extend(outcome.rules);
            }
        }
    }
}

/// Deterministically exercises every registered solver-gap witness so stale/fixed gaps fail fast.
fn audit_known_gap_witnesses(acc: &mut AuditAcc) {
    for gap in KNOWN_SOLVER_GAPS {
        let Some(spec) = find_family(gap.family_id) else {
            continue;
        };
        let (seed, scale) = gap.witness;
        let Ok((problem, built)) = build_family(spec, seed, scale, None, None) else {
            acc.hard_errors += 1;
            continue;
        };
        // Only credit a hit when the witness still matches its own gap predicate.
        let matched = match_known_gap(&problem, &built).filter(|g| g.id == gap.id);
        let outcome = audit_case(problem, &built, Locale::En);
        acc.total_runs += 1;
        let hard_err = outcome.report.is_hard_error();
        let oracle_ok = outcome.report.oracle_passed;
        record_outcome(
            spec,
            matched,
            hard_err,
            oracle_ok,
            &outcome.report.problem.protocol,
            false,
            acc,
        );
    }
}

fn record_outcome(
    spec: &'static FamilySpec,
    gap: Option<&'static KnownSolverGap>,
    hard_err: bool,
    oracle_ok: bool,
    protocol: &str,
    is_var_axis: bool,
    acc: &mut AuditAcc,
) {
    let ok = !hard_err && oracle_ok;
    match (gap, ok) {
        (None, true) => {}
        (None, false) => {
            if is_var_axis {
                acc.var_axis_failures += 1;
            } else {
                if hard_err {
                    acc.hard_errors += 1;
                }
                if !oracle_ok {
                    acc.oracle_failures += 1;
                }
            }
        }
        (Some(g), false) => {
            acc.xfail_hits += 1;
            *acc.gap_hits.entry(g.id).or_insert(0) += 1;
        }
        (Some(g), true) => {
            *acc.gap_hits.entry(g.id).or_insert(0) += 1;
            acc.xfail_unexpected_passes.push(format!(
                "{}: {} passed unexpectedly ({protocol})",
                g.id, spec.id
            ));
        }
    }
}

fn check_primary_method(spec: &'static FamilySpec, methods: &[MethodId], acc: &mut AuditAcc) {
    if let Some(&primary) = methods.first()
        && !spec.expected_methods.contains(&primary)
    {
        acc.expected_method_violations.push(format!(
            "{}: unexpected primary method {}",
            spec.id,
            primary.as_str()
        ));
    }
}

fn audit_family_diversity(spec: &'static FamilySpec, n: usize, acc: &mut AuditAcc) {
    if spec.tags.contains(&Tag::BoundedSpace) {
        return;
    }
    let mut distinct = BTreeSet::new();
    for k in 0..n as u64 {
        if let Ok((problem, _)) = build_family(spec, k, default_scale_bps(k), None, None) {
            distinct.insert(problem.protocol);
        }
    }
    if distinct.len() * 10 < n * 9 {
        acc.diversity_violations.push(DiversityViolation {
            family_id: spec.id,
            distinct: distinct.len(),
            total: n,
        });
    }
}

fn summarize_gaps(
    gap_hits: &BTreeMap<&'static str, usize>,
) -> (Vec<GapSummary>, Vec<&'static str>) {
    let gaps: Vec<GapSummary> = KNOWN_SOLVER_GAPS
        .iter()
        .map(|g| GapSummary {
            id: g.id,
            family_id: g.family_id,
            summary: g.summary,
            hits: gap_hits.get(g.id).copied().unwrap_or(0),
        })
        .collect();
    let stale = gaps.iter().filter(|g| g.hits == 0).map(|g| g.id).collect();
    (gaps, stale)
}

fn finalize_report(
    acc: AuditAcc,
    samples: usize,
    diversity_n: usize,
    full: bool,
) -> CoverageReport {
    let (methods_allowlisted, methods_stale_allowlist, methods_missing) =
        audit_methods(&acc.methods_seen);
    let (rules_total, rules_zero_hit, rules_unlisted_zero_hit, rules_stale_allowlist) =
        audit_rules(&acc.rules_seen);
    let (tier_latency, latency_violations) = summarize_latency(acc.latencies);
    let (xfail_gaps, xfail_stale_gaps) = summarize_gaps(&acc.gap_hits);
    let passed = acc.hard_errors == 0
        && acc.oracle_failures == 0
        && acc.var_axis_failures == 0
        && acc.xfail_unexpected_passes.is_empty()
        && xfail_stale_gaps.is_empty()
        && methods_missing.is_empty()
        && methods_stale_allowlist.is_empty()
        && acc.expected_method_violations.is_empty()
        && (!full
            || (rules_total > 0
                && rules_unlisted_zero_hit.is_empty()
                && rules_stale_allowlist.is_empty()))
        && acc.diversity_violations.is_empty()
        && latency_violations.is_empty();
    CoverageReport {
        active_families: acc.active,
        pending_families: acc.pending,
        samples_per_family: samples,
        diversity_n,
        total_runs: acc.total_runs,
        hard_errors: acc.hard_errors,
        oracle_failures: acc.oracle_failures,
        var_axis_failures: acc.var_axis_failures,
        xfail_hits: acc.xfail_hits,
        xfail_gaps,
        xfail_unexpected_passes: acc.xfail_unexpected_passes,
        xfail_stale_gaps,
        methods_total: MethodId::ALL.len(),
        methods_hit: acc.methods_seen.len(),
        methods_allowlisted,
        methods_stale_allowlist,
        methods_missing,
        expected_method_violations: acc.expected_method_violations,
        rules_total,
        rules_hit: rules_total.saturating_sub(rules_zero_hit.len()),
        rules_zero_hit,
        rules_unlisted_zero_hit,
        rules_stale_allowlist,
        diversity_violations: acc.diversity_violations,
        latency_violations,
        tier_latency,
        passed,
    }
}

fn audit_rules(seen: &BTreeSet<String>) -> (usize, Vec<String>, Vec<String>, Vec<&'static str>) {
    let Ok(reg) = RuleRegistry::builtin_ref() else {
        return (0, Vec::new(), Vec::new(), Vec::new());
    };
    let all: Vec<String> = reg
        .rules()
        .iter()
        .map(|r| r.spec().id.as_str().to_owned())
        .collect();
    let allow: BTreeSet<&str> = RULE_ZERO_HIT_ALLOWLIST.iter().copied().collect();
    let zero: Vec<String> = all
        .iter()
        .filter(|id| !seen.contains(*id))
        .cloned()
        .collect();
    let unlisted: Vec<String> = zero
        .iter()
        .filter(|id| !allow.contains(id.as_str()))
        .cloned()
        .collect();
    let stale: Vec<&'static str> = RULE_ZERO_HIT_ALLOWLIST
        .iter()
        .copied()
        .filter(|id| seen.contains(*id))
        .collect();
    (all.len(), zero, unlisted, stale)
}
