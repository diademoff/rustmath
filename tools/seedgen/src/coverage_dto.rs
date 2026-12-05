//! Coverage report DTOs, latency aggregation, and human-readable formatter for `seedgen --coverage`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use math_core::MethodId;
use serde::Serialize;

use crate::types::Tier;

const MAX_P99_T0_T6_US: u64 = 200_000;
const MAX_P99_T8_US: u64 = 2_000_000;

/// Stage-2 method allowlist: M4 methods are contract-only until their solvers land.
pub const STAGE2_METHOD_ALLOWLIST: &[MethodId] = &[
    MethodId::ComplexArith,
    MethodId::ComplexPolar,
    MethodId::ComplexPolyRoots,
    MethodId::CombinatoricsEval,
    MethodId::BinomialExpansion,
    MethodId::MatrixArith,
    MethodId::MatrixDet,
    MethodId::MatrixInverse,
    MethodId::MatrixRank,
    MethodId::MatrixEigen,
    MethodId::VectorOps,
    MethodId::SumFinite,
    MethodId::SeriesConvergence,
    MethodId::SeriesRadius,
    MethodId::ConicClassify,
    MethodId::FunctionAnalyze,
    MethodId::OdeFirstOrder,
    MethodId::OdeSecondOrder,
];

/// Reviewed zero-hit `RuleId` allowlist for rules structurally unreachable through `solve()`.
///
/// Verified against `math-core`: `canon(&problem)` in `engine/runner.rs` folds 22 M1/M2
/// arithmetic, polynomial, quadratic, and powers/logs rewrite patterns before `run_rule_phase`,
/// and `rational_together` in `CombineFractions` cancels GCDs before `rational_cancel_gcd` in
/// `ReduceFractions` (`engine/kernels.rs`). The 24 M4 kernel rules are contract-only until
/// their solver engines land (M4-06..M4-10), mirroring `STAGE2_METHOD_ALLOWLIST`.
/// Any unlisted zero-hit or newly hit entry fails CI.
pub const RULE_ZERO_HIT_ALLOWLIST: &[&str] = &[
    "abs_nonnegative_arg",
    "add_fractions_common_denom",
    "add_int",
    "comb_binomial_expand",
    "comb_choose_perm_eval",
    "comb_factorial_eval",
    "combine_linear_terms",
    "complex_arith_eval",
    "complex_polar_form",
    "complex_poly_roots",
    "conic_classify_canonical",
    "div_exact",
    "div_fractions",
    "exp_zero_or_one",
    "func_analyze_properties",
    "log_exact_power",
    "log_product_to_sum",
    "matrix_arith_eval",
    "matrix_det_eval",
    "matrix_eigen_eval",
    "matrix_inverse_eval",
    "matrix_rank_eval",
    "mul_fractions",
    "mul_int",
    "ode_apply_ivp",
    "ode_first_bernoulli",
    "ode_first_exact",
    "ode_first_homogeneous",
    "ode_first_linear",
    "ode_first_separable",
    "ode_second_const_coeff",
    "poly_diff_squares",
    "poly_factor_common",
    "pow_int",
    "pow_same_base_mul",
    "quad_degenerate_linear",
    "quad_discriminant",
    "quad_zero_product",
    "rational_cancel_gcd",
    "reduce_fraction",
    "root_nth_exact",
    "series_convergence_test",
    "series_power_radius",
    "sqrt_perfect_square",
    "sub_int",
    "sum_finite_eval",
    "vector_ops_eval",
];

/// Per-tier latency summary in microseconds.
#[derive(Clone, Debug, Serialize)]
pub struct TierLatency {
    pub tier: &'static str,
    pub count: usize,
    pub p50_us: u64,
    pub p99_us: u64,
    pub max_us: u64,
}

/// Per-family diversity failure when distinct rate falls below 90% without `Tag::BoundedSpace`.
#[derive(Clone, Debug, Serialize)]
pub struct DiversityViolation {
    pub family_id: &'static str,
    pub distinct: usize,
    pub total: usize,
}

/// Summary of one tracked [`crate::known_gaps::KnownSolverGap`] during coverage.
#[derive(Clone, Debug, Serialize)]
pub struct GapSummary {
    pub id: &'static str,
    pub family_id: &'static str,
    pub summary: &'static str,
    pub hits: usize,
}

/// Complete coverage, xfail, method/rule, diversity, and latency audit summary.
#[derive(Clone, Debug, Serialize)]
pub struct CoverageReport {
    pub active_families: usize,
    pub pending_families: usize,
    pub samples_per_family: usize,
    pub diversity_n: usize,
    pub total_runs: usize,
    pub hard_errors: usize,
    pub oracle_failures: usize,
    pub var_axis_failures: usize,
    pub xfail_hits: usize,
    pub xfail_gaps: Vec<GapSummary>,
    pub xfail_unexpected_passes: Vec<String>,
    pub xfail_stale_gaps: Vec<&'static str>,
    pub methods_total: usize,
    pub methods_hit: usize,
    pub methods_allowlisted: Vec<&'static str>,
    pub methods_stale_allowlist: Vec<&'static str>,
    pub methods_missing: Vec<&'static str>,
    pub expected_method_violations: Vec<String>,
    pub rules_total: usize,
    pub rules_hit: usize,
    pub rules_zero_hit: Vec<String>,
    pub rules_unlisted_zero_hit: Vec<String>,
    pub rules_stale_allowlist: Vec<&'static str>,
    pub diversity_violations: Vec<DiversityViolation>,
    pub latency_violations: Vec<String>,
    pub tier_latency: Vec<TierLatency>,
    pub passed: bool,
}

/// Partitions `MethodId::ALL` into allowlisted-unhit, stale-allowlisted, and missing methods.
#[must_use]
pub(crate) fn audit_methods(
    seen: &BTreeSet<MethodId>,
) -> (Vec<&'static str>, Vec<&'static str>, Vec<&'static str>) {
    let allow: BTreeSet<MethodId> = STAGE2_METHOD_ALLOWLIST.iter().copied().collect();
    let mut allowlisted = Vec::new();
    let mut stale = Vec::new();
    let mut missing = Vec::new();
    for &m in MethodId::ALL {
        match (seen.contains(&m), allow.contains(&m)) {
            (true, true) => stale.push(m.as_str()),
            (true, false) => {}
            (false, true) => allowlisted.push(m.as_str()),
            (false, false) => missing.push(m.as_str()),
        }
    }
    (allowlisted, stale, missing)
}

/// Summarizes per-tier latency histograms and enforces `p99` budgets (`<200ms` T0..T6, `<2s` T8).
#[must_use]
pub(crate) fn summarize_latency(
    latencies: BTreeMap<Tier, Vec<u64>>,
) -> (Vec<TierLatency>, Vec<String>) {
    let mut rows = Vec::new();
    let mut violations = Vec::new();
    for (tier, mut times) in latencies {
        times.sort_unstable();
        let count = times.len();
        let p50_us = percentile(&times, 50);
        let p99_us = percentile(&times, 99);
        let max_us = times.last().copied().unwrap_or(0);
        let limit = if tier == Tier::T8 {
            MAX_P99_T8_US
        } else {
            MAX_P99_T0_T6_US
        };
        if p99_us >= limit {
            violations.push(format!("{}: p99={}us >= {}us", tier.code(), p99_us, limit));
        }
        rows.push(TierLatency {
            tier: tier.code(),
            count,
            p50_us,
            p99_us,
            max_us,
        });
    }
    (rows, violations)
}

/// Ceiling nearest-rank percentile on a non-empty ascending slice.
#[must_use]
pub(crate) fn percentile(sorted: &[u64], pct: usize) -> u64 {
    if sorted.is_empty() {
        return 0;
    }
    let idx = (sorted.len() * pct)
        .div_ceil(100)
        .saturating_sub(1)
        .min(sorted.len() - 1);
    sorted[idx]
}

/// Formats a concise human-readable coverage audit table.
#[must_use]
pub fn format_coverage(rep: &CoverageReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "Coverage Audit: {} active (+{} pending) | runs={} | hard_err={} | oracle_fail={} | var_fail={} | xfail={}",
        rep.active_families,
        rep.pending_families,
        rep.total_runs,
        rep.hard_errors,
        rep.oracle_failures,
        rep.var_axis_failures,
        rep.xfail_hits
    );
    for g in &rep.xfail_gaps {
        let _ = writeln!(
            out,
            "  xfail [{}] ({}, hits={}): {}",
            g.id, g.family_id, g.hits, g.summary
        );
    }
    let _ = writeln!(
        out,
        "Methods: {}/{} hit | missing={} | expected_violations={}",
        rep.methods_hit,
        rep.methods_total,
        rep.methods_missing.len(),
        rep.expected_method_violations.len()
    );
    let _ = writeln!(
        out,
        "Rules:   {}/{} hit | zero_hit={} | unlisted={} | stale_allow={}",
        rep.rules_hit,
        rep.rules_total,
        rep.rules_zero_hit.len(),
        rep.rules_unlisted_zero_hit.len(),
        rep.rules_stale_allowlist.len()
    );
    let _ = writeln!(
        out,
        "Diversity (N={}): {} violations | Latency violations: {}",
        rep.diversity_n,
        rep.diversity_violations.len(),
        rep.latency_violations.len()
    );
    for t in &rep.tier_latency {
        let _ = writeln!(
            out,
            "  {} (n={:>3}): p50={:>5}us  p99={:>6}us  max={:>6}us",
            t.tier, t.count, t.p50_us, t.p99_us, t.max_us
        );
    }
    let _ = writeln!(out, "Verdict: {}", if rep.passed { "PASS" } else { "FAIL" });
    out
}
