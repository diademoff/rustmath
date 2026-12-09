//! Report types, topic aggregation, and Markdown rendering for SymPy gap discovery.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use serde::Serialize;

/// Final differential classification of one generated problem.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum GapVerdict {
    /// Both `math-core` (verified) and SymPy agree symbolically.
    Agreed,
    /// P0: `math-core` solved & verified, but SymPy disagrees.
    Disagree,
    /// P1: `math-core` rejected its own derivation in TCB verification.
    VerifyFail,
    /// P2: SymPy returned a clean elementary answer, `math-core` failed/unsupported.
    SolverGap,
    /// Neither system found a clean elementary answer (e.g., singular or non-elementary).
    BothUnsolved,
    /// SymPy timed out evaluating the case.
    SympyTimeout,
    /// Generated input failed to parse in `math-core`.
    ParseFail,
}

/// Evaluated outcome for one generated case.
#[derive(Clone, Debug, Serialize)]
pub struct GapCaseOutcome {
    /// Deterministic case id.
    pub id: String,
    /// Difficulty tier (`1..=4`).
    pub tier: u8,
    /// Topic bucket.
    pub topic: String,
    /// Subtopic hint in `docs/TOPIC-COVERAGE.md`.
    pub subtopic: String,
    /// Structural cluster tag.
    pub pattern: String,
    /// Keyboard-protocol input string.
    pub input: String,
    /// Differential verdict.
    pub verdict: GapVerdict,
    /// Rust solver diagnostic (`ok`, `VerificationFailed(...)`, `Unsupported(...)`, ...).
    pub rust_detail: String,
    /// SymPy comparator or independent solver output.
    pub sympy_detail: String,
}

/// Per-topic summary row.
#[derive(Clone, Debug, Default, Serialize)]
pub struct TopicGapStats {
    /// Difficulty tier.
    pub tier: u8,
    /// Topic name.
    pub topic: String,
    /// Total cases evaluated.
    pub total: usize,
    /// Agreed with SymPy.
    pub agreed: usize,
    /// P0 disagreements.
    pub disagree: usize,
    /// P1 verification failures.
    pub verify_fail: usize,
    /// P2 solver gaps where SymPy succeeded cleanly.
    pub solver_gap: usize,
    /// Unsolved by both or non-elementary.
    pub both_unsolved: usize,
    /// SymPy per-case timeouts.
    pub sympy_timeout: usize,
    /// Parse errors.
    pub parse_fail: usize,
}

/// Complete differential gap-finder report.
#[derive(Clone, Debug, Serialize)]
pub struct GapReport {
    /// SymPy version reported by Python.
    pub sympy_version: String,
    /// Per-topic summary rows ordered by `(tier, topic)`.
    pub topics: Vec<TopicGapStats>,
    /// Individual case outcomes.
    pub cases: Vec<GapCaseOutcome>,
}

/// Aggregates case outcomes into ordered per-topic statistics.
#[must_use]
pub fn aggregate_topics(outcomes: &[GapCaseOutcome]) -> Vec<TopicGapStats> {
    let mut map: BTreeMap<(u8, String), TopicGapStats> = BTreeMap::new();
    for item in outcomes {
        let entry = map
            .entry((item.tier, item.topic.clone()))
            .or_insert_with(|| TopicGapStats {
                tier: item.tier,
                topic: item.topic.clone(),
                ..TopicGapStats::default()
            });
        entry.total += 1;
        match item.verdict {
            GapVerdict::Agreed => entry.agreed += 1,
            GapVerdict::Disagree => entry.disagree += 1,
            GapVerdict::VerifyFail => entry.verify_fail += 1,
            GapVerdict::SolverGap => entry.solver_gap += 1,
            GapVerdict::BothUnsolved => entry.both_unsolved += 1,
            GapVerdict::SympyTimeout => entry.sympy_timeout += 1,
            GapVerdict::ParseFail => entry.parse_fail += 1,
        }
    }
    map.into_values().collect()
}

/// Renders a Markdown summary table and grouped P0/P1/P2 gap clusters.
#[must_use]
pub fn render_markdown(report: &GapReport, max_examples: usize) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "# SymPy Differential Gap Report (SymPy {})\n",
        report.sympy_version
    );
    render_summary_table(&mut out, &report.topics);
    for (title, verdict) in [
        ("P0 Disagreements", GapVerdict::Disagree),
        ("P1 Verification Failures", GapVerdict::VerifyFail),
        (
            "P2 Solver Gaps (SymPy Solved Cleanly)",
            GapVerdict::SolverGap,
        ),
        ("Parse Failures", GapVerdict::ParseFail),
    ] {
        render_cluster_section(&mut out, title, verdict, &report.cases, max_examples);
    }
    out
}

fn render_summary_table(out: &mut String, topics: &[TopicGapStats]) {
    out.push_str("| Tier | Topic | Total | Agreed | P0 Disagree | P1 VerifyFail | P2 SolverGap | BothUnsolved | Timeout | ParseFail | Pass % |\n");
    out.push_str("|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n");

    let mut sum = TopicGapStats::default();
    for row in topics {
        add_stats(&mut sum, row);
        let pct = pass_percent(
            row.agreed,
            row.agreed + row.disagree + row.verify_fail + row.solver_gap,
        );
        let _ = writeln!(
            out,
            "| T{} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {:.1}% |",
            row.tier,
            row.topic,
            row.total,
            row.agreed,
            row.disagree,
            row.verify_fail,
            row.solver_gap,
            row.both_unsolved,
            row.sympy_timeout,
            row.parse_fail,
            pct
        );
    }
    let total_pct = pass_percent(
        sum.agreed,
        sum.agreed + sum.disagree + sum.verify_fail + sum.solver_gap,
    );
    let _ = writeln!(
        out,
        "| **all** | **all** | **{}** | **{}** | **{}** | **{}** | **{}** | **{}** | **{}** | **{}** | **{:.1}%** |\n",
        sum.total,
        sum.agreed,
        sum.disagree,
        sum.verify_fail,
        sum.solver_gap,
        sum.both_unsolved,
        sum.sympy_timeout,
        sum.parse_fail,
        total_pct
    );
}

fn add_stats(sum: &mut TopicGapStats, row: &TopicGapStats) {
    sum.total += row.total;
    sum.agreed += row.agreed;
    sum.disagree += row.disagree;
    sum.verify_fail += row.verify_fail;
    sum.solver_gap += row.solver_gap;
    sum.both_unsolved += row.both_unsolved;
    sum.sympy_timeout += row.sympy_timeout;
    sum.parse_fail += row.parse_fail;
}

fn pass_percent(agreed: usize, denom: usize) -> f64 {
    if denom == 0 {
        return 100.0;
    }
    let num = u32::try_from(agreed).unwrap_or(u32::MAX);
    let den = u32::try_from(denom).unwrap_or(u32::MAX);
    f64::from(num) * 100.0 / f64::from(den)
}

fn render_cluster_section(
    out: &mut String,
    title: &str,
    verdict: GapVerdict,
    cases: &[GapCaseOutcome],
    max_examples: usize,
) {
    let mut grouped: BTreeMap<(u8, &str, &str, &str), Vec<&GapCaseOutcome>> = BTreeMap::new();
    for item in cases.iter().filter(|c| c.verdict == verdict) {
        grouped
            .entry((item.tier, &item.topic, &item.subtopic, &item.pattern))
            .or_default()
            .push(item);
    }
    if grouped.is_empty() {
        return;
    }
    let _ = writeln!(out, "## {title}\n");
    for ((tier, topic, subtopic, pattern), items) in grouped {
        let _ = writeln!(
            out,
            "- **T{tier} `{topic}` / `{pattern}`** (subtopic `{subtopic}`, count: {})",
            items.len()
        );
        for sample in items.iter().take(max_examples) {
            let _ = writeln!(
                out,
                "  - `{}` `{}` | rust: `{}` | sympy: `{}`",
                sample.id, sample.input, sample.rust_detail, sample.sympy_detail
            );
        }
    }
    out.push('\n');
}
