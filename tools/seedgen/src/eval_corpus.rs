//! Corpus loading, case evaluation and aggregate reporting.
use crate::eval_rubric::{CaseOutcome, Verdict, evaluate_case};
use crate::eval_schema::{RealWorldCase, RealWorldCorpus, StageVersion};
use math_core::ast::{MethodId, Opts, SymbolId};
use math_core::{Expr, parse_protocol, to_expr_for_solve};
use math_steps::{Locale, TextSpan, TheoryCard};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
/// Per-subtopic tally of three-way verdicts.
#[derive(Clone, Debug, Default)]
pub struct SubtopicStats {
    pub active_pass: u32,
    pub active_fail: u32,
    pub xfail_ok: u32,
    pub xfail_unexpected_pass: u32,
    pub xfail_stage_overdue: u32,
    pub oos_ok: u32,
    pub oos_fail: u32,
    pub multi_method: u32,
}
impl SubtopicStats {
    fn record(&mut self, outcome: &CaseOutcome) {
        match outcome.verdict {
            Verdict::ActivePass => self.active_pass += 1,
            Verdict::ActiveFail => self.active_fail += 1,
            Verdict::XfailOk => self.xfail_ok += 1,
            Verdict::XfailUnexpectedPass => self.xfail_unexpected_pass += 1,
            Verdict::XfailStageOverdue => self.xfail_stage_overdue += 1,
            Verdict::OosOk => self.oos_ok += 1,
            Verdict::OosFail => self.oos_fail += 1,
        }
        if outcome.multi_method {
            self.multi_method += 1;
        }
    }
}
/// Evaluated corpus with per-subtopic aggregates.
#[derive(Clone, Debug, Default)]
pub struct CorpusReport {
    pub cases: Vec<CaseOutcome>,
    pub by_subtopic: BTreeMap<String, SubtopicStats>,
}
impl CorpusReport {
    fn add(&mut self, outcome: CaseOutcome) {
        self.by_subtopic
            .entry(outcome.subtopic_id.clone())
            .or_default()
            .record(&outcome);
        self.cases.push(outcome);
    }
    #[must_use]
    pub fn hard_failures(&self) -> usize {
        self.cases.iter().filter(|c| c.is_hard_failure()).count()
    }
    #[must_use]
    pub fn overdue(&self) -> Vec<&CaseOutcome> {
        self.cases
            .iter()
            .filter(|c| c.verdict == Verdict::XfailStageOverdue)
            .collect()
    }
}
pub(crate) fn validate_case(case: &RealWorldCase) -> Result<(), String> {
    if case.id.is_empty() || case.subtopic_id.is_empty() || case.input.is_empty() {
        return Err("case id, subtopic_id and input must be non-empty".to_owned());
    }
    if let Some(mode) = &case.analysis_mode
        && !matches!(
            mode.as_str(),
            "conic_section" | "function_properties" | "complex_polar"
        )
    {
        return Err(format!("case {}: unknown analysis_mode {mode}", case.id));
    }
    if let Some(reject) = &case.expected_reject
        && reject != "parse_error"
    {
        return Err(format!(
            "case {}: unknown expected_reject {reject}",
            case.id
        ));
    }
    check_method(case.method.as_deref())?;
    for name in case
        .primary_methods
        .iter()
        .chain(&case.required_alternatives)
        .chain(case.method_rubrics.keys())
    {
        check_method(Some(name))?;
    }
    Ok(())
}
fn check_method(name: Option<&str>) -> Result<(), String> {
    match name {
        Some(name) if MethodId::from_str_name(name).is_none() => {
            Err(format!("unknown method '{name}'"))
        }
        _ => Ok(()),
    }
}
pub(crate) fn parse_problem(case: &RealWorldCase) -> Result<Expr, String> {
    let node = parse_protocol(&case.input).map_err(|error| format!("parse: {error:?}"))?;
    to_expr_for_solve(&node).map_err(|error| format!("convert: {error:?}"))
}
pub(crate) fn build_opts(case: &RealWorldCase) -> Result<Opts, String> {
    let mut opts = Opts::new();
    if let Some(name) = &case.target_var {
        opts = opts.with_target_var(SymbolId::new(name));
    }
    if let Some(names) = &case.system_vars {
        opts = opts.with_system_vars(names.iter().map(SymbolId::new).collect());
    }
    if case.area_mode {
        opts = opts.with_area_mode(true);
    }
    if let Some(order) = case.deriv_order {
        opts = opts.with_deriv_order(order);
    }
    if case.allow_complex {
        opts = opts.with_allow_complex(true);
    }
    if let Some(mode) = &case.analysis_mode {
        let mode = match mode.as_str() {
            "conic_section" => math_core::AnalysisMode::ConicSection,
            "function_properties" => math_core::AnalysisMode::FunctionProperties,
            "complex_polar" => math_core::AnalysisMode::ComplexPolar,
            other => return Err(format!("unknown analysis_mode {other}")),
        };
        opts = opts.with_analysis_mode(mode);
    }
    if let Some(name) = &case.method {
        let method =
            MethodId::from_str_name(name).ok_or_else(|| format!("unknown forced method {name}"))?;
        opts = opts.with_method(method);
    }
    Ok(opts)
}
pub(crate) fn check_theory(
    locale: Locale,
    label: &str,
    key: &str,
    card: &TheoryCard,
    failures: &mut Vec<String>,
) {
    check_text(
        &card.formula,
        &format!("{label} theory {key} formula"),
        failures,
    );
    let (text, spans, after) = if locale == Locale::Ru {
        (
            &card.text_ru,
            &card.formula_spans_ru,
            &card.example_after_spans_ru,
        )
    } else {
        (
            &card.text_en,
            &card.formula_spans_en,
            &card.example_after_spans_en,
        )
    };
    check_text(text, &format!("{label} theory {key} text"), failures);
    if spans.is_empty() {
        failures.push(format!("axis4: {label} theory {key} has no formula spans"));
    }
    if card.example_before_display == card.example_after_display && after.is_empty() {
        failures.push(format!(
            "axis4: {label} theory {key} has no observable example"
        ));
    }
    if text.contains(&card.rule_id) {
        failures.push(format!("axis4: {label} theory {key} leaks a rule id"));
    }
}
pub(crate) fn check_spans(spans: &[TextSpan], label: &str, failures: &mut Vec<String>) {
    for span in spans {
        if let TextSpan::Text { text } = span {
            check_text(text, &format!("{label} span"), failures);
        }
    }
}
pub(crate) fn check_text(text: &str, field: &str, failures: &mut Vec<String>) {
    if has_placeholder(text) {
        failures.push(format!("axis4: {field} leaks a placeholder"));
    }
}
fn has_placeholder(text: &str) -> bool {
    let brace = text.split('{').skip(1).any(|tail| {
        tail.split_once('}').is_some_and(|(inner, _)| {
            !inner.is_empty() && inner.bytes().all(|b| b.is_ascii_digit())
        })
    });
    brace
        || text
            .split("ARG")
            .skip(1)
            .any(|tail| tail.bytes().next().is_some_and(|b| b.is_ascii_digit()))
}
#[must_use]
pub fn corpora_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("corpora")
}
#[must_use]
pub fn default_corpus_paths() -> Vec<PathBuf> {
    (1..=4)
        .map(|m| corpora_dir().join(format!("realworld_m{m}.json")))
        .collect()
}
pub fn load_corpus(path: &Path) -> Result<RealWorldCorpus, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let corpus: RealWorldCorpus =
        serde_json::from_str(&text).map_err(|e| format!("decode {}: {e}", path.display()))?;
    let mut ids = BTreeSet::new();
    for case in &corpus.cases {
        validate_case(case)?;
        if !ids.insert(case.id.clone()) {
            return Err(format!("duplicate case id '{}'", case.id));
        }
    }
    Ok(corpus)
}
/// Evaluates one corpus shard.
#[must_use]
pub fn evaluate_corpus(corpus: &RealWorldCorpus, stage: Option<&StageVersion>) -> CorpusReport {
    let mut report = CorpusReport::default();
    for case in &corpus.cases {
        report.add(evaluate_case(case, stage));
    }
    report
}
/// Loads and evaluates every shard path.
pub fn evaluate_paths(
    paths: &[PathBuf],
    stage: Option<&StageVersion>,
) -> Result<CorpusReport, String> {
    let mut report = CorpusReport::default();
    for path in paths {
        for outcome in evaluate_corpus(&load_corpus(path)?, stage).cases {
            report.add(outcome);
        }
    }
    Ok(report)
}
/// Formats a short human-readable report.
#[must_use]
pub fn format_text(report: &CorpusReport) -> String {
    crate::topic_matrix::format_corpus_text(report)
}

/// Formats a structured JSON report.
///
/// # Errors
/// Returns a serialization error for the generated report.
pub fn format_json(report: &CorpusReport) -> Result<String, serde_json::Error> {
    crate::topic_matrix::format_corpus_json(report)
}
