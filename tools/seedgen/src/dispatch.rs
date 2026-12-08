//! Command dispatch for the standalone and new `seedgen` modes.

use std::path::PathBuf;
use std::process::ExitCode;

use seedgen::coverage::{format_coverage, run_coverage};
use seedgen::eval_corpus::{default_corpus_paths, evaluate_paths, format_json, format_text};
use seedgen::eval_schema::StageVersion;
use seedgen::export::export_stratified_corpus_offset;
use seedgen::registry::all_families;
use seedgen::render_out::format_family_list;
use seedgen::topic_matrix::{
    check_docs, format_corpus_text, load_matrix, render_markdown, stage_overdue,
};
use seedgen::{Tag, Tier, Topic};

pub(crate) fn run_list_families(
    tier: Option<Tier>,
    topic: Option<Topic>,
    tag: Option<Tag>,
    json: bool,
) -> ExitCode {
    let list: Vec<_> = all_families()
        .iter()
        .copied()
        .filter(|f| {
            tier.is_none_or(|t| f.tier == t)
                && topic.is_none_or(|t| f.topic == t)
                && tag.is_none_or(|g| f.tags.contains(&g))
        })
        .collect();
    if json {
        let rows: Vec<_> = list
            .iter()
            .map(|f| {
                serde_json::json!({
                    "id": f.id,
                    "tier": f.tier.code(),
                    "topic": f.topic.slug(),
                    "difficulty_weight": f.difficulty_weight,
                    "allowed_vars": f.allowed_vars,
                    "tags": f.tags.iter().map(|t| t.as_str()).collect::<Vec<_>>(),
                })
            })
            .collect();
        return crate::print_json_result(serde_json::to_string_pretty(&rows), false);
    }
    print!("{}", format_family_list(&list));
    ExitCode::SUCCESS
}

pub(crate) fn run_coverage_cmd(
    samples: usize,
    diversity: usize,
    strict: bool,
    json: bool,
) -> ExitCode {
    let report = run_coverage(samples, diversity, strict);
    if json {
        return crate::print_json_result(serde_json::to_string_pretty(&report), !report.passed);
    }
    print!("{}", format_coverage(&report));
    if report.passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

pub(crate) fn run_export(
    samples: usize,
    seed_offset: u64,
    tier: Option<Tier>,
    topic: Option<Topic>,
    family: Option<&str>,
) -> ExitCode {
    let corpus = export_stratified_corpus_offset(samples, seed_offset, tier, topic, family);
    crate::print_json_result(serde_json::to_string_pretty(&corpus), false)
}

pub(crate) fn run_eval_corpus(path: &str, json: bool) -> ExitCode {
    let report = match evaluate_paths(&[PathBuf::from(path)], None) {
        Ok(report) => report,
        Err(message) => return corpus_error(&message),
    };
    if json {
        return crate::print_json_result(format_json(&report), report.hard_failures() > 0);
    }
    print!("{}", format_text(&report));
    exit_for_failures(report.hard_failures())
}

pub(crate) fn run_matrix(markdown: bool, check_docs_flag: bool, stage: Option<String>) -> ExitCode {
    let stage = match stage.as_deref().map(StageVersion::parse).transpose() {
        Ok(stage) => stage,
        Err(message) => return stage_error(&message),
    };
    let matrix = match load_matrix() {
        Ok(matrix) => matrix,
        Err(message) => return corpus_error(&message),
    };
    let report = match evaluate_paths(&default_corpus_paths(), stage.as_ref()) {
        Ok(report) => report,
        Err(message) => return corpus_error(&message),
    };
    if stage.is_some() {
        let overdue = stage_overdue(&report);
        if !overdue.is_empty() {
            for case in &overdue {
                eprintln!("overdue xfail {} at {}", case.id, case.target_stage);
            }
            return ExitCode::from(1);
        }
    }
    if check_docs_flag {
        let rendered = render_markdown(&matrix, &report);
        if let Err(message) = check_docs(&rendered) {
            eprintln!("error: {message}");
            return ExitCode::from(1);
        }
        if !markdown {
            println!("docs/TOPIC-COVERAGE.md is up to date.");
            return exit_for_failures(report.hard_failures());
        }
    }
    if markdown {
        print!("{}", render_markdown(&matrix, &report));
        return exit_for_failures(report.hard_failures());
    }
    print!("{}", format_corpus_text(&report));
    exit_for_failures(report.hard_failures())
}

fn exit_for_failures(failures: usize) -> ExitCode {
    if failures == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn corpus_error(message: &str) -> ExitCode {
    eprintln!("error: {message}");
    ExitCode::from(2)
}

fn stage_error(message: &str) -> ExitCode {
    eprintln!("error: invalid --stage: {message}");
    ExitCode::from(2)
}
