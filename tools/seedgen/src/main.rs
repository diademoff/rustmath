//! CLI entrypoint for the `seedgen` deterministic difficulty-ladder QA core.

#![forbid(unsafe_code)]

mod cli;
mod cli_types;

use std::env;
use std::process::ExitCode;

use cli::{CliConfig, Mode, parse_args, print_help};
use seedgen::coverage::{format_coverage, run_coverage};
use seedgen::export::export_stratified_corpus;
use seedgen::inspect::{InspectionReport, inspect_case};
use seedgen::registry::{all_families, families_with_tag};
use seedgen::render_out::{
    format_card, format_family_list, format_only_gen, format_summary_row, summary_header,
};
use seedgen::rng::{Rng, sample_log_uniform, system_entropy};
use seedgen::{
    BuiltCase, GeneratedProblem, generate_case, generate_for_family, generate_for_topic_case,
    shrink_failure, sweep_seeds,
};

type CasePair = (GeneratedProblem, BuiltCase);

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let cfg = match parse_args(&args) {
        Ok(cfg) => cfg,
        Err(msg) => {
            eprintln!("error: {msg}\nRun `seedgen --help` for usage.");
            return ExitCode::from(2);
        }
    };
    match &cfg.mode {
        Mode::Help => {
            print_help();
            ExitCode::SUCCESS
        }
        Mode::ListFamilies { tier, topic, tag } => run_list_families(*tier, *topic, *tag, cfg.json),
        Mode::Coverage {
            samples,
            diversity,
            strict,
        } => run_coverage_cmd(*samples, *diversity, *strict, cfg.json),
        Mode::ExportCorpus {
            samples,
            tier,
            topic,
            family,
        } => run_export(*samples, *tier, *topic, family.as_deref()),
        _ => run_generation_cmd(&cfg),
    }
}

fn run_generation_cmd(cfg: &CliConfig) -> ExitCode {
    let cases = match build_cases(&cfg.mode) {
        Ok(list) => list,
        Err(msg) => {
            eprintln!("error: {msg}");
            return ExitCode::from(2);
        }
    };
    if cfg.shrink {
        return run_shrink(&cases, cfg);
    }
    if cfg.only_gen {
        let problems: Vec<GeneratedProblem> = cases.into_iter().map(|(p, _)| p).collect();
        return emit_only_gen(&problems, cfg.json);
    }
    if cfg.json {
        return emit_json_reports(cases, cfg);
    }
    stream_text_reports(cases, cfg)
}

fn run_list_families(
    tier: Option<seedgen::Tier>,
    topic: Option<seedgen::Topic>,
    tag: Option<seedgen::Tag>,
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
        return print_json_result(serde_json::to_string_pretty(&rows), false);
    }
    print!("{}", format_family_list(&list));
    ExitCode::SUCCESS
}

fn run_coverage_cmd(samples: usize, diversity: usize, strict: bool, json: bool) -> ExitCode {
    let report = run_coverage(samples, diversity, strict);
    if json {
        return print_json_result(serde_json::to_string_pretty(&report), !report.passed);
    }
    print!("{}", format_coverage(&report));
    if report.passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn run_export(
    samples: usize,
    tier: Option<seedgen::Tier>,
    topic: Option<seedgen::Topic>,
    family: Option<&str>,
) -> ExitCode {
    let corpus = export_stratified_corpus(samples, tier, topic, family);
    print_json_result(serde_json::to_string_pretty(&corpus), false)
}

fn run_shrink(cases: &[CasePair], cfg: &CliConfig) -> ExitCode {
    let Some((prob, _)) = cases.first() else {
        return ExitCode::from(2);
    };
    match shrink_failure(
        prob.family_id,
        prob.local_seed,
        prob.scale_bps,
        prob.var,
        cfg.locale,
    ) {
        None => {
            if cfg.json {
                return print_json_result(
                    serde_json::to_string_pretty(&serde_json::json!({
                        "shrunk": false,
                        "family_id": prob.family_id,
                        "local_seed": prob.local_seed,
                        "scale_bps": prob.scale_bps
                    })),
                    false,
                );
            }
            println!(
                "No failure to shrink for {} (local_seed={}, scale={}bps).",
                prob.family_id, prob.local_seed, prob.scale_bps
            );
            ExitCode::SUCCESS
        }
        Some(minimal) => {
            if cfg.json {
                return print_json_result(serde_json::to_string_pretty(&minimal), true);
            }
            print!("{}", format_card(&minimal, cfg.locale, cfg.all_methods));
            ExitCode::from(1)
        }
    }
}

fn build_cases(mode: &Mode) -> Result<Vec<CasePair>, String> {
    match mode {
        Mode::Single { seed, var } => build_single(*seed, var.as_deref()),
        Mode::Family {
            id,
            seed,
            scale,
            var,
        } => Ok(vec![generate_for_family(
            id,
            *seed,
            *scale,
            var.as_deref(),
        )?]),
        Mode::Tag { tag, seed, var } => build_tag(*tag, *seed, var.as_deref()),
        Mode::TopicFocused { topic, seed, var } => Ok(vec![generate_for_topic_case(
            *topic,
            *seed,
            var.as_deref(),
        )?]),
        Mode::Random {
            tier,
            min,
            max,
            count,
            rng_seed,
        } => build_random(*tier, *min, *max, *count, *rng_seed),
        Mode::Range { start, end, step } => Ok(build_range(*start, *end, *step)),
        Mode::Sweep(count) => Ok(sweep_seeds(*count, false)
            .into_iter()
            .map(generate_case)
            .collect()),
        _ => Ok(Vec::new()),
    }
}

fn build_single(seed: u64, var: Option<&str>) -> Result<Vec<CasePair>, String> {
    let (p, b) = generate_case(seed);
    match var {
        None => Ok(vec![(p, b)]),
        Some(v) => Ok(vec![generate_for_family(
            p.family_id,
            p.local_seed,
            Some(p.scale_bps),
            Some(v),
        )?]),
    }
}

fn build_tag(tag: seedgen::Tag, seed: u64, var: Option<&str>) -> Result<Vec<CasePair>, String> {
    let fams = families_with_tag(tag);
    if fams.is_empty() {
        return Err(format!("no families with tag '{}'", tag.as_str()));
    }
    fams.into_iter()
        .map(|f| generate_for_family(f.id, seed, None, var))
        .collect()
}

fn build_random(
    tier: Option<seedgen::Tier>,
    min: Option<u64>,
    max: Option<u64>,
    count: usize,
    rng_seed: Option<u64>,
) -> Result<Vec<CasePair>, String> {
    let mut rng = Rng::new(rng_seed.unwrap_or_else(system_entropy), 0x7a1d_0001);
    (0..count)
        .map(|_| sample_log_uniform(tier, min, max, rng.next_u64()).map(generate_case))
        .collect()
}

fn build_range(start: u64, end: u64, step: u64) -> Vec<CasePair> {
    let stride = step.max(1);
    let (mut out, mut cur) = (Vec::new(), start);
    while cur <= end {
        out.push(generate_case(cur));
        match cur.checked_add(stride) {
            Some(next) if next > cur => cur = next,
            _ => break,
        }
    }
    out
}

fn emit_only_gen(problems: &[GeneratedProblem], json: bool) -> ExitCode {
    if json {
        let rendered = if problems.len() == 1 {
            serde_json::to_string_pretty(&problems[0])
        } else {
            serde_json::to_string_pretty(problems)
        };
        return print_json_result(rendered, false);
    }
    for (idx, problem) in problems.iter().enumerate() {
        if idx > 0 {
            println!();
        }
        print!("{}", format_only_gen(problem));
    }
    ExitCode::SUCCESS
}

fn emit_json_reports(cases: Vec<CasePair>, cfg: &CliConfig) -> ExitCode {
    let mut reports: Vec<InspectionReport> = cases
        .into_iter()
        .map(|(p, b)| inspect_case(p, &b, cfg.locale))
        .collect();
    let has_hard_err = reports.iter().any(InspectionReport::is_hard_error);
    if cfg.only_interesting {
        reports.retain(|r| !r.interesting_flags.is_empty());
    }
    let is_batch = matches!(
        cfg.mode,
        Mode::Range { .. } | Mode::Sweep(_) | Mode::Tag { .. } | Mode::Random { count: 2.., .. }
    );
    let rendered = if reports.len() == 1 && !is_batch {
        serde_json::to_string_pretty(&reports[0])
    } else {
        serde_json::to_string_pretty(&reports)
    };
    print_json_result(rendered, has_hard_err)
}

fn stream_text_reports(cases: Vec<CasePair>, cfg: &CliConfig) -> ExitCode {
    if cfg.summary {
        println!("{}", summary_header());
    }
    let mut emitted = 0usize;
    let mut has_hard_err = false;
    for (problem, built) in cases {
        let report = inspect_case(problem, &built, cfg.locale);
        if report.is_hard_error() {
            has_hard_err = true;
        }
        if cfg.only_interesting && report.interesting_flags.is_empty() {
            continue;
        }
        if cfg.summary {
            println!("{}", format_summary_row(&report));
        } else {
            if emitted > 0 {
                println!("------------------------------------------------------------");
            }
            print!("{}", format_card(&report, cfg.locale, cfg.all_methods));
        }
        emitted += 1;
    }
    if emitted == 0 && !cfg.summary {
        println!("No matching problems.");
    }
    if has_hard_err {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn print_json_result(result: Result<String, serde_json::Error>, has_hard_err: bool) -> ExitCode {
    match result {
        Ok(text) => {
            println!("{text}");
            if has_hard_err {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(err) => {
            eprintln!("error: failed to serialize JSON: {err}");
            ExitCode::from(1)
        }
    }
}
