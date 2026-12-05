//! CLI entrypoint for the `seedgen` deterministic difficulty-ladder inspector.

#![forbid(unsafe_code)]

mod cli;

use std::env;
use std::process::ExitCode;

use cli::{CliConfig, Mode, parse_args, print_help};
use seedgen::inspect::{InspectionReport, inspect_problem};
use seedgen::render_out::{format_card, format_only_gen, format_summary_row, summary_header};
use seedgen::rng::{sample_log_uniform, system_entropy};
use seedgen::{GeneratedProblem, generate, generate_for_topic, sweep_seeds};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let cfg = match parse_args(&args) {
        Ok(cfg) => cfg,
        Err(msg) => {
            eprintln!("error: {msg}\nRun `seedgen --help` for usage.");
            return ExitCode::from(2);
        }
    };
    if matches!(cfg.mode, Mode::Help) {
        print_help();
        return ExitCode::SUCCESS;
    }
    let problems = match build_problems(&cfg.mode) {
        Ok(list) => list,
        Err(msg) => {
            eprintln!("error: {msg}");
            return ExitCode::from(2);
        }
    };
    if cfg.only_gen {
        return emit_only_gen(&problems, cfg.json);
    }
    if cfg.json {
        return emit_json_reports(problems, &cfg);
    }
    stream_text_reports(problems, &cfg)
}

fn build_problems(mode: &Mode) -> Result<Vec<GeneratedProblem>, String> {
    match *mode {
        Mode::Single(seed) => Ok(vec![generate(seed)]),
        Mode::Random { tier, min, max } => {
            let seed = sample_log_uniform(tier, min, max, system_entropy())?;
            Ok(vec![generate(seed)])
        }
        Mode::Range { start, end, step } => {
            let stride = step.max(1);
            let mut out = Vec::new();
            let mut cur = start;
            while cur <= end {
                out.push(generate(cur));
                match cur.checked_add(stride) {
                    Some(next) if next > cur => cur = next,
                    _ => break,
                }
            }
            Ok(out)
        }
        Mode::Sweep(count) => Ok(sweep_seeds(count, false)
            .into_iter()
            .map(generate)
            .collect()),
        Mode::TopicFocused { topic, seed } => Ok(vec![generate_for_topic(topic, seed)]),
        Mode::Help => Ok(Vec::new()),
    }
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

fn emit_json_reports(problems: Vec<GeneratedProblem>, cfg: &CliConfig) -> ExitCode {
    let mut reports: Vec<InspectionReport> = problems
        .into_iter()
        .map(|p| inspect_problem(p, cfg.locale))
        .collect();
    let has_hard_err = reports.iter().any(InspectionReport::is_hard_error);
    if cfg.only_interesting {
        reports.retain(|r| !r.interesting_flags.is_empty());
    }
    let is_batch = matches!(cfg.mode, Mode::Range { .. } | Mode::Sweep(_));
    let rendered = if reports.len() == 1 && !is_batch {
        serde_json::to_string_pretty(&reports[0])
    } else {
        serde_json::to_string_pretty(&reports)
    };
    print_json_result(rendered, has_hard_err)
}

fn stream_text_reports(problems: Vec<GeneratedProblem>, cfg: &CliConfig) -> ExitCode {
    if cfg.summary {
        println!("{}", summary_header());
    }
    let mut emitted = 0usize;
    let mut has_hard_err = false;
    for problem in problems {
        let report = inspect_problem(problem, cfg.locale);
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
