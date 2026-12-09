//! Tiered differential SymPy gap-finder CLI for `math-oracle`.

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::process::ExitCode;

use math_oracle::gap_gen::generate_cases;
use math_oracle::gap_runner::{GapVerdict, render_markdown, run_gap_batch};

struct CliArgs {
    tier: Option<u8>,
    topic: Option<String>,
    per_topic: usize,
    seed: u64,
    timeout_sec: u64,
    max_examples: usize,
    json_out: Option<String>,
    markdown_out: Option<String>,
}

impl Default for CliArgs {
    fn default() -> Self {
        Self {
            tier: None,
            topic: None,
            per_topic: 25,
            seed: 1,
            timeout_sec: 2,
            max_examples: 3,
            json_out: None,
            markdown_out: None,
        }
    }
}

fn next_val<'a>(args: &'a [String], idx: &mut usize, flag: &str) -> Result<&'a str, String> {
    *idx += 1;
    args.get(*idx)
        .map(String::as_str)
        .ok_or_else(|| format!("{flag} requires a value"))
}

fn parse_tier(val: &str) -> Result<Option<u8>, String> {
    if val == "all" {
        return Ok(None);
    }
    let parsed = val
        .parse::<u8>()
        .map_err(|_| format!("invalid --tier '{val}'"))?;
    if !(1..=4).contains(&parsed) {
        return Err(format!("--tier must be 1..=4, got {parsed}"));
    }
    Ok(Some(parsed))
}

fn parse_args(args: &[String]) -> Result<CliArgs, String> {
    let mut cfg = CliArgs::default();
    let mut idx = 0;
    while idx < args.len() {
        match args[idx].as_str() {
            "--tier" => cfg.tier = parse_tier(next_val(args, &mut idx, "--tier")?)?,
            "--topic" => cfg.topic = Some(next_val(args, &mut idx, "--topic")?.to_owned()),
            "--per-topic" => {
                let val = next_val(args, &mut idx, "--per-topic")?;
                cfg.per_topic = val
                    .parse()
                    .map_err(|_| format!("invalid --per-topic '{val}'"))?;
            }
            "--seed" => {
                let val = next_val(args, &mut idx, "--seed")?;
                cfg.seed = val.parse().map_err(|_| format!("invalid --seed '{val}'"))?;
            }
            "--timeout" => {
                let val = next_val(args, &mut idx, "--timeout")?;
                cfg.timeout_sec = val
                    .parse()
                    .map_err(|_| format!("invalid --timeout '{val}'"))?;
            }
            "--max-examples" => {
                let val = next_val(args, &mut idx, "--max-examples")?;
                cfg.max_examples = val
                    .parse()
                    .map_err(|_| format!("invalid --max-examples '{val}'"))?;
            }
            "--json" => cfg.json_out = Some(next_val(args, &mut idx, "--json")?.to_owned()),
            "--markdown" => {
                cfg.markdown_out = Some(next_val(args, &mut idx, "--markdown")?.to_owned());
            }
            "--help" | "-h" => {
                return Err(
                    "usage: gap_finder [--tier 1|2|3|4|all] [--topic NAME] [--per-topic N] [--seed U64] [--timeout SEC] [--max-examples N] [--json PATH] [--markdown PATH]"
                        .to_owned(),
                );
            }
            other => return Err(format!("unknown argument '{other}'")),
        }
        idx += 1;
    }
    Ok(cfg)
}

fn main() -> ExitCode {
    let raw: Vec<String> = env::args().skip(1).collect();
    let cfg = match parse_args(&raw) {
        Ok(cfg) => cfg,
        Err(msg) => {
            eprintln!("{msg}");
            return ExitCode::from(2);
        }
    };
    let cases = generate_cases(cfg.seed, cfg.tier, cfg.topic.as_deref(), cfg.per_topic);
    if cases.is_empty() {
        eprintln!("no cases matched the requested filters");
        return ExitCode::from(2);
    }
    let report = match run_gap_batch(&cases, cfg.timeout_sec) {
        Ok(report) => report,
        Err(err) => {
            eprintln!("gap_finder error: {err}");
            return ExitCode::from(1);
        }
    };
    let markdown = render_markdown(&report, cfg.max_examples);
    print!("{markdown}");

    if let Some(path) = &cfg.markdown_out
        && let Err(err) = fs::write(path, &markdown)
    {
        eprintln!("failed to write markdown report to {path}: {err}");
        return ExitCode::from(1);
    }
    if let Some(path) = &cfg.json_out {
        match serde_json::to_string_pretty(&report) {
            Ok(text) => {
                if let Err(err) = fs::write(path, text) {
                    eprintln!("failed to write JSON report to {path}: {err}");
                    return ExitCode::from(1);
                }
            }
            Err(err) => {
                eprintln!("failed to serialize JSON report: {err}");
                return ExitCode::from(1);
            }
        }
    }

    let p0 = report
        .cases
        .iter()
        .filter(|c| c.verdict == GapVerdict::Disagree)
        .count();
    if p0 > 0 {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
