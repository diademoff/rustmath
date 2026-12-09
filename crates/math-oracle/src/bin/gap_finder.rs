//! Tiered differential SymPy gap-finder CLI for `math-oracle`.

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::Path;
use std::process::ExitCode;

use math_oracle::gap_external::load_external_jsonl;
use math_oracle::gap_gen::generate_cases;
use math_oracle::gap_runner::{GapVerdict, render_markdown, run_gap_batch_chunked};

struct CliArgs {
    tier: Option<u8>,
    topic: Option<String>,
    per_topic: usize,
    seed: u64,
    seed_to: Option<u64>,
    timeout_sec: u64,
    max_examples: usize,
    external_path: Option<String>,
    limit: Option<usize>,
    chunk_size: usize,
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
            seed_to: None,
            timeout_sec: 2,
            max_examples: 3,
            external_path: None,
            limit: None,
            chunk_size: 0,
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

fn parse_num<T: std::str::FromStr>(
    args: &[String],
    idx: &mut usize,
    flag: &str,
) -> Result<T, String> {
    let val = next_val(args, idx, flag)?;
    val.parse::<T>()
        .map_err(|_| format!("invalid {flag} '{val}'"))
}

fn parse_args(args: &[String]) -> Result<CliArgs, String> {
    let mut cfg = CliArgs::default();
    let mut idx = 0;
    while idx < args.len() {
        match args[idx].as_str() {
            "--tier" => cfg.tier = parse_tier(next_val(args, &mut idx, "--tier")?)?,
            "--topic" => cfg.topic = Some(next_val(args, &mut idx, "--topic")?.to_owned()),
            "--per-topic" => cfg.per_topic = parse_num(args, &mut idx, "--per-topic")?,
            "--seed" => cfg.seed = parse_num(args, &mut idx, "--seed")?,
            "--seed-to" => cfg.seed_to = Some(parse_num(args, &mut idx, "--seed-to")?),
            "--timeout" => cfg.timeout_sec = parse_num(args, &mut idx, "--timeout")?,
            "--max-examples" => cfg.max_examples = parse_num(args, &mut idx, "--max-examples")?,
            "--external" => {
                cfg.external_path = Some(next_val(args, &mut idx, "--external")?.to_owned());
            }
            "--limit" => cfg.limit = Some(parse_num(args, &mut idx, "--limit")?),
            "--chunk-size" => cfg.chunk_size = parse_num(args, &mut idx, "--chunk-size")?,
            "--json" => cfg.json_out = Some(next_val(args, &mut idx, "--json")?.to_owned()),
            "--markdown" => {
                cfg.markdown_out = Some(next_val(args, &mut idx, "--markdown")?.to_owned());
            }
            "--help" | "-h" => {
                return Err(
                    "usage: gap_finder [--external PATH.jsonl] [--tier 1|2|3|4|all] [--topic NAME] [--per-topic N] [--seed U64] [--seed-to U64] [--limit N] [--chunk-size N] [--timeout SEC] [--max-examples N] [--json PATH] [--markdown PATH]"
                        .to_owned(),
                );
            }
            other => return Err(format!("unknown argument '{other}'")),
        }
        idx += 1;
    }
    if cfg.external_path.is_some() && cfg.chunk_size == 0 {
        cfg.chunk_size = 250;
    }
    Ok(cfg)
}

fn collect_cases(cfg: &CliArgs) -> Result<Vec<math_oracle::gap_gen::GeneratedGapCase>, String> {
    if let Some(path) = &cfg.external_path {
        return load_external_jsonl(Path::new(path), cfg.tier, cfg.topic.as_deref(), cfg.limit);
    }
    let seed_end = cfg.seed_to.unwrap_or(cfg.seed).max(cfg.seed);
    let mut cases = Vec::new();
    for seed in cfg.seed..=seed_end {
        let mut batch = generate_cases(seed, cfg.tier, cfg.topic.as_deref(), cfg.per_topic);
        if seed_end > cfg.seed {
            for item in &mut batch {
                item.id = format!("s{seed}_{}", item.id);
            }
        }
        cases.extend(batch);
    }
    if let Some(cap) = cfg.limit {
        cases.truncate(cap);
    }
    Ok(cases)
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
    let cases = match collect_cases(&cfg) {
        Ok(cases) => cases,
        Err(msg) => {
            eprintln!("error: {msg}");
            return ExitCode::from(2);
        }
    };
    if cases.is_empty() {
        eprintln!("no cases matched the requested filters");
        return ExitCode::from(2);
    }
    let report = match run_gap_batch_chunked(&cases, cfg.timeout_sec, cfg.chunk_size) {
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
