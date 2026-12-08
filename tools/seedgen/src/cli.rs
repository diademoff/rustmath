//! Zero-dependency CLI argument parser for `seedgen`.

use math_steps::Locale;
use seedgen::{MAX_BATCH_SIZE, Tag, Tier, Topic};

pub use crate::cli_types::{CliConfig, Mode, print_help};
use crate::cli_types::{RawArgs, default_help};
use crate::cli_validate::validate_flags;

pub fn parse_args(args: &[String]) -> Result<CliConfig, String> {
    if args.is_empty() {
        return Ok(default_help());
    }
    let mut raw = RawArgs {
        step: 1,
        ..RawArgs::default()
    };
    let mut i = 0;
    while i < args.len() {
        i = consume_arg(args, i, &mut raw)?;
    }
    if raw.help {
        return Ok(default_help());
    }
    let mode = resolve_mode(&raw)?;
    validate_flags(&raw, &mode)?;
    Ok(CliConfig {
        mode,
        locale: raw.locale.unwrap_or(Locale::Ru),
        all_methods: raw.all_methods,
        only_gen: raw.only_gen,
        summary: raw.summary,
        only_interesting: raw.only_interesting,
        shrink: raw.shrink,
        json: raw.json,
    })
}

fn consume_arg(args: &[String], i: usize, raw: &mut RawArgs) -> Result<usize, String> {
    let arg = args[i].as_str();
    match arg {
        "-h" | "--help" => raw.help = true,
        "--random" => raw.random = true,
        "--list-families" => raw.list_families = true,
        "--coverage" => raw.coverage = true,
        "--strict" => raw.strict = true,
        "--export-corpus" => raw.export_corpus = true,
        "--matrix" => raw.matrix = true,
        "--markdown" => raw.markdown = true,
        "--check-docs" => raw.check_docs = true,
        "--all-methods" => raw.all_methods = true,
        "--only-gen" => raw.only_gen = true,
        "--summary" => raw.summary = true,
        "--only-interesting" => raw.only_interesting = true,
        "--shrink" => raw.shrink = true,
        "--json" => raw.json = true,
        "--lang" | "--tier" | "--min" | "--max" | "--count" | "--rng-seed" | "--range"
        | "--step" | "--sweep" | "--topic" | "--family" | "--tag" | "--seed" | "--scale"
        | "--var" | "--samples" | "--per-family" | "--diversity" | "--eval-corpus" | "--stage" => {
            return consume_valued_flag(args, i, arg, raw);
        }
        s if s.starts_with('-') => return Err(format!("unknown flag '{s}'")),
        s => {
            if raw.positional.is_some() {
                return Err(format!("unexpected extra argument '{s}'"));
            }
            raw.positional = Some(parse_u64(s, "SEED")?);
        }
    }
    Ok(i + 1)
}

fn consume_valued_flag(
    args: &[String],
    i: usize,
    flag: &str,
    raw: &mut RawArgs,
) -> Result<usize, String> {
    let val = next_val(args, i, flag)?;
    match flag {
        "--lang" => raw.locale = Some(parse_locale(val)?),
        "--tier" => {
            raw.tier = Some(Tier::from_name(val).ok_or_else(|| format!("unknown tier '{val}'"))?);
        }
        "--min" => raw.min = Some(parse_u64(val, "--min")?),
        "--max" => raw.max = Some(parse_u64(val, "--max")?),
        "--count" => raw.count = Some(parse_bounded(val, "--count", 1, MAX_BATCH_SIZE)?),
        "--rng-seed" => raw.rng_seed = Some(parse_u64(val, "--rng-seed")?),
        "--range" => raw.range = Some(parse_range(val)?),
        "--step" => {
            let step = parse_u64(val, "--step")?;
            if step == 0 {
                return Err("--step must be >= 1".to_owned());
            }
            raw.step = step;
        }
        "--sweep" => raw.sweep = Some(parse_bounded(val, "--sweep", 1, MAX_BATCH_SIZE)?),
        "--topic" => {
            raw.topic =
                Some(Topic::from_name(val).ok_or_else(|| format!("unknown topic '{val}'"))?);
        }
        "--family" => raw.family = Some(val.to_owned()),
        "--tag" => {
            raw.tag = Some(Tag::from_name(val).ok_or_else(|| format!("unknown tag '{val}'"))?);
        }
        "--seed" => raw.seed = Some(parse_u64(val, "--seed")?),
        "--scale" => raw.scale = Some(parse_bounded(val, "--scale", 0, 10_000)? as u32),
        "--var" => raw.var = Some(val.to_owned()),
        "--samples" | "--per-family" => raw.samples = Some(parse_bounded(val, flag, 1, 200)?),
        "--diversity" => raw.diversity = Some(parse_bounded(val, "--diversity", 1, 1_000)?),
        "--eval-corpus" => raw.eval_corpus = Some(val.to_owned()),
        "--stage" => raw.stage = Some(val.to_owned()),
        _ => return Err(format!("unknown flag '{flag}'")),
    }
    Ok(i + 2)
}

fn resolve_mode(raw: &RawArgs) -> Result<Mode, String> {
    if raw.matrix {
        return Ok(Mode::Matrix {
            markdown: raw.markdown,
            check_docs: raw.check_docs,
            stage: raw.stage.clone(),
        });
    }
    if let Some(path) = &raw.eval_corpus {
        return Ok(Mode::EvalCorpus { path: path.clone() });
    }
    if raw.list_families {
        return Ok(Mode::ListFamilies {
            tier: raw.tier,
            topic: raw.topic,
            tag: raw.tag,
        });
    }
    if raw.coverage {
        return Ok(Mode::Coverage {
            samples: raw.samples.unwrap_or(16),
            diversity: raw.diversity.unwrap_or(50),
            strict: raw.strict,
        });
    }
    if raw.export_corpus {
        return Ok(Mode::ExportCorpus {
            samples: raw.samples.unwrap_or(3),
            seed_offset: raw.seed.unwrap_or(0),
            tier: raw.tier,
            topic: raw.topic,
            family: raw.family.clone(),
        });
    }
    resolve_generation_mode(raw)
}

fn resolve_generation_mode(raw: &RawArgs) -> Result<Mode, String> {
    let focused = raw.family.is_some() || raw.tag.is_some() || raw.topic.is_some();
    let mode_count = usize::from(raw.family.is_some())
        + usize::from(raw.tag.is_some())
        + usize::from(raw.topic.is_some())
        + usize::from(raw.range.is_some())
        + usize::from(raw.sweep.is_some())
        + usize::from(raw.random)
        + usize::from(raw.positional.is_some() && !focused);
    if mode_count > 1 {
        return Err(
            "specify only one of <SEED>, --family, --tag, --topic, --random, --range, or --sweep"
                .to_owned(),
        );
    }
    if let Some(mode) = resolve_focused_mode(raw) {
        return Ok(mode);
    }
    if let Some((start, end)) = raw.range {
        let count = (end - start) / raw.step + 1;
        if count > MAX_BATCH_SIZE as u64 {
            return Err(format!(
                "--range selects {count} seeds (max {MAX_BATCH_SIZE}); increase --step"
            ));
        }
        return Ok(Mode::Range {
            start,
            end,
            step: raw.step,
        });
    }
    if let Some(count) = raw.sweep {
        return Ok(Mode::Sweep(count));
    }
    if raw.random {
        return Ok(Mode::Random {
            tier: raw.tier,
            min: raw.min,
            max: raw.max,
            count: raw.count.unwrap_or(1),
            rng_seed: raw.rng_seed,
        });
    }
    raw.positional
        .or(raw.seed)
        .map(|seed| Mode::Single {
            seed,
            var: raw.var.clone(),
        })
        .ok_or_else(|| {
            "expected <SEED>, --family, --tag, --topic, --random, --range, --sweep, --list-families, --coverage, or --export-corpus".to_owned()
        })
}

fn resolve_focused_mode(raw: &RawArgs) -> Option<Mode> {
    let seed = raw.seed.or(raw.positional).unwrap_or(0);
    if let Some(id) = &raw.family {
        return Some(Mode::Family {
            id: id.clone(),
            seed,
            scale: raw.scale,
            var: raw.var.clone(),
        });
    }
    if let Some(tag) = raw.tag {
        return Some(Mode::Tag {
            tag,
            seed,
            var: raw.var.clone(),
        });
    }
    raw.topic.map(|topic| Mode::TopicFocused {
        topic,
        seed,
        var: raw.var.clone(),
    })
}

fn next_val<'a>(args: &'a [String], i: usize, flag: &str) -> Result<&'a str, String> {
    args.get(i + 1)
        .map(String::as_str)
        .ok_or_else(|| format!("missing value for {flag}"))
}

fn parse_u64(text: &str, label: &str) -> Result<u64, String> {
    text.replace('_', "")
        .parse::<u64>()
        .map_err(|_| format!("invalid integer for {label}: '{text}'"))
}

fn parse_bounded(text: &str, label: &str, lo: usize, hi: usize) -> Result<usize, String> {
    let val = parse_u64(text, label)? as usize;
    if !(lo..=hi).contains(&val) {
        return Err(format!("{label} must be in {lo}..={hi}"));
    }
    Ok(val)
}

fn parse_locale(text: &str) -> Result<Locale, String> {
    match text.to_ascii_lowercase().as_str() {
        "ru" => Ok(Locale::Ru),
        "en" => Ok(Locale::En),
        _ => Err(format!(
            "unsupported --lang '{text}' (expected 'ru' or 'en')"
        )),
    }
}

fn parse_range(text: &str) -> Result<(u64, u64), String> {
    let (lo_s, hi_s) = text
        .split_once("..")
        .ok_or_else(|| format!("invalid --range '{text}' (expected A..B)"))?;
    let lo = parse_u64(lo_s, "--range start")?;
    let hi = parse_u64(hi_s.trim_start_matches('='), "--range end")?;
    if lo > hi {
        return Err(format!("--range start ({lo}) must be <= end ({hi})"));
    }
    Ok((lo, hi))
}
