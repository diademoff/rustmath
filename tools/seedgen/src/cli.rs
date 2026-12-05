//! Zero-dependency CLI argument parser and usage text for `seedgen`.

use math_steps::Locale;
use seedgen::{MAX_BATCH_SIZE, Tier, Topic};

#[derive(Debug)]
pub enum Mode {
    Single(u64),
    Random {
        tier: Option<Tier>,
        min: Option<u64>,
        max: Option<u64>,
    },
    Range {
        start: u64,
        end: u64,
        step: u64,
    },
    Sweep(usize),
    TopicFocused {
        topic: Topic,
        seed: u64,
    },
    Help,
}

#[derive(Debug)]
pub struct CliConfig {
    pub mode: Mode,
    pub locale: Locale,
    pub all_methods: bool,
    pub only_gen: bool,
    pub summary: bool,
    pub only_interesting: bool,
    pub json: bool,
}

#[derive(Default)]
struct RawArgs {
    positional: Option<u64>,
    random: bool,
    tier: Option<Tier>,
    min: Option<u64>,
    max: Option<u64>,
    range: Option<(u64, u64)>,
    step: u64,
    sweep: Option<usize>,
    topic: Option<Topic>,
    topic_seed: Option<u64>,
    locale: Option<Locale>,
    all_methods: bool,
    only_gen: bool,
    summary: bool,
    only_interesting: bool,
    json: bool,
    help: bool,
}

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
        json: raw.json,
    })
}

fn consume_arg(args: &[String], i: usize, raw: &mut RawArgs) -> Result<usize, String> {
    let arg = args[i].as_str();
    match arg {
        "-h" | "--help" => {
            raw.help = true;
            Ok(i + 1)
        }
        "--random" => {
            raw.random = true;
            Ok(i + 1)
        }
        "--all-methods" => {
            raw.all_methods = true;
            Ok(i + 1)
        }
        "--only-gen" => {
            raw.only_gen = true;
            Ok(i + 1)
        }
        "--summary" => {
            raw.summary = true;
            Ok(i + 1)
        }
        "--only-interesting" => {
            raw.only_interesting = true;
            Ok(i + 1)
        }
        "--json" => {
            raw.json = true;
            Ok(i + 1)
        }
        "--lang" | "--tier" | "--min" | "--max" | "--range" | "--step" | "--sweep" | "--topic"
        | "--seed" => consume_valued_flag(args, i, arg, raw),
        s if s.starts_with('-') => Err(format!("unknown flag '{s}'")),
        s => {
            if raw.positional.is_some() {
                return Err(format!("unexpected extra argument '{s}'"));
            }
            raw.positional = Some(parse_u64(s, "SEED")?);
            Ok(i + 1)
        }
    }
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
        "--range" => raw.range = Some(parse_range(val)?),
        "--step" => {
            let step = parse_u64(val, "--step")?;
            if step == 0 {
                return Err("--step must be >= 1".to_owned());
            }
            raw.step = step;
        }
        "--sweep" => {
            let n = parse_u64(val, "--sweep")? as usize;
            if !(1..=MAX_BATCH_SIZE).contains(&n) {
                return Err(format!("--sweep must be in 1..={MAX_BATCH_SIZE}"));
            }
            raw.sweep = Some(n);
        }
        "--topic" => {
            raw.topic =
                Some(Topic::from_name(val).ok_or_else(|| format!("unknown topic '{val}'"))?);
        }
        "--seed" => raw.topic_seed = Some(parse_u64(val, "--seed")?),
        _ => return Err(format!("unknown flag '{flag}'")),
    }
    Ok(i + 2)
}

fn resolve_mode(raw: &RawArgs) -> Result<Mode, String> {
    let mode_count = usize::from(raw.topic.is_some())
        + usize::from(raw.range.is_some())
        + usize::from(raw.sweep.is_some())
        + usize::from(raw.random)
        + usize::from(raw.positional.is_some() && raw.topic.is_none());
    if mode_count > 1 {
        return Err(
            "specify only one of <SEED>, --random, --range, --sweep, or --topic".to_owned(),
        );
    }
    if let Some(topic) = raw.topic {
        let seed = raw.topic_seed.or(raw.positional).unwrap_or(0);
        return Ok(Mode::TopicFocused { topic, seed });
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
        });
    }
    if let Some(seed) = raw.positional.or(raw.topic_seed) {
        return Ok(Mode::Single(seed));
    }
    Err("expected <SEED>, --random, --range A..B, --sweep N, or --topic <name>".to_owned())
}

fn validate_flags(raw: &RawArgs, mode: &Mode) -> Result<(), String> {
    if !matches!(mode, Mode::Random { .. })
        && (raw.tier.is_some() || raw.min.is_some() || raw.max.is_some())
    {
        return Err("--tier, --min, and --max are only valid with --random".to_owned());
    }
    if raw.only_gen && raw.only_interesting {
        return Err(
            "--only-interesting requires solving (cannot be combined with --only-gen)".to_owned(),
        );
    }
    Ok(())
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

fn default_help() -> CliConfig {
    CliConfig {
        mode: Mode::Help,
        locale: Locale::Ru,
        all_methods: false,
        only_gen: false,
        summary: false,
        only_interesting: false,
        json: false,
    }
}

pub fn print_help() {
    println!(
        "seedgen — deterministic logarithmic (0..=i32::MAX) difficulty-ladder QA tool\n\n\
USAGE:\n\
  seedgen <SEED> [OPTIONS]\n\
  seedgen --random [--tier T0..T8] [--min N] [--max M] [OPTIONS]\n\
  seedgen --range A..B [--step K] [OPTIONS]   (max {MAX_BATCH_SIZE} seeds)\n\
  seedgen --sweep N [OPTIONS]                 (N in 1..={MAX_BATCH_SIZE})\n\
  seedgen --topic <NAME> [--seed N] [OPTIONS]\n\n\
OPTIONS:\n\
  --lang ru|en         Step language (default: ru)\n\
  --all-methods        Render every verified alternative method\n\
  --only-gen           Print generated protocol and metadata without solving\n\
  --summary            Compact tabular output\n\
  --only-interesting   Keep only verify failures, unsupported, numeric, <=1 step, or slow cases\n\
  --json               Emit structured JSON (object for single seed, array for range/sweep)\n\
  -h, --help           Show this help\n\n\
EXIT CODES:\n\
  0  All inspected seeds parsed, verified, and rendered cleanly\n\
  1  At least one seed hit parse_error, verify_failed, or render_error\n\
  2  Invalid CLI arguments\n\n\
TIERS (digit count = tier):\n\
  T0: 0..99              M1 arithmetic & fractions\n\
  T1: 100..999           M1 linear equations\n\
  T2: 1_000..9_999       M1 quadratics\n\
  T3: 10_000..99_999     M2 polynomials & algebra equations\n\
  T4: 100_000..999_999   M2 inequalities, parametric & systems\n\
  T5: 1M..9_999_999      M3 trig, derivatives & limits\n\
  T6: 10M..99_999_999    M3 integrals & area under curves\n\
  T7: 100M..999_999_999  M4 placeholder (reserved)\n\
  T8: 1B..i32::MAX (u64) Stress compositions\n\n\
TOPICS: {}",
        Topic::active_slugs().join(", ")
    );
}
