//! CLI mode types and usage help text for `seedgen`.

use math_steps::Locale;
use seedgen::{MAX_BATCH_SIZE, Tag, Tier, Topic};

#[derive(Debug)]
pub enum Mode {
    Single {
        seed: u64,
        var: Option<String>,
    },
    Family {
        id: String,
        seed: u64,
        scale: Option<u32>,
        var: Option<String>,
    },
    Tag {
        tag: Tag,
        seed: u64,
        var: Option<String>,
    },
    TopicFocused {
        topic: Topic,
        seed: u64,
        var: Option<String>,
    },
    Random {
        tier: Option<Tier>,
        min: Option<u64>,
        max: Option<u64>,
        count: usize,
        rng_seed: Option<u64>,
    },
    Range {
        start: u64,
        end: u64,
        step: u64,
    },
    Sweep(usize),
    ListFamilies {
        tier: Option<Tier>,
        topic: Option<Topic>,
        tag: Option<Tag>,
    },
    Coverage {
        samples: usize,
        diversity: usize,
        strict: bool,
    },
    ExportCorpus {
        samples: usize,
        seed_offset: u64,
        tier: Option<Tier>,
        topic: Option<Topic>,
        family: Option<String>,
    },
    EvalCorpus {
        path: String,
    },
    Matrix {
        markdown: bool,
        check_docs: bool,
        stage: Option<String>,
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
    pub shrink: bool,
    pub json: bool,
}

#[derive(Default)]
pub(crate) struct RawArgs {
    pub(crate) positional: Option<u64>,
    pub(crate) random: bool,
    pub(crate) tier: Option<Tier>,
    pub(crate) min: Option<u64>,
    pub(crate) max: Option<u64>,
    pub(crate) count: Option<usize>,
    pub(crate) rng_seed: Option<u64>,
    pub(crate) range: Option<(u64, u64)>,
    pub(crate) step: u64,
    pub(crate) sweep: Option<usize>,
    pub(crate) topic: Option<Topic>,
    pub(crate) family: Option<String>,
    pub(crate) tag: Option<Tag>,
    pub(crate) seed: Option<u64>,
    pub(crate) scale: Option<u32>,
    pub(crate) var: Option<String>,
    pub(crate) list_families: bool,
    pub(crate) coverage: bool,
    pub(crate) samples: Option<usize>,
    pub(crate) diversity: Option<usize>,
    pub(crate) strict: bool,
    pub(crate) export_corpus: bool,
    pub(crate) eval_corpus: Option<String>,
    pub(crate) matrix: bool,
    pub(crate) markdown: bool,
    pub(crate) check_docs: bool,
    pub(crate) stage: Option<String>,
    pub(crate) locale: Option<Locale>,
    pub(crate) all_methods: bool,
    pub(crate) only_gen: bool,
    pub(crate) summary: bool,
    pub(crate) only_interesting: bool,
    pub(crate) shrink: bool,
    pub(crate) json: bool,
    pub(crate) help: bool,
}

pub fn default_help() -> CliConfig {
    CliConfig {
        mode: Mode::Help,
        locale: Locale::Ru,
        all_methods: false,
        only_gen: false,
        summary: false,
        only_interesting: false,
        shrink: false,
        json: false,
    }
}

pub fn print_help() {
    println!(
        "seedgen — deterministic logarithmic (0..=i32::MAX) difficulty-ladder QA core\n\n\
USAGE:\n\
  seedgen <SEED> [--var V] [--shrink] [OPTIONS]\n\
  seedgen --family <ID> [--seed N] [--scale 0..10000] [--var V] [--shrink] [OPTIONS]\n\
  seedgen --tag <TAG> [--seed N] [--var V] [OPTIONS]\n\
  seedgen --topic <NAME> [--seed N] [--var V] [OPTIONS]\n\
  seedgen --random [--tier T0..T8] [--min N] [--max M] [--count K] [--rng-seed N] [OPTIONS]\n\
  seedgen --range A..B [--step K] [OPTIONS]          (max {MAX_BATCH_SIZE} seeds)\n\
  seedgen --sweep N [OPTIONS]                        (N in 1..={MAX_BATCH_SIZE})\n\
  seedgen --list-families [--tier T] [--topic P] [--tag G] [--json]\n\
  seedgen --coverage [--samples K | --per-family K] [--diversity N] [--strict] [--json]\n\
  seedgen --export-corpus [--samples K] [--tier T] [--topic P] [--family ID]\n\
  seedgen --eval-corpus <PATH> [--json]\n\
  seedgen --matrix [--markdown] [--check-docs] [--stage vX.Y.Z]\n\n\
OPTIONS:\n\
  --lang ru|en         Step language (default: ru)\n\
  --all-methods        Render every verified alternative method\n\
  --only-gen           Print generated protocol and replay coordinates without solving\n\
  --summary            Compact tabular output\n\
  --only-interesting   Keep only verify/oracle failures, numeric, <=1 step, or slow cases\n\
  --per-family K       Alias for --samples K in --coverage mode\n\
  --strict             Enforce the full rule audit at any sample count (coverage gate)\n\
  --json               Emit structured JSON\n\
  -h, --help           Show this help\n\n\
EXIT CODES: 0 = pass, 1 = verify/oracle/coverage failure, 2 = invalid CLI arguments\n\
TOPICS: {}",
        Topic::active_slugs().join(", ")
    );
}
