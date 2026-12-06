//! CLI flag validation for `seedgen`.

use seedgen::eval_schema::StageVersion;

use crate::cli_types::{Mode, RawArgs};

pub(crate) fn validate_flags(raw: &RawArgs, mode: &Mode) -> Result<(), String> {
    let matrix = matches!(mode, Mode::Matrix { .. });
    let eval = matches!(mode, Mode::EvalCorpus { .. });
    if raw.matrix && raw.eval_corpus.is_some() {
        return Err("--matrix and --eval-corpus are mutually exclusive".to_owned());
    }
    if !matrix && (raw.markdown || raw.check_docs || raw.stage.is_some()) {
        return Err("--markdown, --check-docs and --stage require --matrix".to_owned());
    }
    if (matrix || eval) && has_generation_flags(raw) {
        return Err("--matrix/--eval-corpus cannot be combined with generation flags".to_owned());
    }
    if let Some(stage) = &raw.stage {
        StageVersion::parse(stage)?;
    }
    let allows_tier = matches!(
        mode,
        Mode::Random { .. } | Mode::ListFamilies { .. } | Mode::ExportCorpus { .. }
    );
    if !allows_tier && raw.tier.is_some() {
        return Err(
            "--tier is only valid with --random, --list-families, or --export-corpus".to_owned(),
        );
    }
    if !matches!(mode, Mode::Random { .. })
        && (raw.min.is_some() || raw.max.is_some() || raw.count.is_some() || raw.rng_seed.is_some())
    {
        return Err(
            "--min, --max, --count, and --rng-seed are only valid with --random".to_owned(),
        );
    }
    if raw.only_gen && raw.only_interesting {
        return Err("--only-interesting cannot be combined with --only-gen".to_owned());
    }
    if raw.shrink && !matches!(mode, Mode::Single { .. } | Mode::Family { .. }) {
        return Err("--shrink is only valid with <SEED> or --family <ID>".to_owned());
    }
    if raw.strict && !matches!(mode, Mode::Coverage { .. }) {
        return Err("--strict is only valid with --coverage".to_owned());
    }
    Ok(())
}

fn has_generation_flags(raw: &RawArgs) -> bool {
    raw.positional.is_some()
        || raw.random
        || raw.min.is_some()
        || raw.max.is_some()
        || raw.count.is_some()
        || raw.rng_seed.is_some()
        || raw.range.is_some()
        || raw.step != 1
        || raw.sweep.is_some()
        || raw.topic.is_some()
        || raw.family.is_some()
        || raw.tag.is_some()
        || raw.seed.is_some()
        || raw.scale.is_some()
        || raw.var.is_some()
        || raw.list_families
        || raw.coverage
        || raw.samples.is_some()
        || raw.diversity.is_some()
        || raw.strict
        || raw.export_corpus
        || raw.shrink
        || raw.only_gen
        || raw.only_interesting
        || raw.all_methods
}
