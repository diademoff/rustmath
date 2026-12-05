//! Human-readable RU/EN step card, family catalog, and compact summary table formatters.

use std::fmt::Write as _;

use math_steps::Locale;

use crate::inspect::{AlternativeJson, InspectionReport, StepJson};
use crate::registry::FamilySpec;
use crate::types::{GeneratedProblem, ProblemOpts};

/// Formats `--only-gen` metadata with immutable `(family_id, local_seed, scale_bps)` triple.
#[must_use]
pub fn format_only_gen(problem: &GeneratedProblem) -> String {
    let mut out = String::new();
    let seed_lbl = problem
        .seed
        .map_or_else(|| "-".to_owned(), |s| s.to_string());
    let _ = writeln!(
        out,
        "Seed: {seed_lbl}  |  Tier: {}  |  Difficulty: {}/100  |  Topic: {}",
        problem.tier.code(),
        problem.difficulty_score,
        problem.topic.slug()
    );
    let _ = writeln!(
        out,
        "Replay: --family {} --seed {} --scale {}{}",
        problem.family_id,
        problem.local_seed,
        problem.scale_bps,
        problem
            .var
            .map_or_else(String::new, |v| format!(" --var {v}"))
    );
    if !problem.protocol.is_empty() {
        let _ = writeln!(
            out,
            "Input: {}  [expected: {}]",
            problem.protocol, problem.expected
        );
    }
    if !problem.opts.is_default() {
        let _ = writeln!(out, "Opts:  {}", format_opts(&problem.opts));
    }
    if let Some(note) = problem.notes {
        let _ = writeln!(out, "Note:  {note}");
    }
    out
}

/// Formats a full localized RU/EN step inspection card.
#[must_use]
pub fn format_card(report: &InspectionReport, locale: Locale, all_methods: bool) -> String {
    let ru = locale == Locale::Ru;
    let mut out = format_only_gen(&report.problem);
    if report.status != "ok" && report.status != "verify_failed" && report.status != "oracle_failed"
    {
        if let Some(msg) = &report.error_localized {
            let _ = writeln!(out, "{}: {msg}", if ru { "Статус" } else { "Status" });
        }
        if let Some(raw) = &report.error_raw {
            let _ = writeln!(out, "Detail: {raw}");
        }
        return out;
    }
    let oracle_txt = if report.oracle_passed { "OK" } else { "FAIL" };
    let _ = writeln!(
        out,
        "{}: {}  |  {}: {}  |  Verifier: {}  |  Oracle: {}  |  nodes={} steps={} rules={} ({}us)",
        if ru { "Метод" } else { "Method" },
        report.method_label.as_deref().unwrap_or("-"),
        if ru { "Проверка" } else { "Confidence" },
        report.confidence_label.as_deref().unwrap_or("-"),
        if report.verify_passed { "OK" } else { "FAIL" },
        oracle_txt,
        report.complexity.expr_nodes,
        report.complexity.step_count,
        report.complexity.distinct_rules,
        report.elapsed_us
    );
    if let Some(m) = &report.oracle_mismatch {
        let _ = writeln!(out, "Oracle mismatch [{:?}]: {}", m.code, m.detail);
    }
    write_steps(&mut out, &report.steps, ru);
    if let Some(ans) = &report.answer {
        let _ = writeln!(out, "{}: {ans}", if ru { "Ответ" } else { "Answer" });
    }
    if let Some(dom) = &report.domain {
        let _ = writeln!(out, "{}: {dom}", if ru { "ОДЗ" } else { "Domain" });
    }
    write_alternatives(&mut out, &report.alternatives, ru, all_methods);
    out
}

fn write_steps(out: &mut String, steps: &[StepJson], ru: bool) {
    let heading = if ru {
        "Шаги решения"
    } else {
        "Solution steps"
    };
    let _ = writeln!(out, "--- {heading} ---");
    for step in steps {
        let badge = if step.confidence == "numeric" {
            format!(" [{}]", step.confidence_label)
        } else {
            String::new()
        };
        let _ = writeln!(
            out,
            "  {}. [{}] {}{}",
            step.index + 1,
            step.rule_id,
            step.text,
            badge
        );
        let _ = writeln!(out, "     {}  =>  {}", step.before, step.after);
    }
}

fn write_alternatives(out: &mut String, alts: &[AlternativeJson], ru: bool, all_methods: bool) {
    if alts.is_empty() {
        return;
    }
    if !all_methods {
        let hint = if ru {
            format!(
                "Альтернативных методов: {} (добавьте --all-methods)",
                alts.len()
            )
        } else {
            format!("Alternative methods: {} (pass --all-methods)", alts.len())
        };
        let _ = writeln!(out, "{hint}");
        return;
    }
    for (idx, alt) in alts.iter().enumerate() {
        let label = if ru {
            "Альтернативный метод"
        } else {
            "Alternative method"
        };
        let _ = writeln!(out, "=== {label} #{}: {} ===", idx + 1, alt.method_label);
        write_steps(out, &alt.steps, ru);
        let _ = writeln!(
            out,
            "{}: {}",
            if ru { "Ответ" } else { "Answer" },
            alt.answer
        );
    }
}

/// Formats one compact tabular row for `--summary`.
#[must_use]
pub fn format_summary_row(report: &InspectionReport) -> String {
    let flags = if report.interesting_flags.is_empty() {
        "-".to_owned()
    } else {
        report.interesting_flags.join(",")
    };
    let seed_col = report.problem.seed.map_or_else(
        || format!("L{}", report.problem.local_seed),
        |s| s.to_string(),
    );
    let base_input = if report.problem.protocol.is_empty() {
        "(m4-pending)".to_owned()
    } else if report.problem.opts.is_default() {
        report.problem.protocol.clone()
    } else {
        format!(
            "{} [{}]",
            report.problem.protocol,
            format_opts(&report.problem.opts)
        )
    };
    format!(
        "{:>10} | {} | {:>3} | {:<24} | {:<13} | {:<3} | {:>2} | {:>6}us | {} | {}",
        seed_col,
        report.problem.tier.code(),
        report.problem.difficulty_score,
        report.problem.family_id,
        report.status,
        if report.oracle_passed { "OK" } else { "ERR" },
        report.step_count,
        report.elapsed_us,
        base_input,
        flags
    )
}

/// Header line paired with [`format_summary_row`].
#[must_use]
pub fn summary_header() -> &'static str {
    "      SEED | TR | DIF | FAMILY                   | STATUS        | ORC | ST |     TIME | INPUT | FLAGS"
}

/// Formats `--list-families` tabular listing.
#[must_use]
pub fn format_family_list(families: &[&'static FamilySpec]) -> String {
    let mut out =
        String::from("TIER | WT | FAMILY                   | TOPIC             | VARS  | TAGS\n");
    for f in families {
        let vars = if f.allowed_vars.is_empty() {
            "-".to_owned()
        } else {
            f.allowed_vars.join(",")
        };
        let tags = if f.tags.is_empty() {
            "-".to_owned()
        } else {
            f.tags
                .iter()
                .map(|t| t.as_str())
                .collect::<Vec<_>>()
                .join(",")
        };
        let _ = writeln!(
            out,
            "{:<4} | {:>2} | {:<24} | {:<17} | {:<5} | {tags}",
            f.tier.code(),
            f.difficulty_weight,
            f.id,
            f.topic.slug(),
            vars
        );
    }
    out
}

fn format_opts(opts: &ProblemOpts) -> String {
    let mut parts = Vec::new();
    if let Some(v) = &opts.target_var {
        parts.push(format!("var={v}"));
    }
    if let Some(vs) = &opts.system_vars {
        parts.push(format!("vars={}", vs.join(",")));
    }
    if opts.area_mode {
        parts.push("area=true".to_owned());
    }
    if let Some(order) = opts.deriv_order {
        parts.push(format!("deriv_order={order}"));
    }
    parts.join(" ")
}
