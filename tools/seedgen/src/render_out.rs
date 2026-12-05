//! Human-readable RU/EN step card and compact summary table formatters.

use std::fmt::Write as _;

use math_steps::Locale;

use crate::inspect::{AlternativeJson, InspectionReport, StepJson};
use crate::{GeneratedProblem, ProblemOpts};

/// Formats `--only-gen` metadata without invoking the solver.
#[must_use]
pub fn format_only_gen(problem: &GeneratedProblem) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "Seed: {}  |  Tier: {}  |  Difficulty: {}/100  |  Topic: {} ({})",
        problem.seed,
        problem.tier.code(),
        problem.difficulty_score,
        problem.topic.slug(),
        problem.subfamily
    );
    if !problem.protocol.is_empty() {
        let _ = writeln!(out, "Input: {}", problem.protocol);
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
    if report.status != "ok" && report.status != "verify_failed" {
        if let Some(msg) = &report.error_localized {
            let _ = writeln!(out, "{}: {msg}", if ru { "Статус" } else { "Status" });
        }
        if let Some(raw) = &report.error_raw {
            let _ = writeln!(out, "Detail: {raw}");
        }
        return out;
    }
    let _ = writeln!(
        out,
        "{}: {}  |  {}: {}  |  {}: {}  |  {}: {} ({} us)",
        if ru { "Метод" } else { "Method" },
        report.method_label.as_deref().unwrap_or("-"),
        if ru { "Проверка" } else { "Confidence" },
        report.confidence_label.as_deref().unwrap_or("-"),
        if ru {
            "Верификатор"
        } else {
            "Verifier"
        },
        if report.verify_passed { "OK" } else { "FAIL" },
        if ru { "Шагов" } else { "Steps" },
        report.step_count,
        report.elapsed_us
    );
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
        "{:>10} | {} | {:>3} | {:<17} | {:<13} | {:<7} | {:>2} | {:>6}us | {} | {}",
        report.problem.seed,
        report.problem.tier.code(),
        report.problem.difficulty_score,
        report.problem.topic.slug(),
        report.status,
        report.confidence.unwrap_or("-"),
        report.step_count,
        report.elapsed_us,
        base_input,
        flags
    )
}

/// Header line paired with [`format_summary_row`].
#[must_use]
pub fn summary_header() -> &'static str {
    "      SEED | TR | DIF | TOPIC             | STATUS        | CONF    | ST |     TIME | INPUT | FLAGS"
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
