//! Detail-card formatting for golden walkthroughs.

use math_core::display_ast::{DisplayNode, EndpointDto, IntervalItemDto};
use math_steps::{
    CalcLineCard, CaseItemCard, ConditionalBranchCard, CriticalPointCard, DomainGuardItemCard,
    RootCheckItemCard, SignChartCard, SignIntervalCard, SignValueCard, StepDetailCard,
    SubProofCard,
};

use super::{join, math_text, spans, step_card};

pub(super) fn card(out: &mut String, detail: &StepDetailCard) {
    match detail {
        StepDetailCard::Calculations { lines } => {
            for line in lines {
                out.push_str(&format!("  calc: {}\n", calc(line)));
            }
        }
        StepDetailCard::DomainGuards { items } => {
            for item in items {
                out.push_str(&format!("  guard: {}\n", guard(item)));
            }
        }
        StepDetailCard::RootChecks { checks } => {
            for check in checks {
                out.push_str(&format!("  check: {}\n", check_line(check)));
            }
        }
        StepDetailCard::SignChart { chart } => out.push_str(&format!(
            "  sign_chart({}): points=[{}], intervals=[{}]\n",
            chart.var,
            points(chart),
            intervals(chart)
        )),
        StepDetailCard::SubProof { proof } => proof_block(out, "subproof", proof, "  "),
        StepDetailCard::CaseSplit { items, .. } => {
            out.push_str("  case split:\n");
            for item in items {
                case_item(out, item, "    ");
            }
        }
    }
}

fn calc(line: &CalcLineCard) -> String {
    let lhs = line.lhs.as_ref().map(math_text).unwrap_or_default();
    let chain = join(&line.chain, " = ");
    let formula = line.formula.as_ref().map(math_text);
    if chain.is_empty() {
        return match formula {
            Some(formula) if lhs.is_empty() => formula,
            Some(formula) => format!("{lhs} = {formula}"),
            None => lhs,
        };
    }
    match formula {
        Some(formula) if lhs.is_empty() => format!("{formula} = {chain}"),
        Some(formula) => format!("{lhs} = {formula} = {chain}"),
        None if lhs.is_empty() => chain,
        None => format!("{lhs} = {chain}"),
    }
}

fn guard(item: &DomainGuardItemCard) -> String {
    let simplified = join(&item.simplified, ", ");
    let constraint = math_text(&item.constraint);
    if simplified.is_empty() {
        constraint
    } else {
        format!("{constraint} [{simplified}]")
    }
}

fn check_line(check: &RootCheckItemCard) -> String {
    let extras = [
        check
            .lhs_eval
            .as_ref()
            .map(|n| format!("lhs={}", math_text(n))),
        check
            .rhs_eval
            .as_ref()
            .map(|n| format!("rhs={}", math_text(n))),
        check
            .violated_guard
            .as_ref()
            .map(|n| format!("violated={}", math_text(n))),
    ]
    .into_iter()
    .flatten()
    .collect::<Vec<_>>()
    .join(" / ");
    let suffix = if extras.is_empty() {
        String::new()
    } else {
        format!(" [{extras}]")
    };
    format!(
        "{} -> {:?}{suffix}",
        math_text(&check.candidate),
        check.verdict
    )
}

fn points(chart: &SignChartCard) -> String {
    chart
        .points
        .iter()
        .map(point)
        .collect::<Vec<_>>()
        .join(", ")
}

fn point(point: &CriticalPointCard) -> String {
    let kind = if point.is_pole { "pole" } else { "root" };
    let included = if point.included {
        "included"
    } else {
        "excluded"
    };
    format!(
        "{} ({kind}, mult {}, {included})",
        math_text(&point.value),
        point.multiplicity
    )
}

fn intervals(chart: &SignChartCard) -> String {
    chart
        .intervals
        .iter()
        .map(interval)
        .collect::<Vec<_>>()
        .join(", ")
}

fn interval(interval: &SignIntervalCard) -> String {
    let test = interval
        .test_point
        .as_ref()
        .map(|point| format!(" test={}", math_text(point)))
        .unwrap_or_default();
    let selected = if interval.selected { " selected" } else { "" };
    format!(
        "({}, {}) {}{selected}{test}",
        endpoint(&interval.lower),
        endpoint(&interval.upper),
        sign(interval.sign)
    )
}

pub(super) fn stack(rows: &[DisplayNode]) -> String {
    format!(
        "{{{}}}",
        rows.iter().map(math_text).collect::<Vec<_>>().join("; ")
    )
}

pub(super) fn interval_set(items: &[IntervalItemDto]) -> String {
    items
        .iter()
        .map(|item| format!("({}, {})", endpoint(&item.lower), endpoint(&item.upper)))
        .collect::<Vec<_>>()
        .join(" U ")
}

fn endpoint(point: &EndpointDto) -> String {
    match point {
        EndpointDto::Finite { value, inclusive } => {
            let side = if *inclusive { "in" } else { "out" };
            format!("{} ({side})", math_text(value))
        }
        EndpointDto::NegInf => "-inf".to_owned(),
        EndpointDto::PosInf => "+inf".to_owned(),
    }
}

fn sign(value: SignValueCard) -> &'static str {
    match value {
        SignValueCard::Pos => "+",
        SignValueCard::Neg => "-",
        SignValueCard::Undefined => "undefined",
    }
}

fn proof_block(out: &mut String, label: &str, proof: &SubProofCard, indent: &str) {
    out.push_str(&format!(
        "{indent}{label}: {} | {} | {}\n",
        math_text(&proof.problem_display),
        proof.method_label,
        spans(&proof.answer_spans)
    ));
    for step in &proof.steps {
        step_card(out, step, &format!("{indent}  "));
    }
}

pub(super) fn conditional(out: &mut String, branch: &ConditionalBranchCard) {
    out.push_str(&format!(
        "\nbranch: if {}\nanswer: {}\n",
        spans(&branch.condition_spans),
        spans(&branch.answer_spans)
    ));
    for step in &branch.steps {
        step_card(out, step, "");
    }
}

fn case_item(out: &mut String, item: &CaseItemCard, indent: &str) {
    match item {
        CaseItemCard::Branch {
            guard,
            subproof: proof,
        } => {
            let guard = guard
                .as_ref()
                .map(|node| format!(" when {}", math_text(node)))
                .unwrap_or_default();
            proof_block(out, &format!("branch{guard}"), proof, indent);
        }
        CaseItemCard::Group { guard, children } => {
            out.push_str(&format!("{indent}group: {}\n", spans(guard)));
            for child in children {
                case_item(out, child, &format!("{indent}  "));
            }
        }
        CaseItemCard::ConditionalLeaf { branch_index } => {
            out.push_str(&format!("{indent}conditional branch {branch_index}\n"));
        }
    }
}
