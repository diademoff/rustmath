//! Deterministic JSON rendering for `StepDetail` and nested substeps.

use math_core::ast::{CaseItem, Endpoint, Step, StepDetail, StepReport};
use serde_json::{Value, json};

use crate::json_out::{
    answer_json, confidence_name, constraint_json, domain_json, expr_json, method_name,
};

pub fn step_kind_name(kind: math_core::ast::StepKind) -> &'static str {
    match kind {
        math_core::ast::StepKind::Transform => "transform",
        math_core::ast::StepKind::Conclusion => "conclusion",
        _ => "unknown",
    }
}

pub fn detail_json(detail: &StepDetail, parent_ok: bool) -> Value {
    match detail {
        StepDetail::Calculations(lines) => json!({
            "kind": "calculations",
            "lines": lines.iter().map(calc_line_json).collect::<Vec<_>>(),
        }),
        StepDetail::DomainGuards(items) => json!({
            "kind": "domain_guards",
            "items": items.iter().map(|item| json!({
                "constraint": constraint_json(&item.constraint),
                "simplified": item.simplified.iter().map(expr_json).collect::<Vec<_>>(),
            })).collect::<Vec<_>>(),
        }),
        StepDetail::SubProof(proof) => subproof_json(proof, parent_ok),
        StepDetail::CaseSplit {
            kind,
            connector,
            items,
        } => json!({
            "kind": "case_split",
            "split_kind": format!("{kind:?}"),
            "connector": format!("{connector:?}"),
            "items": items.iter().map(|item| case_item_json(item, parent_ok)).collect::<Vec<_>>(),
        }),
        StepDetail::RootChecks(items) => json!({
            "kind": "root_checks",
            "items": items.iter().map(|item| json!({
                "candidate": expr_json(&item.candidate),
                "lhs_eval": item.lhs_eval.as_ref().map(expr_json),
                "rhs_eval": item.rhs_eval.as_ref().map(expr_json),
                "violated_guard": item.violated_guard.as_ref().map(constraint_json),
                "verdict": format!("{:?}", item.verdict),
            })).collect::<Vec<_>>(),
        }),
        StepDetail::SignChart {
            var,
            points,
            intervals,
        } => json!({
            "kind": "sign_chart",
            "var": var.as_str(),
            "points": points.iter().map(|point| json!({
                "value": expr_json(&point.value),
                "is_pole": point.is_pole,
                "included": point.included,
                "multiplicity": point.multiplicity,
            })).collect::<Vec<_>>(),
            "intervals": intervals.iter().map(|interval| json!({
                "lower": endpoint_json(&interval.lower),
                "upper": endpoint_json(&interval.upper),
                "test_point": interval.test_point.as_ref().map(expr_json),
                "test_value": interval.test_value.as_ref().map(expr_json),
                "sign": format!("{:?}", interval.sign),
                "selected": interval.selected,
            })).collect::<Vec<_>>(),
        }),
        _ => json!({ "kind": "unknown" }),
    }
}

fn calc_line_json(line: &math_core::ast::CalcLine) -> Value {
    json!({
        "kind": format!("{:?}", line.kind),
        "lhs": line.lhs.as_ref().map(expr_json),
        "var": line.var.as_ref().map(|var| var.as_str()),
        "formula": line.formula.as_ref().map(expr_json),
        "chain": line.chain.iter().map(expr_json).collect::<Vec<_>>(),
        "confidence": confidence_name(line.confidence),
    })
}

fn subproof_json(proof: &math_core::ast::SubProof, parent_ok: bool) -> Value {
    json!({
        "kind": "subproof",
        "role": format!("{:?}", proof.role),
        "problem": proof.problem.to_string(),
        "method": method_name(proof.method),
        "target_vars": proof.target_vars.iter().map(|var| var.as_str()).collect::<Vec<_>>(),
        "domain": domain_json(&proof.domain),
        "steps": substeps_json(&proof.steps, None, parent_ok),
        "answer": answer_json(&proof.answer),
        "confidence": confidence_name(proof.confidence),
    })
}

fn case_item_json(item: &CaseItem, parent_ok: bool) -> Value {
    match item {
        CaseItem::Branch { guard, subproof } => json!({
            "kind": "branch",
            "guard": guard.as_ref().map(expr_json),
            "subproof": subproof_json(subproof, parent_ok),
        }),
        CaseItem::Group { guard, children } => json!({
            "kind": "group",
            "guard": { "op": guard.op().as_str(), "lhs": expr_json(guard.lhs()) },
            "children": children.iter().map(|child| case_item_json(child, parent_ok)).collect::<Vec<_>>(),
        }),
        CaseItem::ConditionalLeaf { branch_index } => json!({
            "kind": "conditional_leaf",
            "branch_index": branch_index,
        }),
        _ => json!({ "kind": "unknown" }),
    }
}

pub fn substeps_json(
    steps: &[Step],
    sub_reports: Option<&[StepReport]>,
    fallback_ok: bool,
) -> Value {
    Value::Array(
        steps
            .iter()
            .enumerate()
            .map(|(index, step)| {
                let report = sub_reports.and_then(|list| list.get(index));
                crate::json_out::step_json_with_report(index, step, report, fallback_ok)
            })
            .collect(),
    )
}

fn endpoint_json(endpoint: &Endpoint) -> Value {
    match endpoint {
        Endpoint::Finite(expr) => json!({ "kind": "finite", "value": expr_json(expr) }),
        Endpoint::NegInf => json!({ "kind": "neg_inf" }),
        Endpoint::PosInf => json!({ "kind": "pos_inf" }),
        _ => json!({ "kind": "unknown" }),
    }
}
