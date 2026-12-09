#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

//! Contract tests for the frozen DTO v2 surface.

use serde::Serialize;
use serde::de::DeserializeOwned;

use math_ffi::dto_detail::{
    BranchConnectorDto, CalcLineDto, CaseItemDto, SignChartDto, StepDetailDto, SubProofDto,
};
use math_ffi::dto_display::{
    AtomKind, DisplayNode, DisplayNodeKind, EndpointDto, RelOpDto, TextSpanDto,
};
use math_ffi::{ErrorCodeDto, LocaleDto, SolveRequest, SolveResponse, ffi_solve};

const QUADRATIC: &str = "{x^2-5x+6=0}";
const FRACTION: &str = "{frac({-6},{8})}";
const SYSTEM: &str = "{system({=({2x+y},{5})},{=({x-y},{1})})}";
const DEFINITE: &str = "{integral_def({0},{2},{x^2})}";
const CONIC: &str = "{x^2+y^2-1=0}";

fn request(protocol: &str, locale: LocaleDto) -> SolveRequest {
    SolveRequest {
        protocol_input: protocol.to_owned(),
        locale,
        ..SolveRequest::default()
    }
}

fn solve(protocol: &str, locale: LocaleDto) -> SolveResponse {
    ffi_solve(&request(protocol, locale))
}

fn preview(protocol: &str) -> SolveResponse {
    let mut request = request(protocol, LocaleDto::En);
    request.preview_only = true;
    ffi_solve(&request)
}

fn assert_ok(response: &SolveResponse) {
    assert!(response.ok, "expected ok, got {:?}", response.error);
}

fn branch_steps(response: &SolveResponse) -> usize {
    response.branches.iter().map(|b| b.steps.len()).sum()
}

fn action<'a>(response: &'a SolveResponse, id: &str) -> &'a math_ffi::ActionHintDto {
    response
        .available_actions
        .iter()
        .find(|action| action.id == id)
        .expect("action hint")
}

#[test]
fn solved_details_are_populated_with_frozen_tags() {
    let response = solve(QUADRATIC, LocaleDto::En);
    assert_ok(&response);
    let mut methods = vec![("quadratic_factoring", &response.steps)];
    for alternative in &response.alternatives {
        methods.push((alternative.method_id.as_str(), &alternative.steps));
    }
    assert_eq!(
        methods.len(),
        4,
        "factoring, formula, Vieta, completing square"
    );
    assert!(
        response.substep_count > 0,
        "nested branch steps are counted"
    );
    for (method, steps) in methods {
        let details: Vec<_> = steps
            .iter()
            .filter_map(|step| step.detail.as_ref())
            .map(|detail| serde_json::to_value(detail).expect("detail json"))
            .collect();
        assert!(!details.is_empty(), "{method} has no detail");
        let tags: Vec<&str> = details
            .iter()
            .filter_map(|value| value["k"].as_str())
            .collect();
        let expected = if method == "quadratic_factoring" {
            "case_split"
        } else {
            "calculations"
        };
        assert!(tags.contains(&expected), "{method} tags: {tags:?}");
    }
    let case = response
        .steps
        .iter()
        .find_map(|step| match step.detail.as_ref() {
            Some(StepDetailDto::CaseSplit { items, .. }) => Some(items),
            _ => None,
        })
        .expect("factoring case split");
    assert!(
        case.iter()
            .any(|item| serde_json::to_value(item).expect("item json")["k"] == "branch"),
        "case split must carry branch sub-proofs"
    );
    let fraction = solve(FRACTION, LocaleDto::En);
    assert_ok(&fraction);
    let detail = fraction
        .steps
        .first()
        .and_then(|step| step.detail.as_ref())
        .expect("fraction detail");
    assert_eq!(
        serde_json::to_value(detail).expect("fraction detail json")["k"],
        "calculations"
    );
}

#[test]
fn preview_mode_is_answer_only_with_eligible_methods() {
    let response = preview(QUADRATIC);
    assert_ok(&response);
    assert!(response.is_preview);
    assert!(response.steps.is_empty());
    assert!(response.theory_cards.is_empty());
    assert!(response.structured_sections.is_empty());
    assert!(response.alternatives.is_empty());
    assert_eq!(response.answer, "2, 3");
    assert!(!response.answer_spans.is_empty());
    assert!(response.verified);
    assert_eq!(response.confidence, "proved");
    assert_eq!(response.alternative_eligible_count, 4);
    let system = preview(SYSTEM);
    assert_ok(&system);
    assert!(system.steps.is_empty());
    assert_eq!(system.alternative_eligible_count, 5);
}

#[test]
fn full_solve_reports_primary_and_branch_steps_only() {
    let response = solve(QUADRATIC, LocaleDto::En);
    assert_ok(&response);
    assert!(!response.is_preview);
    assert!(!response.theory_cards.is_empty());
    let primary = response.steps.len() + branch_steps(&response);
    assert_eq!(response.verify.step_count as usize, primary);
    assert_eq!(response.verified_step_count as usize, primary);
    let alternative = response.alternatives.first().expect("alternative");
    assert!(!alternative.steps.is_empty());
    assert!(alternative.verified_step_count >= alternative.steps.len() as u32);
    assert!(
        response
            .steps
            .iter()
            .all(|step| step.kind == "transform" || step.kind == "conclusion")
    );
    assert!(response.steps.iter().any(|step| step.kind == "conclusion"));
    for step in &response.steps {
        assert!(step.before_display.is_some(), "step {}", step.index);
        assert!(step.after_display.is_some(), "step {}", step.index);
        if step.kind == "conclusion" {
            assert!(!step.summary_spans.is_empty(), "step {}", step.index);
        }
    }
}

#[test]
fn conic_actions_are_offered_on_needs_assumption() {
    let response = solve(CONIC, LocaleDto::En);
    assert_eq!(
        response.error.as_ref().map(|error| error.code),
        Some(ErrorCodeDto::NeedsAssumption)
    );
    let hint = action(&response, "conic");
    assert_eq!(hint.label, "Classify conic");
    assert_eq!(hint.patch.analysis_mode.as_deref(), Some("conic"));
    assert!(hint.patch.clear_target_var);
    assert!(!hint.active);
    let russian = solve(CONIC, LocaleDto::Ru);
    assert_eq!(action(&russian, "conic").label, "Классифицировать конику");
}

#[test]
fn area_complex_and_function_actions_are_offered() {
    let area = solve(DEFINITE, LocaleDto::En);
    assert_ok(&area);
    let hint = action(&area, "area_mode");
    assert_eq!(hint.label, "Geometric area");
    assert_eq!(hint.patch.area_mode, Some(true));
    assert!(!hint.active);
    let complex = solve("{x^2+1=0}", LocaleDto::En);
    assert_ok(&complex);
    assert_eq!(
        action(&complex, "allow_complex").patch.allow_complex,
        Some(true)
    );
    let function = solve("{x^2-1}", LocaleDto::En);
    let ids: Vec<_> = function
        .available_actions
        .iter()
        .map(|h| h.id.as_str())
        .collect();
    assert!(ids.contains(&"function"));
    assert!(!ids.contains(&"conic"));
}

fn tagged<T>(value: &T, tag: &str)
where
    T: Serialize + DeserializeOwned + PartialEq + std::fmt::Debug,
{
    let raw = serde_json::to_string(value).expect("serialize");
    let parsed: serde_json::Value = serde_json::from_str(&raw).expect("parse");
    assert_eq!(parsed["k"], tag);
    let tag_fields = parsed
        .as_object()
        .expect("object")
        .keys()
        .filter(|key| *key == "k")
        .count();
    assert_eq!(tag_fields, 1, "exactly one tag field: {raw}");
    let decoded: T = serde_json::from_str(&raw).expect("round trip");
    assert_eq!(&decoded, value);
}

fn atom(name: &str) -> DisplayNode {
    DisplayNode::atom(AtomKind::Symbol, name)
}

fn integer(value: i64) -> DisplayNode {
    DisplayNode::atom(AtomKind::Number, value.to_string())
}

fn subproof() -> SubProofDto {
    SubProofDto {
        problem_display: atom("x^2"),
        method_id: "quadratic_formula".to_owned(),
        method_label: "Quadratic formula".to_owned(),
        steps: Vec::new(),
        answer_spans: vec![TextSpanDto::Math { display: atom("x") }],
        domain: "real numbers".to_owned(),
        domain_spans: Vec::new(),
        confidence: "proved".to_owned(),
        confidence_label: "Symbolically proved".to_owned(),
    }
}

#[test]
fn display_node_kinds_round_trip_with_tags() {
    tagged(
        &DisplayNodeKind::Rel {
            op: RelOpDto::Eq,
            left: Box::new(atom("x")),
            right: Box::new(integer(0)),
        },
        "rel",
    );
}

#[test]
fn text_and_endpoint_enums_round_trip_with_tags() {
    tagged(
        &TextSpanDto::Text {
            text: "hello".to_owned(),
        },
        "text",
    );
    tagged(&TextSpanDto::Math { display: atom("x") }, "math");
    tagged(&EndpointDto::NegInf, "neg_inf");
    tagged(&EndpointDto::PosInf, "pos_inf");
    tagged(
        &EndpointDto::Finite {
            value: integer(3),
            inclusive: true,
        },
        "finite",
    );
}

#[test]
fn step_detail_enum_round_trips_with_tags() {
    tagged(
        &StepDetailDto::Calculations {
            lines: vec![CalcLineDto {
                lhs: Some(atom("x")),
                formula: None,
                chain: vec![integer(1)],
                indeterminate: None,
                indeterminate_display: None,
                confidence: "proved".to_owned(),
                confidence_label: "Symbolically proved".to_owned(),
            }],
        },
        "calculations",
    );
    tagged(
        &StepDetailDto::DomainGuards { items: Vec::new() },
        "domain_guards",
    );
    tagged(&StepDetailDto::SubProof { proof: subproof() }, "sub_proof");
    tagged(
        &StepDetailDto::CaseSplit {
            connector: BranchConnectorDto::Or,
            items: Vec::new(),
        },
        "case_split",
    );
    tagged(
        &StepDetailDto::RootChecks { checks: Vec::new() },
        "root_checks",
    );
    tagged(
        &StepDetailDto::SignChart {
            chart: SignChartDto {
                var: "x".to_owned(),
                points: Vec::new(),
                intervals: Vec::new(),
            },
        },
        "sign_chart",
    );
}

#[test]
fn case_item_enum_round_trips_with_tags() {
    let leaf = CaseItemDto::ConditionalLeaf { branch_index: 1 };
    tagged(&leaf, "conditional_leaf");
    tagged(
        &CaseItemDto::Group {
            guard: vec![TextSpanDto::Text {
                text: "if ".to_owned(),
            }],
            children: vec![leaf],
        },
        "group",
    );
    tagged(
        &CaseItemDto::Branch {
            guard: Some(atom("x")),
            subproof: subproof(),
        },
        "branch",
    );
}
