//! V16-04 verified multi-step integral, area and cascade coverage.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Expr, IntegralSubst, MethodId, Obligation, Opts, Step, StepDetail, StepKind, SubProof,
    SubProofRole,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str) -> math_core::Solution {
    let solution = solve(&expr(input), &Opts::new()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    solution
}

fn forced(method: MethodId, input: &str) -> math_core::Solution {
    let solution = solve(&expr(input), &Opts::new().with_method(method)).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    solution
}

fn subproof(step: &Step, role: SubProofRole) -> Option<&SubProof> {
    match &step.detail {
        Some(StepDetail::SubProof(proof)) if proof.role == role => Some(proof),
        _ => None,
    }
}

fn antiderivative(solution: &math_core::Solution) -> Expr {
    match &solution.answer {
        Answer::Antiderivative { expr, .. } => expr.clone(),
        other => panic!("expected antiderivative, got {other:?}"),
    }
}

#[test]
fn table_linearity_splits_then_integrates() {
    let solution = solved("{integral({3*x^2-4*x+7},{x})}");
    assert_eq!(solution.steps.len(), 2);
    assert_eq!(solution.steps[0].rule.as_str(), "integrate_linearity");
    assert_eq!(
        solution.steps[0].obligation,
        Obligation::IntegralStep { subst: None }
    );
    assert!(matches!(
        solution.steps[0].after,
        Expr::Add(ref items) if items.len() == 3
    ));
    assert_eq!(solution.steps[1].rule.as_str(), "integrate_table");
    assert_eq!(solution.steps[1].kind, StepKind::Conclusion);
}

#[test]
fn table_single_atom_is_one_clean_step() {
    let solution = solved("{integral({x^2},{x})}");
    assert_eq!(solution.steps.len(), 1);
    assert_eq!(solution.steps[0].rule.as_str(), "integrate_table");
    assert_eq!(
        solution.steps[0].obligation,
        Obligation::AntiderivativeCheck
    );
}

#[test]
fn usub_exposes_forward_and_back_substitution() {
    let solution = solved("{integral({x*\\e^(x^2)},{x})}");
    assert_eq!(solution.steps.len(), 3);
    let Obligation::IntegralStep {
        subst: Some(IntegralSubst::Forward { var, expr: inner }),
    } = &solution.steps[0].obligation
    else {
        panic!("expected forward substitution");
    };
    assert!(solution.steps[0].args.len() >= 2);
    match &solution.steps[2].obligation {
        Obligation::AntiderivativeBackSubst {
            var: back,
            expr: back_inner,
        } => {
            assert_eq!(back, var);
            assert_eq!(back_inner, inner);
        }
        other => panic!("expected back-substitution, got {other:?}"),
    }
    assert_eq!(solution.steps[2].kind, StepKind::Conclusion);
}

#[test]
fn parts_standard_has_remainder_subproof() {
    let solution = forced(MethodId::IntegralByParts, "{integral({x*\\e^(6*x)},{x})}");
    assert_eq!(solution.steps.len(), 2);
    assert_eq!(solution.steps[0].rule.as_str(), "integrate_parts_apply");
    assert!(subproof(&solution.steps[0], SubProofRole::IntegralRemainder).is_some());
    assert_eq!(solution.steps[1].rule.as_str(), "integrate_by_parts");
}

#[test]
fn parts_cyclic_exponential_sine_closes() {
    let solution = forced(
        MethodId::IntegralByParts,
        "{integral({\\e^x*sin({x})},{x})}",
    );
    assert_eq!(solution.steps.len(), 2);
    assert_eq!(solution.steps[0].rule.as_str(), "integrate_parts_apply");
    assert!(matches!(solution.answer, Answer::Antiderivative { .. }));
}

#[test]
fn parts_cyclic_sine_cosine_is_genuine() {
    let solution = forced(
        MethodId::IntegralByParts,
        "{integral({sin({x})*cos({x})},{x})}",
    );
    assert_eq!(solution.steps.len(), 2);
    assert_eq!(
        math_core::canon(&antiderivative(&solution)).unwrap(),
        math_core::canon(&expr("{frac({sin({x})^2},{2})}")).unwrap()
    );
}

#[test]
fn partial_fractions_attach_coefficient_system() {
    let solution = forced(
        MethodId::IntegralPartialFractions,
        "{integral({frac({1},{x^2-1})},{x})}",
    );
    assert_eq!(solution.steps.len(), 2);
    assert_eq!(solution.steps[0].rule.as_str(), "integrate_partial_decomp");
    assert!(subproof(&solution.steps[0], SubProofRole::PartialFracSystem).is_some());
    assert_eq!(
        solution.steps[1].rule.as_str(),
        "integrate_partial_fractions"
    );
}

#[test]
fn definite_chain_uses_ftc_bar_and_primitive_subproof() {
    let solution = solved("{integral_def({0},{3},{x^2-2*x+1},{x})}");
    assert_eq!(solution.steps.len(), 2);
    assert_eq!(solution.steps[0].obligation, Obligation::FtcEvalBar);
    assert!(subproof(&solution.steps[0], SubProofRole::DefinitePrimitive).is_some());
    assert!(matches!(solution.steps[0].after, Expr::EvalBar { .. }));
    assert_eq!(solution.steps[1].rule.as_str(), "integrate_definite");
    assert_eq!(solution.answer, Answer::Expr(Expr::int(3)));
}

#[test]
fn improper_keeps_unshifted_primitive_in_steps() {
    let solution = solved("{integral_def({1},{inf},{frac({1},{x^2})},{x})}");
    let Expr::EvalBar { body, .. } = &solution.steps[0].after else {
        panic!("expected evaluation bar");
    };
    let proof = subproof(&solution.steps[0], SubProofRole::DefinitePrimitive).expect("primitive");
    let shown = match proof.steps.last().map(|step| &step.after) {
        Some(value) => value.clone(),
        None => panic!("empty primitive proof"),
    };
    assert_eq!(body.as_ref(), &shown);
    assert_ne!(shown, Expr::add(vec![body.as_ref().clone(), Expr::int(1)]));
    assert_eq!(solution.answer, Answer::Expr(Expr::int(1)));
}

#[test]
fn iterated_double_integral_is_two_steps() {
    let solution = solved("{integral_def({0},{2},{integral_def({0},{3},{x+2*y},{y})},{x})}");
    assert_eq!(solution.steps.len(), 2);
    assert_eq!(solution.steps[0].obligation, Obligation::FtcEvalBar);
    assert_eq!(solution.answer, Answer::Expr(Expr::int(24)));
}

#[test]
fn area_records_zeros_and_split_marker() {
    let solution = solve(
        &expr("{integral_def({-1},{2},{x^2-1},{x})}"),
        &Opts::new().with_area_mode(true),
    )
    .unwrap();
    assert!(verify(&solution).passed());
    assert_eq!(solution.steps.len(), 2);
    assert_eq!(solution.steps[0].rule.as_str(), "area_find_zeros");
    assert_eq!(solution.steps[0].kind, StepKind::Conclusion);
    assert!(subproof(&solution.steps[0], SubProofRole::DefinitePrimitive).is_some());
    assert_eq!(solution.steps[1].rule.as_str(), "area_split_zeros");
    assert!(solution.steps[1].args.len() >= 2);
    assert_eq!(solution.answer, Answer::Expr(Expr::rat(8, 3)));
}

#[test]
fn area_handles_trig_and_irrational_zeros() {
    for (input, expected) in [
        ("{integral_def({0},{2*pi},{sin({x})},{x})}", "{4}"),
        (
            "{integral_def({0},{2},{x^2-2},{x})}",
            "{frac({-4},{3})+frac({8},{3})*root2({2})}",
        ),
    ] {
        let solution = solve(&expr(input), &Opts::new().with_area_mode(true)).unwrap();
        assert!(verify(&solution).passed(), "{input}");
        assert_eq!(solution.steps.len(), 2, "{input}");
        let Answer::Expr(value) = &solution.answer else {
            panic!("expected expression answer for {input}");
        };
        assert_eq!(
            math_core::canon(value).unwrap(),
            math_core::canon(&expr(expected)).unwrap(),
            "{input}"
        );
    }
    let irrational = solve(
        &expr("{integral_def({0},{2},{x^2-2},{x})}"),
        &Opts::new().with_area_mode(true),
    )
    .unwrap();
    assert_eq!(irrational.steps[0].args.len(), 1);
}

#[test]
fn cascade_substitution_and_parts_agree() {
    let solution = solved("{integral({sin({x})*cos({x})},{x})}");
    assert_eq!(solution.method, MethodId::IntegralSubstitution);
    assert!(
        solution
            .alternatives
            .iter()
            .any(|alt| alt.method == MethodId::IntegralByParts)
    );
}

#[test]
fn cascade_substitution_and_partial_fractions_agree() {
    let solution = solved("{integral({frac({2*x},{x^2-1})},{x})}");
    assert_eq!(solution.method, MethodId::IntegralSubstitution);
    assert!(
        solution
            .alternatives
            .iter()
            .any(|alt| alt.method == MethodId::IntegralPartialFractions)
    );
}

#[test]
fn cascade_table_has_no_alternatives() {
    let solution = solved("{integral({x^2},{x})}");
    assert_eq!(solution.method, MethodId::IntegralTable);
    assert!(solution.alternatives.is_empty());
}

#[test]
fn cascade_preview_only_has_no_alternatives() {
    let solution = solve(
        &expr("{integral({sin({x})*cos({x})},{x})}"),
        &Opts::new().with_preview_only(true),
    )
    .unwrap();
    assert_eq!(solution.method, MethodId::IntegralSubstitution);
    assert!(solution.alternatives.is_empty());
}
