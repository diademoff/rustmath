//! Granular M1 quadratic chains, integer factors and derived conclusions.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    CalcLine, Expr, MethodId, Opts, Solution, Step, StepDetail, parse_protocol, solve, to_expr,
    verify,
};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved_with(input: &str, method: MethodId) -> Solution {
    solve(&expression(input), &Opts::default().with_method(method)).unwrap()
}

fn step_by_rule<'a>(solution: &'a Solution, rule: &str) -> &'a Step {
    solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == rule)
        .unwrap_or_else(|| panic!("missing rule {rule}"))
}

fn calc_lines(step: &Step) -> &[CalcLine] {
    match step.detail.as_ref() {
        Some(StepDetail::Calculations(lines)) => lines,
        _ => panic!("expected calculations"),
    }
}

fn assert_chain_solution(input: &str, method: MethodId) -> Solution {
    let solution = solved_with(input, method);
    assert!(verify(&solution).passed(), "{input} {method:?}");
    solution
}

#[test]
fn monic_factoring_has_three_verified_substeps() {
    let solution = assert_chain_solution("{x^2-5x+6=0}", MethodId::QuadraticFactoring);
    let step = step_by_rule(&solution, "quad_factor_rational");
    assert_eq!(step.substeps.len(), 3);
    assert_eq!(step.substeps[0].before, step.before);
    assert_eq!(step.substeps.last().unwrap().after, step.after);
}

#[test]
fn monic_formula_chains_discriminant_and_both_roots() {
    let solution = assert_chain_solution("{x^2-5x+6=0}", MethodId::QuadraticFormula);
    let discriminant = step_by_rule(&solution, "quad_discriminant");
    let line = &calc_lines(discriminant)[0];
    assert!(line.chain.len() >= 4);
    assert_eq!(line.chain.first().unwrap().to_string(), "b^2 - 4a*c");
    assert_eq!(line.chain.last().unwrap().to_string(), "1");

    let formula = step_by_rule(&solution, "quad_formula_two_real");
    let lines = calc_lines(formula);
    assert_eq!(lines.len(), 3);
    for line in &lines[1..] {
        assert!(line.chain.len() >= 4);
    }
    assert_eq!(lines[1].chain.last().unwrap().to_string(), "3");
    assert_eq!(lines[2].chain.last().unwrap().to_string(), "2");
}

#[test]
fn monic_completing_square_has_three_verified_substeps() {
    let solution = assert_chain_solution("{x^2-5x+6=0}", MethodId::QuadraticCompletingSquare);
    let step = step_by_rule(&solution, "quad_complete_square_step");
    assert_eq!(step.substeps.len(), 3);
    assert_eq!(step.substeps[0].before, step.before);
    assert_eq!(step.substeps.last().unwrap().after, step.after);

    let solve = step_by_rule(&solution, "quad_complete_square_solve");
    for line in calc_lines(solve) {
        assert!(line.chain.len() >= 3);
    }
}

#[test]
fn monic_vieta_chains_are_substituted() {
    let solution = assert_chain_solution("{x^2-5x+6=0}", MethodId::QuadraticVieta);
    let step = step_by_rule(&solution, "quad_vieta_monic");
    let lines = calc_lines(step);
    assert_eq!(lines.len(), 2);
    for line in lines {
        assert!(line.chain.len() >= 2);
    }
    assert_eq!(lines[0].chain.first().unwrap().to_string(), "-b/a");
    assert_eq!(lines[0].chain.last().unwrap().to_string(), "5");
    assert_eq!(lines[1].chain.first().unwrap().to_string(), "c/a");
    assert_eq!(lines[1].chain.last().unwrap().to_string(), "6");
}

#[test]
fn non_monic_factoring_keeps_integer_factors() {
    let solution = assert_chain_solution("{2x^2-3x-2=0}", MethodId::QuadraticFactoring);
    let step = step_by_rule(&solution, "quad_factor_rational");
    assert_eq!(step.after.to_string(), "(2x + 1)(x - 2) = 0");
    assert!(!step.after.to_string().contains("1/2"));
    assert_eq!(step.substeps.len(), 3);
    assert_eq!(step.substeps[0].before, step.before);
    assert_eq!(step.substeps.last().unwrap().after, step.after);
}

#[test]
fn non_monic_scale_methods_use_divide_leading_coeff() {
    for method in [
        MethodId::QuadraticVieta,
        MethodId::QuadraticCompletingSquare,
    ] {
        let solution = assert_chain_solution("{2x^2-3x-2=0}", method);
        assert!(
            solution
                .steps
                .iter()
                .any(|step| step.rule.as_str() == "divide_leading_coeff"),
            "{method:?}"
        );
    }
}

#[test]
fn conclusion_details_feed_meaningful_summaries() {
    let solution = assert_chain_solution("{x^2-5x+6=0}", MethodId::QuadraticFormula);
    let identify = step_by_rule(&solution, "quad_identify_coeffs");
    let lines = calc_lines(identify);
    let values: Vec<String> = lines
        .iter()
        .map(|line| line.chain.last().unwrap().to_string())
        .collect();
    assert_eq!(values, ["1", "-5", "6"]);

    let discriminant = step_by_rule(&solution, "quad_discriminant");
    let line = &calc_lines(discriminant)[0];
    assert!(line.lhs.is_some());
    assert_eq!(line.chain.last().unwrap().to_string(), "1");
}
