//! M5-03 adversarial and per-method system depth regressions.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{
    Answer, Bound, Confidence, Expr, Interval, MethodId, Opts, RelOp, Solution, SymbolId,
};
use math_core::verify::fixtures;
use math_core::{parse_protocol, solve, to_expr, verify};
use std::collections::BTreeMap;
const SYSTEM_2X2: &str = "{system({=({x+y},{3})},{=({x-y},{1})})}";
const SYSTEM_3X3: &str = "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({z-y},{1})})}";
const IRRATIONAL: &str = "{x^2-2x-1=0}";
const ADD: &str = "{frac({2},{3})+frac({5},{6})}";
const SUB: &str = "{frac({2},{3})-frac({5},{6})}";
const DIV: &str = "{frac({2},{3})/frac({5},{6})}";
const MUL: &str = "{frac({2},{3})*frac({5},{6})}";
fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}
fn solved(input: &str) -> Solution {
    solve(&expression(input), &Opts::default()).unwrap()
}
fn solved_with(input: &str, method: MethodId) -> Solution {
    solve(&expression(input), &Opts::default().with_method(method)).unwrap()
}
fn assert_depth(input: &str, solution: &Solution, minimum: usize) {
    assert!(verify(solution).passed(), "{input}: {:?}", verify(solution));
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    for step in &solution.steps {
        assert_eq!(step.confidence, Confidence::Proved, "{input}");
    }
    assert!(solution.steps.len() >= minimum, "{input}");
}
fn assignments(solution: &Solution) -> &BTreeMap<SymbolId, Expr> {
    match &solution.answer {
        Answer::SystemSolution { assignments, .. } => assignments,
        other => panic!("expected system solution, got {other:?}"),
    }
}
fn check_assignment(solution: &Solution, name: &str, expected: Expr) {
    assert_eq!(
        assignments(solution).get(&SymbolId::new(name)),
        Some(&expected),
        "{name}"
    );
}
fn interval(lower: Bound, upper: Bound) -> Interval {
    Interval::new(lower, upper).unwrap()
}
fn interval_answer(intervals: Vec<Interval>) -> Answer {
    fixtures::interval_set("x", intervals)
}
fn mutated_fails(input: &str, index: usize, after: Expr) -> bool {
    let mut solution = solved(input);
    solution.steps[index].after = after;
    !verify(&solution).passed()
}
#[test]
fn polynomial_inequality_close_interval_is_unchanged() {
    let input = "{x^2-5x+6<=0}";
    let solution = solved(input);
    assert_depth(input, &solution, 1);
    assert_eq!(
        solution.answer,
        fixtures::interval_set(
            "x",
            vec![interval(
                Bound::closed(Expr::int(2)),
                Bound::closed(Expr::int(3)),
            )]
        )
    );
}
#[test]
fn sign_chart_step_records_critical_points() {
    let solution = solved("{x^2-5x+6>0}");
    let step = solution
        .steps
        .iter()
        .find(|step| step.args.contains(&Expr::int(2)))
        .expect("sign chart step");
    assert!(step.args.contains(&Expr::int(3)));
}
#[test]
fn substitution_has_isolate_and_back_substitution() {
    let solution = solved_with(SYSTEM_2X2, MethodId::SystemSubstitution);
    assert_depth(SYSTEM_2X2, &solution, 2);
    check_assignment(&solution, "x", Expr::int(2));
    check_assignment(&solution, "y", Expr::int(1));
}
#[test]
fn elimination_has_forward_and_back_substitution() {
    let solution = solved_with(SYSTEM_2X2, MethodId::SystemElimination);
    assert_depth(SYSTEM_2X2, &solution, 2);
    check_assignment(&solution, "x", Expr::int(2));
    check_assignment(&solution, "y", Expr::int(1));
}
#[test]
fn cramer_records_determinants() {
    let solution = solved_with(SYSTEM_2X2, MethodId::SystemCramer);
    assert_depth(SYSTEM_2X2, &solution, 2);
    let step = solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == "system_cramer")
        .expect("cramer step");
    assert_eq!(step.args.len(), 3);
    check_assignment(&solution, "x", Expr::int(2));
}
#[test]
fn matrix_inverse_records_adjugate_entries() {
    let solution = solved_with(SYSTEM_2X2, MethodId::SystemMatrixInverse);
    assert_depth(SYSTEM_2X2, &solution, 2);
    let step = solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == "system_matrix_inverse")
        .expect("inverse step");
    assert_eq!(step.args.len(), 4);
    check_assignment(&solution, "y", Expr::int(1));
}
#[test]
fn gaussian_3x3_keeps_answers_identical() {
    let solution = solved_with(SYSTEM_3X3, MethodId::SystemGaussian);
    assert_depth(SYSTEM_3X3, &solution, 2);
    check_assignment(&solution, "x", Expr::rat(5, 3));
    check_assignment(&solution, "y", Expr::rat(5, 3));
    check_assignment(&solution, "z", Expr::rat(8, 3));
}
#[test]
fn every_system_method_emits_two_or_more_steps() {
    for method in [
        MethodId::SystemGaussian,
        MethodId::SystemSubstitution,
        MethodId::SystemElimination,
        MethodId::SystemCramer,
        MethodId::SystemMatrixInverse,
    ] {
        let solution = solved_with(SYSTEM_2X2, method);
        assert_depth(SYSTEM_2X2, &solution, 2);
    }
}
#[test]
fn forged_fraction_common_denominator_is_rejected() {
    assert!(mutated_fails(ADD, 0, Expr::int(99)));
}
#[test]
fn forged_linear_move_is_rejected() {
    assert!(mutated_fails(
        "{2x+3=7}",
        0,
        Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::int(99))
    ));
}
#[test]
fn forged_quadratic_discriminant_step_is_rejected() {
    assert!(mutated_fails(
        IRRATIONAL,
        1,
        Expr::rel(
            RelOp::Eq,
            Expr::pow(Expr::sym("x"), Expr::int(2)),
            Expr::int(99)
        )
    ));
}
#[test]
fn forged_absolute_case_split_is_rejected() {
    let wrong = Expr::rel(
        RelOp::Eq,
        Expr::mul(vec![
            Expr::add(vec![Expr::sym("x"), Expr::int(-4)]),
            Expr::add(vec![Expr::sym("x"), Expr::int(4)]),
        ]),
        Expr::int(0),
    );
    assert!(mutated_fails("{abs({x})=3}", 0, wrong));
}
#[test]
fn forged_inequality_sign_step_is_rejected() {
    assert!(mutated_fails(
        "{2x+3<7}",
        0,
        Expr::rel(RelOp::Lt, Expr::sym("x"), Expr::int(99))
    ));
}
#[test]
fn forged_system_row_operation_is_rejected() {
    let wrong = Expr::system(vec![
        Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::int(9)),
        Expr::rel(RelOp::Eq, Expr::sym("y"), Expr::int(9)),
    ]);
    assert!(mutated_fails(SYSTEM_2X2, 0, wrong));
}
#[test]
fn forged_exponential_injective_step_is_rejected() {
    assert!(mutated_fails(
        "{2^x=8}",
        0,
        Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::int(99))
    ));
}
#[test]
fn every_arithmetic_chain_is_contiguous() {
    for input in [
        ADD,
        "{frac({2},{3})-frac({5},{6})}",
        "{frac({2},{3})*frac({5},{6})}",
        "{frac({2},{3})/frac({5},{6})}",
    ] {
        let solution = solved(input);
        for pair in solution.steps.windows(2) {
            assert_eq!(pair[0].after, pair[1].before, "{input}");
        }
    }
}
#[test]
fn every_quadratic_chain_is_contiguous() {
    for input in ["{x^2-5x+6=0}", IRRATIONAL, "{2x^2-4x-1=0}"] {
        let solution = solved(input);
        for pair in solution.steps.windows(2) {
            assert_eq!(pair[0].after, pair[1].before, "{input}");
        }
    }
}
#[test]
fn fraction_addition_rules_are_textbook_named() {
    let solution = solved(ADD);
    let rules: Vec<_> = solution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect();
    assert!(rules.contains(&"kernel_combine_fractions"), "{rules:?}");
    assert!(rules.contains(&"kernel_eval_exact_arith"), "{rules:?}");
}
#[test]
fn fraction_product_rules_are_textbook_named() {
    let solution = solved(MUL);
    let rules: Vec<_> = solution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect();
    assert!(rules.contains(&"kernel_reduce_fractions"), "{rules:?}");
    assert!(rules.contains(&"kernel_eval_exact_arith"), "{rules:?}");
}
#[test]
fn radical_equation_chain_is_contiguous() {
    let solution = solved("{root2({x+1})=x-1}");
    for pair in solution.steps.windows(2) {
        assert_eq!(pair[0].after, pair[1].before);
    }
}
#[test]
fn rational_equation_has_domain_step() {
    let solution = solved("{frac({1},{x})=2}");
    assert_eq!(solution.steps[0].rule.as_str(), "kernel_collect_domain");
    assert!(!solution.domain.constraints.is_empty());
}
#[test]
fn linear_inequality_moves_and_combines() {
    let input = "{2x+3<7}";
    let solution = solved(input);
    assert_depth(input, &solution, 4);
    assert_eq!(
        solution.answer,
        interval_answer(vec![interval(Bound::neg_inf(), Bound::open(Expr::int(2)))])
    );
}
#[test]
fn linear_inequality_flips_for_negative_coefficient() {
    let input = "{-2x+3<7}";
    let solution = solved(input);
    assert_depth(input, &solution, 4);
    assert_eq!(
        solution.answer,
        interval_answer(vec![interval(Bound::open(Expr::int(-2)), Bound::pos_inf())])
    );
}
#[test]
fn polynomial_inequality_sign_chart_is_unchanged() {
    let input = "{x^2-5x+6>0}";
    let solution = solved(input);
    assert_depth(input, &solution, 1);
    assert_eq!(
        solution.answer,
        interval_answer(vec![
            interval(Bound::neg_inf(), Bound::open(Expr::int(2))),
            interval(Bound::open(Expr::int(3)), Bound::pos_inf()),
        ])
    );
}
#[test]
fn gaussian_has_forward_and_back_substitution() {
    let solution = solved_with(SYSTEM_2X2, MethodId::SystemGaussian);
    assert_depth(SYSTEM_2X2, &solution, 2);
    assert_eq!(
        match &solution.answer {
            Answer::SystemSolution { assignments, .. } => assignments
                .get(&math_core::ast::SymbolId::new("x"))
                .cloned(),
            _ => None,
        },
        Some(Expr::int(2))
    );
}
#[test]
fn quadratic_formula_identifies_coefficients() {
    let solution = solved(IRRATIONAL);
    let step = solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == "quad_identify_coeffs")
        .expect("identify step");
    assert_eq!(step.args, vec![Expr::int(1), Expr::int(-2), Expr::int(-1)]);
}
#[test]
fn quadratic_formula_computes_discriminant() {
    let solution = solved(IRRATIONAL);
    let step = solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == "quad_discriminant")
        .expect("discriminant step");
    assert_eq!(step.args, vec![Expr::int(8)]);
}
#[test]
fn fraction_addition_answer_is_unchanged() {
    assert_eq!(solved(ADD).answer, Answer::Expr(Expr::rat(3, 2)));
}
#[test]
fn fraction_subtraction_answer_is_unchanged() {
    assert_eq!(solved(SUB).answer, Answer::Expr(Expr::rat(-1, 6)));
}
#[test]
fn fraction_multiplication_answer_is_unchanged() {
    assert_eq!(solved(MUL).answer, Answer::Expr(Expr::rat(5, 9)));
}
#[test]
fn fraction_division_answer_is_unchanged() {
    assert_eq!(solved(DIV).answer, Answer::Expr(Expr::rat(4, 5)));
}
#[test]
fn mixed_number_fraction_answer_is_unchanged() {
    assert_eq!(solved("{2/3+1}").answer, Answer::Expr(Expr::rat(5, 3)));
}
