//! Rational and radical equation coverage for M2-08.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Confidence, Constraint, Expr, MethodId, Obligation, Opts, Solution,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_ok(input: &str) -> Solution {
    let solution = solve(&expr(input), &Opts::new()).unwrap();
    let report = verify(&solution);
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn roots(solution: &Solution) -> Vec<Expr> {
    match &solution.answer {
        Answer::RootSet { roots, .. } => roots.iter().map(|root| root.expr.clone()).collect(),
        other => panic!("expected roots, got {other:?}"),
    }
}

fn assert_roots(input: &str, expected: &[Expr]) {
    let mut found = roots(&solve_ok(input));
    let mut expected = expected.to_vec();
    found.sort();
    expected.sort();
    assert_eq!(found, expected, "{input}");
}

fn num(value: i64) -> Expr {
    Expr::int(value)
}

fn sqrt(value: i64) -> Expr {
    Expr::func(math_core::ast::FuncKind::Sqrt, vec![num(value)])
}

fn assert_no_solution(input: &str) {
    assert_eq!(
        solve_ok(input).answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );
}

fn discarded(input: &str) -> Vec<Expr> {
    let solution = solve_ok(input);
    let last = solution.steps.last().expect("answer step");
    match &last.obligation {
        Obligation::DomainFilter { discarded } => discarded.clone(),
        other => panic!("expected a domain filter, got {other:?}"),
    }
}

#[test]
fn rational_linear_root() {
    assert_roots("{frac({x},{x-2})=3}", &[num(3)]);
}

#[test]
fn rational_reciprocal_root() {
    assert_roots("{frac({1},{x-1})=2}", &[Expr::rat(3, 2)]);
}

#[test]
fn rational_pole_is_discarded() {
    assert_roots("{frac({x^2-1},{x-1})=0}", &[num(-1)]);
    assert_eq!(discarded("{frac({x^2-1},{x-1})=0}"), vec![num(1)]);
}

#[test]
fn rational_difference_of_squares_pole() {
    assert_roots("{frac({x^2-4},{x-2})=0}", &[num(-2)]);
}

#[test]
fn rational_shifted_equation_keeps_the_pole() {
    assert_roots("{frac({x^2-9},{x-3})=4}", &[num(1)]);
}

#[test]
fn rational_quadratic_numerator_has_surd_roots() {
    assert_roots(
        "{frac({x^2-3},{x})=0}",
        &[Expr::mul(vec![num(-1), sqrt(3)]), sqrt(3)],
    );
}

#[test]
fn rational_quadratic_equation() {
    assert_roots("{frac({x^2+2*x+1},{x+1})=4}", &[num(3)]);
}

#[test]
fn rational_no_solution_when_numerator_is_constant() {
    assert_no_solution("{frac({1},{x-1})=frac({1},{x-2})}");
}

#[test]
fn rational_identity_keeps_its_domain() {
    let solution = solve_ok("{frac({1},{x})=frac({1},{x})}");
    assert!(matches!(solution.answer, Answer::Identity(_)));
    assert!(
        solution
            .domain
            .constraints
            .contains(&Constraint::non_zero(Expr::sym("x")))
    );
}

#[test]
fn rational_identity_with_linear_denominator() {
    let solution = solve_ok("{frac({x+1},{x+1})=1}");
    assert!(matches!(solution.answer, Answer::Identity(_)));
    assert!(
        solution
            .domain
            .constraints
            .contains(&Constraint::non_zero(Expr::add(vec![
                num(1),
                Expr::sym("x")
            ])))
    );
}

#[test]
fn rational_domain_collects_every_denominator() {
    let solution = solve_ok("{frac({x},{x-2})=3}");
    assert!(
        solution
            .domain
            .constraints
            .contains(&Constraint::non_zero(Expr::add(vec![
                num(-2),
                Expr::sym("x")
            ])))
    );
}

#[test]
fn rational_answer_uses_a_domain_filter() {
    let solution = solve_ok("{frac({x^2-1},{x-1})=0}");
    assert_eq!(solution.method, MethodId::RationalEqStandard);
    let last = solution.steps.last().expect("answer step");
    assert!(matches!(last.obligation, Obligation::DomainFilter { .. }));
}

#[test]
fn rational_implication_precedes_the_filter() {
    let solution = solve_ok("{frac({x},{x-2})=3}");
    let obligations: Vec<_> = solution
        .steps
        .iter()
        .map(|step| step.obligation.clone())
        .collect();
    assert!(
        obligations
            .iter()
            .any(|obligation| matches!(obligation, Obligation::ImplicationStep))
    );
}

#[test]
fn square_root_simple() {
    assert_roots("{root2({x})=2}", &[num(4)]);
}

#[test]
fn square_root_zero() {
    assert_roots("{root2({x})=0}", &[num(0)]);
}

#[test]
fn square_root_extraneous_candidate_discarded() {
    assert_roots("{root2({x+1})=x-1}", &[num(3)]);
    assert_eq!(discarded("{root2({x+1})=x-1}"), vec![num(0)]);
}

#[test]
fn square_root_shifted() {
    assert_roots("{root2({x-1})=2}", &[num(5)]);
}

#[test]
fn square_root_linear_argument() {
    assert_roots("{root2({x+1})=3}", &[num(8)]);
}

#[test]
fn square_root_quadratic_candidate() {
    assert_roots("{root2({2*x+3})=x}", &[num(3)]);
    assert_eq!(discarded("{root2({2*x+3})=x}"), vec![num(-1)]);
}

#[test]
fn square_root_second_extraneous_candidate() {
    assert_roots("{root2({x+4})=x+2}", &[num(0)]);
}

#[test]
fn negative_constant_square_root_has_no_solution() {
    assert_no_solution("{root2({x})=-1}");
}

#[test]
fn square_root_no_solution_uses_a_no_solution_proof() {
    let solution = solve_ok("{root2({x})=-1}");
    let last = solution.steps.last().expect("answer step");
    assert_eq!(last.obligation, Obligation::NoSolutionProof);
}

#[test]
fn square_root_domain_collects_the_radicand_guard() {
    let solution = solve_ok("{root2({x+1})=x-1}");
    assert!(
        solution
            .domain
            .constraints
            .contains(&Constraint::non_negative(Expr::add(vec![
                Expr::sym("x"),
                num(1)
            ])))
    );
}

#[test]
fn two_square_roots_isolate_and_square_twice() {
    assert_roots("{root2({x+1})+root2({x-2})=3}", &[num(3)]);
}

#[test]
fn odd_root_is_injective() {
    assert_roots("{root({3},{x-1})=2}", &[num(9)]);
}

#[test]
fn odd_fifth_root_is_injective() {
    assert_roots("{root({5},{x+2})=2}", &[num(30)]);
}

#[test]
fn even_fourth_root_lifts_by_implication() {
    assert_roots("{root({4},{x})=2}", &[num(16)]);
}

#[test]
fn radical_answer_uses_a_domain_filter() {
    let solution = solve_ok("{root2({x+1})=x-1}");
    assert_eq!(solution.method, MethodId::RadicalEqIsolateSquare);
    let last = solution.steps.last().expect("answer step");
    assert!(matches!(last.obligation, Obligation::DomainFilter { .. }));
}

#[test]
fn radical_steps_chain_contiguously() {
    for input in ["{root2({x+1})=x-1}", "{root({3},{x-1})=2}"] {
        let solution = solve_ok(input);
        for pair in solution.steps.windows(2) {
            assert_eq!(pair[0].after, pair[1].before, "{input}");
        }
    }
}

#[test]
fn rational_steps_chain_contiguously() {
    for input in ["{frac({x},{x-2})=3}", "{frac({1},{x})=frac({1},{x})}"] {
        let solution = solve_ok(input);
        for pair in solution.steps.windows(2) {
            assert_eq!(pair[0].after, pair[1].before, "{input}");
        }
    }
}

#[test]
fn square_root_irrational_root_is_kept_and_verified() {
    let solution = solve_ok("{root2({x+1})=x}");
    let golden = math_core::canon::canon_expand(&expr("{frac({1+root2({5})},{2})}")).unwrap();
    let negative = math_core::canon::canon_expand(&expr("{frac({1-root2({5})},{2})}")).unwrap();
    assert_eq!(roots(&solution), vec![golden]);
    assert_eq!(discarded("{root2({x+1})=x}"), vec![negative]);
}

#[test]
fn rational_identity_with_cancelled_pole_preserves_guard() {
    let solution = solve_ok("{frac({x^2-1},{x-1})=x+1}");
    assert!(matches!(solution.answer, Answer::Identity(_)));
    assert!(!solution.domain.constraints.is_empty());
}

#[test]
fn huge_degree_rational_equation_is_rejected_without_oom() {
    let huge = Expr::rel(
        math_core::ast::RelOp::Eq,
        Expr::pow(Expr::pow(Expr::sym("x"), Expr::int(1000)), Expr::int(-1)),
        Expr::int(1),
    );
    assert!(solve(&huge, &Opts::new()).is_err());
}

#[test]
fn scaled_and_reordered_two_sqrt_equations_solve_and_verify() {
    assert_roots(
        "{-root2({5*x+3*x^2+1})+root2({5*x+3*x^2+8})=1}",
        &[num(1), Expr::rat(-8, 3)],
    );

    let scaled_pos = solve_ok("{root2({3})*root2({x})+root2({2*x-1})=9}");
    assert_eq!(roots(&scaled_pos).len(), 1);

    let scaled_neg = solve_ok("{root2({5})*root2({-x})+root2({-14*x-14})=8}");
    assert_eq!(roots(&scaled_neg).len(), 1);
}
