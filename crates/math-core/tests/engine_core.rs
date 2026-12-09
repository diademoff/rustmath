#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Expr, FuncKind, MethodId, Opts, RelOp, Solution, Unsupported};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn run(input: &str) -> Result<Solution, Unsupported> {
    solve(&expr(input), &Opts::new())
}

fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}

fn sqrt(value: i64) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![Expr::int(value)])
}

fn passes(solution: &Solution) -> bool {
    verify(solution).passed()
}

#[test]
fn rejects_opaque_input() {
    let error = run("{order({1})}").unwrap_err();
    assert_eq!(
        error,
        Unsupported::OutOfScope("opaque_node_not_supported_in_m1")
    );
}

#[test]
fn complex_roots_with_allow_complex() {
    let opts = Opts::new().with_allow_complex(true);
    let solution = solve(&expr("{x^2+1=0}"), &opts).unwrap();
    assert_eq!(solution.method, MethodId::ComplexPolyRoots);
    assert!(passes(&solution));
}

#[test]
fn solves_neq_relation() {
    let problem = Expr::rel(RelOp::Neq, Expr::sym("x"), Expr::int(1));
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert_eq!(solution.method, MethodId::InequalityLinear);
    assert!(matches!(solution.answer, Answer::IntervalSet { .. }));
    assert!(verify(&solution).passed());
}

#[test]
fn solves_less_than_relation() {
    let problem = Expr::rel(RelOp::Lt, Expr::sym("x"), Expr::int(1));
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert_eq!(solution.method, MethodId::InequalityLinear);
    assert!(matches!(solution.answer, Answer::IntervalSet { .. }));
    assert!(verify(&solution).passed());
}

#[test]
fn solves_less_equal_relation() {
    let problem = Expr::rel(RelOp::Le, Expr::sym("x"), Expr::int(1));
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert_eq!(solution.method, MethodId::InequalityLinear);
    assert!(matches!(solution.answer, Answer::IntervalSet { .. }));
    assert!(verify(&solution).passed());
}

#[test]
fn solves_greater_than_relation() {
    let problem = Expr::rel(RelOp::Gt, Expr::sym("x"), Expr::int(1));
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert_eq!(solution.method, MethodId::InequalityLinear);
    assert!(matches!(solution.answer, Answer::IntervalSet { .. }));
    assert!(verify(&solution).passed());
}

#[test]
fn solves_greater_equal_relation() {
    let problem = Expr::rel(RelOp::Ge, Expr::sym("x"), Expr::int(1));
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert_eq!(solution.method, MethodId::InequalityLinear);
    assert!(matches!(solution.answer, Answer::IntervalSet { .. }));
    assert!(verify(&solution).passed());
}

#[test]
fn explicit_target_with_extra_symbol_is_parametric() {
    let problem = eq(
        Expr::add(vec![
            Expr::mul(vec![Expr::int(2), Expr::sym("x")]),
            Expr::sym("a"),
        ]),
        Expr::int(7),
    );
    let opts = Opts::new().with_target_var(math_core::ast::SymbolId::new("x"));
    let solution = solve(&problem, &opts).unwrap();
    assert_eq!(solution.method, MethodId::ParametricStandard);
    assert!(matches!(solution.answer, Answer::RootSet { .. }));
    assert!(verify(&solution).passed());
}

#[test]
fn multiple_variables_need_an_assumption() {
    let problem = eq(
        Expr::add(vec![Expr::sym("x"), Expr::sym("y")]),
        Expr::int(7),
    );
    match solve(&problem, &Opts::new()).unwrap_err() {
        Unsupported::NeedsAssumption { reason, symbols } => {
            assert_eq!(reason, "multiple_variables_specify_target");
            assert_eq!(symbols.len(), 2);
        }
        other => panic!("unexpected error: {other:?}"),
    }
}

#[test]
fn cubic_equation_is_out_of_scope() {
    let problem = eq(
        Expr::add(vec![
            Expr::pow(Expr::sym("x"), Expr::int(3)),
            Expr::mul(vec![Expr::int(-1), Expr::sym("x")]),
            Expr::int(-1),
        ]),
        Expr::int(0),
    );
    assert_eq!(
        solve(&problem, &Opts::new()).unwrap_err(),
        Unsupported::OutOfScope("irreducible_high_degree_poly")
    );
}

#[test]
fn non_polynomial_equation_is_out_of_scope() {
    let problem = eq(
        Expr::func(FuncKind::Root, vec![Expr::int(3), Expr::int(2)]),
        Expr::sym("x"),
    );
    assert_eq!(
        solve(&problem, &Opts::new()).unwrap_err(),
        Unsupported::OutOfScope("equation_degree_or_form: M2")
    );
    let surd_linear = solve(&eq(sqrt(2), Expr::sym("x")), &Opts::new()).unwrap();
    assert!(passes(&surd_linear));
}

#[test]
fn arithmetic_ignores_zero_free_symbols_for_equations() {
    let problem = eq(Expr::int(2), Expr::int(2));
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert!(matches!(solution.answer, Answer::Identity(_)));
}

#[test]
fn solves_constant_arithmetic() {
    let solution = run("{2+3}").unwrap();
    assert_eq!(solution.answer, Answer::Expr(Expr::int(5)));
    assert!(passes(&solution));
}

#[test]
fn solves_fraction_arithmetic() {
    let solution = run("{frac({6},{8})}").unwrap();
    assert_eq!(solution.answer, Answer::Expr(Expr::rat(3, 4)));
    assert_eq!(solution.method, MethodId::ArithmeticStandard);
}

#[test]
fn solves_fraction_sum() {
    let solution = run("{frac({2},{3})+frac({5},{6})}").unwrap();
    assert_eq!(solution.answer, Answer::Expr(Expr::rat(3, 2)));
    assert!(passes(&solution));
}

#[test]
fn arithmetic_is_deterministic() {
    let first = run("{frac({2},{3})+frac({5},{6})}").unwrap();
    let second = run("{frac({2},{3})+frac({5},{6})}").unwrap();
    assert_eq!(first, second);
}

#[test]
fn simplifies_symbolic_expression() {
    let solution = run("{x+x}").unwrap();
    assert_eq!(
        solution.answer,
        Answer::Expr(Expr::mul(vec![Expr::int(2), Expr::sym("x")]))
    );
    assert!(passes(&solution));
}

#[test]
fn arithmetic_fraction_guard_is_tracked() {
    let solution = run("{frac({x},{x})}").unwrap();
    assert_eq!(solution.answer, Answer::Expr(Expr::int(1)));
    assert!(!solution.domain.constraints.is_empty());
    assert!(passes(&solution));
}

#[test]
fn linear_step_budget_zero_is_exceeded() {
    let opts = Opts::new().with_max_steps(0);
    match solve(&expr("{2x+3=7}"), &opts).unwrap_err() {
        Unsupported::StepLimitExceeded { method, limit } => {
            assert_eq!(method, MethodId::LinearStandard);
            assert_eq!(limit, 0);
        }
        other => panic!("unexpected error: {other:?}"),
    }
}

#[test]
fn linear_step_budget_one_is_exceeded() {
    let opts = Opts::new().with_max_steps(1);
    assert!(matches!(
        solve(&expr("{2x+3=7}"), &opts).unwrap_err(),
        Unsupported::StepLimitExceeded { limit: 1, .. }
    ));
}
