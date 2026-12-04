#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Expr, FuncKind, MethodId, Opts, RelOp, Solution, SymbolId, Unsupported,
};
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

fn roots(solution: &Solution) -> Vec<Expr> {
    match &solution.answer {
        Answer::RootSet { roots, .. } => roots.iter().map(|root| root.expr.clone()).collect(),
        _ => Vec::new(),
    }
}

fn sqrt(value: i64) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![Expr::int(value)])
}

fn passes(solution: &Solution) -> bool {
    verify(solution).passed()
}

#[test]
fn rejects_opaque_input() {
    let error = run("{sin({x})=x}").unwrap_err();
    assert_eq!(
        error,
        Unsupported::OutOfScope("opaque_node_not_supported_in_m1")
    );
}

#[test]
fn rejects_complex_roots() {
    let opts = Opts::new().with_allow_complex(true);
    let error = solve(&expr("{x^2+1=0}"), &opts).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("complex_roots: M4"));
}

#[test]
fn rejects_neq_relation() {
    let problem = Expr::rel(RelOp::Neq, Expr::sym("x"), Expr::int(1));
    let error = solve(&problem, &Opts::new()).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("inequalities: M2"));
}

#[test]
fn rejects_less_than_relation() {
    let problem = Expr::rel(RelOp::Lt, Expr::sym("x"), Expr::int(1));
    let error = solve(&problem, &Opts::new()).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("inequalities: M2"));
}

#[test]
fn rejects_less_equal_relation() {
    let problem = Expr::rel(RelOp::Le, Expr::sym("x"), Expr::int(1));
    let error = solve(&problem, &Opts::new()).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("inequalities: M2"));
}

#[test]
fn rejects_greater_than_relation() {
    let problem = Expr::rel(RelOp::Gt, Expr::sym("x"), Expr::int(1));
    let error = solve(&problem, &Opts::new()).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("inequalities: M2"));
}

#[test]
fn rejects_greater_equal_relation() {
    let problem = Expr::rel(RelOp::Ge, Expr::sym("x"), Expr::int(1));
    let error = solve(&problem, &Opts::new()).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("inequalities: M2"));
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
fn linear_infers_target_variable() {
    let solution = run("{2x+3=7}").unwrap();
    assert_eq!(solution.method, MethodId::LinearStandard);
    assert_eq!(roots(&solution), vec![Expr::int(2)]);
}

#[test]
fn linear_solution_verifies() {
    let solution = run("{2x+3=7}").unwrap();
    assert!(passes(&solution));
    assert!(solution.steps.len() >= 2);
}

#[test]
fn linear_binding_backtracking_finds_the_valid_constant() {
    let solution = run("{3+2x=7}").unwrap();
    assert_eq!(roots(&solution), vec![Expr::int(2)]);
    assert!(passes(&solution));
}

#[test]
fn linear_identity_zero_equals_zero() {
    let problem = eq(Expr::int(0), Expr::int(0));
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert!(matches!(solution.answer, Answer::Identity(_)));
    assert!(passes(&solution));
}

#[test]
fn linear_no_solution_zero_equals_five() {
    let problem = eq(Expr::int(0), Expr::int(5));
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert_eq!(
        solution.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );
    assert!(passes(&solution));
}

#[test]
fn linear_forced_method_is_respected() {
    let opts = Opts::new().with_method(MethodId::LinearStandard);
    let solution = solve(&expr("{2x+3=7}"), &opts).unwrap();
    assert_eq!(solution.method, MethodId::LinearStandard);
}

#[test]
fn explicit_target_variable_is_used() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let solution = solve(&expr("{2x+3=7}"), &opts).unwrap();
    assert_eq!(roots(&solution), vec![Expr::int(2)]);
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
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    assert_eq!(
        solve(&problem, &opts).unwrap_err(),
        Unsupported::OutOfScope("parametric_equations: M2")
    );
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
    let problem = eq(Expr::pow(Expr::sym("x"), Expr::int(3)), Expr::int(0));
    assert_eq!(
        solve(&problem, &Opts::new()).unwrap_err(),
        Unsupported::OutOfScope("equation_degree_or_form: M2")
    );
}

#[test]
fn non_polynomial_equation_is_out_of_scope() {
    let problem = eq(sqrt(2), Expr::sym("x"));
    assert_eq!(
        solve(&problem, &Opts::new()).unwrap_err(),
        Unsupported::OutOfScope("equation_degree_or_form: M2")
    );
}

#[test]
fn arithmetic_ignores_zero_free_symbols_for_equations() {
    let problem = eq(Expr::int(2), Expr::int(2));
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert!(matches!(solution.answer, Answer::Identity(_)));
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

#[test]
fn quadratic_factorable_roots() {
    let solution = run("{x^2-5x+6=0}").unwrap();
    assert_eq!(roots(&solution), vec![Expr::int(2), Expr::int(3)]);
}

#[test]
fn quadratic_factorable_has_two_methods() {
    let solution = run("{x^2-5x+6=0}").unwrap();
    assert_eq!(solution.method, MethodId::QuadraticFactoring);
    assert_eq!(solution.alternatives.len(), 1);
    assert_eq!(solution.alternatives[0].method, MethodId::QuadraticFormula);
}

#[test]
fn quadratic_factorable_solution_verifies() {
    let solution = run("{x^2-5x+6=0}").unwrap();
    assert!(passes(&solution));
    for alternative in &solution.alternatives {
        assert_eq!(alternative.answer, solution.answer);
    }
}

#[test]
fn quadratic_factorable_forced_formula() {
    let opts = Opts::new().with_method(MethodId::QuadraticFormula);
    let solution = solve(&expr("{x^2-5x+6=0}"), &opts).unwrap();
    assert_eq!(solution.method, MethodId::QuadraticFormula);
    assert_eq!(roots(&solution), vec![Expr::int(2), Expr::int(3)]);
}

#[test]
fn quadratic_factorable_forced_factoring() {
    let opts = Opts::new().with_method(MethodId::QuadraticFactoring);
    let solution = solve(&expr("{x^2-5x+6=0}"), &opts).unwrap();
    assert_eq!(solution.method, MethodId::QuadraticFactoring);
}

#[test]
fn quadratic_irrational_roots() {
    let solution = run("{x^2-2x-1=0}").unwrap();
    let expected = vec![
        Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), sqrt(2)])]),
        Expr::add(vec![Expr::int(1), sqrt(2)]),
    ];
    assert_eq!(roots(&solution), expected);
}

#[test]
fn quadratic_irrational_verifies() {
    let solution = run("{x^2-2x-1=0}").unwrap();
    assert!(passes(&solution));
    assert_eq!(solution.method, MethodId::QuadraticFormula);
    assert!(solution.alternatives.is_empty());
}

#[test]
fn quadratic_no_real_solution() {
    let solution = run("{x^2+1=0}").unwrap();
    assert_eq!(
        solution.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );
    assert_eq!(solution.method, MethodId::QuadraticFormula);
}

#[test]
fn quadratic_no_real_solution_verifies() {
    let solution = run("{x^2+1=0}").unwrap();
    assert!(passes(&solution));
}

#[test]
fn quadratic_no_solution_is_proved_by_final_step() {
    let solution = run("{x^2+1=0}").unwrap();
    assert_eq!(
        solution.steps.last().unwrap().obligation,
        math_core::ast::Obligation::NoSolutionProof
    );
}

#[test]
fn quadratic_double_root_has_multiplicity_two() {
    let solution = run("{x^2-2x+1=0}").unwrap();
    match &solution.answer {
        Answer::RootSet { roots, .. } => {
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, Expr::int(1));
            assert_eq!(roots[0].multiplicity, 2);
        }
        other => panic!("unexpected answer: {other:?}"),
    }
    assert!(passes(&solution));
}

#[test]
fn quadratic_is_deterministic() {
    let first = run("{x^2-5x+6=0}").unwrap();
    let second = run("{x^2-5x+6=0}").unwrap();
    assert_eq!(first, second);
}

#[test]
fn every_accepted_m1_example_passes_whole_solution_verify() {
    for input in [
        "{2+3}",
        "{frac({6},{8})}",
        "{2x+3=7}",
        "{x^2-5x+6=0}",
        "{x^2-2x-1=0}",
        "{x^2+1=0}",
    ] {
        let solution = run(input).unwrap();
        assert!(passes(&solution), "{input}");
    }
}

#[test]
fn linear_solution_chains_steps() {
    let solution = run("{2x+3=7}").unwrap();
    for pair in solution.steps.windows(2) {
        assert_eq!(pair[0].after, pair[1].before);
    }
}

#[test]
fn explicit_constant_identity_stays_verified() {
    let problem = eq(Expr::int(4), Expr::int(4));
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert!(passes(&solution));
}

#[test]
fn arithmetic_fraction_guard_is_tracked() {
    let solution = run("{frac({x},{x})}").unwrap();
    assert_eq!(solution.answer, Answer::Expr(Expr::int(1)));
    assert!(!solution.domain.constraints.is_empty());
    assert!(passes(&solution));
}
