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
fn quadratic_factorable_roots() {
    let solution = run("{x^2-5x+6=0}").unwrap();
    assert_eq!(roots(&solution), vec![Expr::int(2), Expr::int(3)]);
}

#[test]
fn quadratic_factorable_has_four_methods() {
    let solution = run("{x^2-5x+6=0}").unwrap();
    assert_eq!(solution.method, MethodId::QuadraticFactoring);
    assert_eq!(solution.alternatives.len(), 3);
    assert_eq!(solution.alternatives[0].method, MethodId::QuadraticFormula);
    assert_eq!(solution.alternatives[1].method, MethodId::QuadraticVieta);
    assert_eq!(
        solution.alternatives[2].method,
        MethodId::QuadraticCompletingSquare
    );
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
    assert_eq!(solution.alternatives.len(), 1);
    assert_eq!(
        solution.alternatives[0].method,
        MethodId::QuadraticCompletingSquare
    );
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
fn common_radical_factor_quadratic_and_abs_verify() {
    let quad =
        run("{-frac({13*x},{root2({3})})-frac({7*x^2},{root2({3})})-frac({2},{root2({3})})=0}")
            .unwrap();
    assert!(passes(&quad));
    assert!(matches!(quad.answer, Answer::RootSet { ref roots, .. } if roots.len() == 2));

    let empty =
        run("{frac({7*x},{root2({3})})-frac({10*x^2},{root2({3})})-frac({23},{root2({3})})=0}")
            .unwrap();
    assert!(passes(&empty));
    assert!(matches!(empty.answer, Answer::NoSolution { .. }));

    let abs_eq =
        run("{abs({frac({x},{root2({3})})-frac({13},{root2({3})})})=frac({1},{root2({3})})}")
            .unwrap();
    assert!(passes(&abs_eq));
    match &abs_eq.answer {
        Answer::RootSet { roots, .. } => {
            assert_eq!(roots.len(), 2);
            assert_eq!(roots[0].expr, Expr::int(12));
            assert_eq!(roots[1].expr, Expr::int(14));
        }
        other => panic!("unexpected answer: {other:?}"),
    }
}
