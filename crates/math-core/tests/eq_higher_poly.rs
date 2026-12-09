//! Higher-degree polynomial equation coverage for M2-08.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Confidence, Expr, MethodId, Obligation, Opts, Solution, Unsupported,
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

fn root(degree: i64, radicand: i64) -> Expr {
    Expr::root(num(degree), num(radicand))
}

fn neg(expr: Expr) -> Expr {
    Expr::mul(vec![num(-1), expr])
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

#[test]
fn cubic_with_three_rational_roots() {
    assert_roots("{x^3-6*x^2+11*x-6=0}", &[num(1), num(2), num(3)]);
}

#[test]
fn biquadratic_has_four_rational_roots() {
    assert_roots("{x^4-5*x^2+4=0}", &[num(-2), num(-1), num(1), num(2)]);
}

#[test]
fn odd_binomial_uses_a_cube_root() {
    assert_roots("{x^3=2}", &[root(3, 2)]);
}

#[test]
fn odd_binomial_negative_constant() {
    assert_roots("{x^3=-8}", &[num(-2)]);
}

#[test]
fn odd_binomial_positive_cube() {
    assert_roots("{x^3+27=0}", &[num(-3)]);
}

#[test]
fn fifth_power_binomial() {
    assert_roots("{x^5=32}", &[num(2)]);
}

#[test]
fn even_binomial_positive_constant() {
    assert_roots("{x^4=16}", &[num(-2), num(2)]);
}

#[test]
fn even_binomial_two_radical_roots() {
    assert_roots("{x^4=2}", &[neg(root(4, 2)), root(4, 2)]);
}

#[test]
fn sixth_power_binomial() {
    assert_roots("{x^6=64}", &[num(-2), num(2)]);
}

#[test]
fn even_binomial_negative_constant_has_no_root() {
    assert_no_solution("{x^4=-2}");
    assert_no_solution("{x^4=-16}");
}

#[test]
fn biquadratic_with_surd_roots() {
    assert_roots("{x^4-3*x^2+2=0}", &[neg(sqrt(2)), num(-1), num(1), sqrt(2)]);
}

#[test]
fn quartic_with_repeated_roots() {
    assert_roots("{x^4+2*x^3-x^2-2*x=0}", &[num(-2), num(-1), num(0), num(1)]);
}

#[test]
fn cubic_double_root() {
    let solution = solve_ok("{x^3-3*x^2+3*x-1=0}");
    assert_eq!(roots(&solution), vec![num(1)]);
    match solution.answer {
        Answer::RootSet { roots, .. } => assert_eq!(roots[0].multiplicity, 3),
        other => panic!("expected roots, got {other:?}"),
    }
}

#[test]
fn irreducible_cubic_is_out_of_scope() {
    let error = solve(&expr("{x^3-x-1=0}"), &Opts::new()).unwrap_err();
    assert_eq!(
        error,
        Unsupported::OutOfScope("irreducible_high_degree_poly")
    );
}

#[test]
fn irreducible_quintic_is_out_of_scope() {
    let error = solve(&expr("{x^5-x-1=0}"), &Opts::new()).unwrap_err();
    assert_eq!(
        error,
        Unsupported::OutOfScope("irreducible_high_degree_poly")
    );
}

#[test]
fn polynomials_without_real_roots_are_proved_empty() {
    assert_no_solution("{x^4+1=0}");
    assert_no_solution("{x^4+3*x^2+2=0}");
    assert_no_solution("{(x^2+1)*(x^2+2)=0}");
}

#[test]
fn higher_poly_method_and_obligation() {
    let solution = solve_ok("{x^3-6*x^2+11*x-6=0}");
    assert_eq!(solution.method, MethodId::HigherPolyRationalRoots);
    let last = solution.steps.last().expect("answer step");
    assert!(matches!(last.obligation, Obligation::DomainFilter { .. }));
}

#[test]
fn odd_binomial_records_an_injective_odd_root_step() {
    let solution = solve_ok("{x^3=2}");
    assert!(solution.steps.iter().any(|step| matches!(
        step.obligation,
        Obligation::ApplyInjective {
            kind: math_core::ast::InjectiveKind::OddRoot
        }
    )));
}

#[test]
fn higher_poly_roots_are_sorted_and_complete() {
    let solution = solve_ok("{x^4-5*x^2+4=0}");
    match solution.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => {
            assert_eq!(completeness, math_core::ast::Completeness::Complete);
            assert!(roots.windows(2).all(|pair| pair[0].expr < pair[1].expr));
        }
        other => panic!("expected roots, got {other:?}"),
    }
}

#[test]
fn non_monic_binomial_extracts_exact_root() {
    assert_roots("{2*x^3-16=0}", &[num(2)]);
    let expected =
        math_core::canon::canon(&Expr::root(Expr::int(3), expr("{frac({3},{2})}"))).unwrap();
    assert_roots("{2*x^3-3=0}", &[expected]);
}

#[test]
fn biquadratic_nested_radical_roots_verify_and_reject_tamper() {
    for (input, expected_count) in [("{x^4+5*x^2-3=0}", 2usize), ("{x^4-4*x^2+2=0}", 4usize)] {
        let sol = solve_ok(input);
        match &sol.answer {
            Answer::RootSet { roots, .. } => assert_eq!(roots.len(), expected_count),
            other => panic!("expected roots for {input}, got {other:?}"),
        }
        let mut forged = sol.clone();
        if let Answer::RootSet { roots, .. } = &mut forged.answer {
            roots[0].expr = Expr::add(vec![roots[0].expr.clone(), num(1)]);
        }
        assert!(!math_core::verify(&forged).passed());
    }
}
