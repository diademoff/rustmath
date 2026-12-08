//! End-to-end native mixed-fraction solving and display coverage.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, StepDetail, Unsupported};
use math_core::display_ast::{
    AtomKind, DisplayNode, DisplayNodeKind, DisplayOpts, expr_to_display, expr_to_display_with_opts,
};
use math_core::{Opts, Solution, StepKind, parse_protocol, solve, to_expr_for_solve, verify};

fn expr(input: &str) -> Expr {
    to_expr_for_solve(&parse_protocol(input).unwrap()).unwrap()
}

fn run(input: &str) -> Solution {
    solve(&expr(input), &Opts::new()).unwrap()
}

fn answer(answer: &Answer) -> Expr {
    match answer {
        Answer::Expr(expr) => expr.clone(),
        other => panic!("unexpected answer: {other:?}"),
    }
}

fn first_detail_line(solution: &Solution) -> Vec<Expr> {
    let detail = solution.steps[0].detail.as_ref().unwrap();
    let StepDetail::Calculations(lines) = detail else {
        panic!("expected calculation detail");
    };
    lines[0].chain.clone()
}

fn mixed_display(value: Expr, mixed_answers: bool) -> DisplayNodeKind {
    let opts = DisplayOpts {
        mixed_answers,
        ..DisplayOpts::default()
    };
    expr_to_display_with_opts(&value, opts).node
}

fn mixed_node(whole: &str, num: &str, den: &str) -> DisplayNodeKind {
    DisplayNodeKind::Mixed {
        whole: Box::new(DisplayNode::atom(AtomKind::Number, whole)),
        num: Box::new(DisplayNode::atom(AtomKind::Number, num)),
        den: Box::new(DisplayNode::atom(AtomKind::Number, den)),
    }
}

#[test]
fn basic_mixed_converts_with_full_chain() {
    let solution = run("{mfrac({2},{1},{3})}");
    assert_eq!(solution.steps[0].rule.as_str(), "arith_mixed_to_improper");
    assert_eq!(solution.steps[0].kind, StepKind::Transform);
    let chain = first_detail_line(&solution);
    assert_eq!(
        chain,
        vec![
            Expr::mixed(Expr::int(2), Expr::int(1), Expr::int(3)),
            Expr::mul(vec![
                Expr::add(vec![
                    Expr::mul(vec![Expr::int(2), Expr::int(3)]),
                    Expr::int(1)
                ]),
                Expr::pow(Expr::int(3), Expr::int(-1)),
            ]),
            Expr::mul(vec![
                Expr::add(vec![Expr::int(6), Expr::int(1)]),
                Expr::pow(Expr::int(3), Expr::int(-1)),
            ]),
            Expr::mul(vec![Expr::int(7), Expr::pow(Expr::int(3), Expr::int(-1))]),
        ]
    );
    assert_eq!(answer(&solution.answer), Expr::rat(7, 3));
    assert!(verify(&solution).passed());
    assert_eq!(solution.confidence, Confidence::Proved);
}

#[test]
fn negative_mixed_forms_evaluate_to_minus_seven_thirds() {
    for input in ["{-mfrac({2},{1},{3})}", "{mfrac({-2},{1},{3})}"] {
        let solution = run(input);
        assert_eq!(answer(&solution.answer), Expr::rat(-7, 3), "{input}");
        assert!(verify(&solution).passed(), "{input}");
    }
}

#[test]
fn mixed_addition_reaches_reduced_fraction() {
    let solution = run("{mfrac({2},{1},{3})+frac({1},{6})}");
    assert_eq!(solution.steps[0].rule.as_str(), "arith_mixed_to_improper");
    assert_eq!(answer(&solution.answer), Expr::rat(5, 2));
    assert!(verify(&solution).passed());
}

#[test]
fn mixed_multiplication_reaches_integer() {
    let solution = run("{mfrac({1},{1},{2})*mfrac({2},{2},{3})}");
    assert_eq!(answer(&solution.answer), Expr::int(4));
    assert!(verify(&solution).passed());
}

#[test]
fn mixed_linear_equation_converts_then_solves() {
    let solution = run("{mfrac({2},{1},{3})*x=7}");
    assert_eq!(solution.steps[0].rule.as_str(), "arith_mixed_to_improper");
    assert!(verify(&solution).passed());
    let rendered = match &solution.answer {
        Answer::RootSet { roots, .. } => roots
            .iter()
            .map(|root| root.expr.clone())
            .collect::<Vec<_>>(),
        Answer::Expr(expr) => vec![expr.clone()],
        other => panic!("unexpected answer: {other:?}"),
    };
    assert_eq!(rendered, vec![Expr::int(3)]);
}

#[test]
fn zero_mixed_denominator_is_rejected_cleanly() {
    assert_eq!(
        solve(&expr("{mfrac({2},{1},{0})}"), &Opts::new()).unwrap_err(),
        Unsupported::OutOfScope("division_by_zero")
    );
}

#[test]
fn mixed_display_respects_the_option() {
    assert_eq!(
        mixed_display(Expr::rat(7, 3), true),
        mixed_node("2", "1", "3")
    );
    assert!(matches!(
        mixed_display(Expr::rat(7, 3), false),
        DisplayNodeKind::Frac { .. }
    ));
    assert!(matches!(
        mixed_display(Expr::rat(-7, 3), true),
        DisplayNodeKind::Unary { .. }
    ));
    assert!(matches!(
        mixed_display(Expr::rat(2, 3), true),
        DisplayNodeKind::Frac { .. }
    ));
    assert!(matches!(
        mixed_display(Expr::rat(6, 3), true),
        DisplayNodeKind::Atom { .. }
    ));
    assert!(matches!(
        expr_to_display(&Expr::mixed(Expr::int(2), Expr::int(1), Expr::int(3))).node,
        DisplayNodeKind::Mixed { .. }
    ));
}
