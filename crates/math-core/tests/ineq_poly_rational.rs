//! End-to-end inequality coverage for linear, polynomial and rational forms.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, Expr, Interval, MethodId, Obligation, Opts, Solution, StepDetail,
    Unsupported,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_ok(input: &str) -> Solution {
    let solution = solve(&expression(input), &Opts::default()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn display_intervals(solution: &Solution) -> Vec<String> {
    match &solution.answer {
        Answer::IntervalSet { intervals, .. } => {
            intervals.iter().map(Interval::to_string).collect()
        }
        Answer::NoSolution { .. } => vec!["NoSolution".to_string()],
        other => panic!("unexpected answer: {other:?}"),
    }
}

fn assert_intervals(input: &str, expected: &[&str]) {
    let solution = solve_ok(input);
    let expected = expected
        .iter()
        .map(|value| (*value).to_string())
        .collect::<Vec<_>>();
    assert_eq!(display_intervals(&solution), expected, "{input}");
}

fn assert_no_solution(input: &str) {
    let solution = solve_ok(input);
    assert_eq!(
        solution.answer,
        Answer::NoSolution {
            base_set: math_core::ast::BaseSet::Real
        },
        "{input}"
    );
    assert!(matches!(
        solution.steps.last().map(|step| &step.obligation),
        Some(Obligation::NoSolutionProof)
    ));
}

fn assert_all_reals(input: &str) {
    assert_intervals(input, &["(-inf, +inf)"]);
}

fn assert_method(input: &str, method: MethodId) {
    let solution = solve_ok(input);
    assert_eq!(solution.method, method, "{input}");
}

#[rustfmt::skip]
macro_rules! interval_suite {
    ($(($name:ident, $input:literal, [$($expected:literal),* $(,)?])),+ $(,)?) => {
        $(#[test] fn $name() { assert_intervals($input, &[$($expected),*]); })+
    };
}
#[rustfmt::skip]
macro_rules! no_solution_suite {
    ($(($name:ident, $input:literal)),+ $(,)?) => {
        $(#[test] fn $name() { assert_no_solution($input); })+
    };
}
#[rustfmt::skip]
macro_rules! all_reals_suite {
    ($(($name:ident, $input:literal)),+ $(,)?) => {
        $(#[test] fn $name() { assert_all_reals($input); })+
    };
}

#[rustfmt::skip]
mod cases {
    use super::*;

    interval_suite!(
        (linear_isolate, "{2x+1<5}", ["(-inf, 2)"]),
        (linear_flip_negative, "{-2x<4}", ["(-2, +inf)"]),
        (linear_ge, "{x>=3}", ["[3, +inf)"]),
        (linear_le, "{3x<=6}", ["(-inf, 2]"]),
        (linear_neq, "{x!=2}", ["(-inf, 2)", "(2, +inf)"]),
        (linear_gt, "{x+3>5}", ["(2, +inf)"]),
        (linear_negative_ge, "{-3x+6<=0}", ["[2, +inf)"]),
        (linear_scaled_lt, "{5x<5}", ["(-inf, 1)"]),
        (linear_neq_zero, "{x!=0}", ["(-inf, 0)", "(0, +inf)"]),
        (linear_negative_neq, "{-x!=2}", ["(-inf, -2)", "(-2, +inf)"]),
        (linear_ge_zero, "{x>=0}", ["[0, +inf)"]),
        (quad_between, "{x^2-5x+6<0}", ["(2, 3)"]),
        (quad_outside, "{x^2-5x+6>0}", ["(-inf, 2)", "(3, +inf)"]),
        (quad_closed, "{x^2-5x+6<=0}", ["[2, 3]"]),
        (quad_surd, "{x^2-2x-1<0}", ["(1 - sqrt(2), 1 + sqrt(2))"]),
        (quad_surd_closed, "{x^2-2x-1<=0}", ["[1 - sqrt(2), 1 + sqrt(2)]"]),
        (quad_double_gt, "{(x-1)^2>0}", ["(-inf, 1)", "(1, +inf)"]),
        (quad_double_le, "{(x-1)^2<=0}", ["[1, 1]"]),
        (quad_double_ge_all, "{x^2-2x+1>=0}", ["(-inf, +inf)"]),
        (quad_difference, "{x^2-4<0}", ["(-2, 2)"]),
        (quad_difference_outside, "{x^2-4>=0}", ["(-inf, -2]", "[2, +inf)"]),
        (quad_neq, "{x^2-5x+6!=0}", ["(-inf, 2)", "(2, 3)", "(3, +inf)"]),
        (quad_scaled, "{2x^2-8<=0}", ["[-2, 2]"]),
        (quad_roots_plus_minus, "{x^2-9>0}", ["(-inf, -3)", "(3, +inf)"]),
        (quad_double_singleton, "{x^2-6x+9<=0}", ["[3, 3]"]),
        (cubic_positive, "{x^3-6x^2+11x-6>0}", ["(1, 2)", "(3, +inf)"]),
        (cubic_negative, "{x^3-6x^2+11x-6<0}", ["(-inf, 1)", "(2, 3)"]),
        (cubic_closed, "{x^3-6x^2+11x-6<=0}", ["(-inf, 1]", "[2, 3]"]),
        (cubic_three_roots, "{x^3-x>0}", ["(-1, 0)", "(1, +inf)"]),
        (quartic_closed, "{x^4-5x^2+4<=0}", ["[-2, -1]", "[1, 2]"]),
        (quartic_outside, "{x^4-5x^2+4>0}", ["(-inf, -2)", "(-1, 1)", "(2, +inf)"]),
        (quartic_inside_open, "{x^4-5x^2+4<0}", ["(-2, -1)", "(1, 2)"]),
        (quartic_ge, "{x^4-5x^2+4>=0}", ["(-inf, -2]", "[-1, 1]", "[2, +inf)"]),
        (quartic_neq, "{x^4-5x^2+4!=0}", ["(-inf, -2)", "(-2, -1)", "(-1, 1)", "(1, 2)", "(2, +inf)"]),
        (rational_lt, "{1/(x-1)<2}", ["(-inf, 1)", "(3/2, +inf)"]),
        (rational_gt, "{1/(x-1)>2}", ["(1, 3/2)"]),
        (rational_ge, "{1/(x-1)>=2}", ["(1, 3/2]"]),
        (rational_le, "{1/(x-1)<=2}", ["(-inf, 1)", "[3/2, +inf)"]),
        (rational_x_over_gt, "{x/(x-2)>3}", ["(2, 3)"]),
        (rational_x_over_lt, "{x/(x-2)<3}", ["(-inf, 2)", "(3, +inf)"]),
        (rational_x_over_ge, "{x/(x-2)>=3}", ["(2, 3]"]),
        (rational_pole_closed_root, "{(x-1)/(x+1)>=0}", ["(-inf, -1)", "[1, +inf)"]),
        (rational_negative, "{(x-1)/(x+1)<0}", ["(-1, 1)"]),
        (rational_negative_closed, "{(x-1)/(x+1)<=0}", ["(-1, 1]"]),
        (rational_positive, "{(x-1)/(x+1)>0}", ["(-inf, -1)", "(1, +inf)"]),
        (rational_cancelled_pole, "{(x^2-1)/(x-1)>=0}", ["[-1, 1)", "(1, +inf)"]),
        (rational_cancelled_positive, "{(x^2-1)/(x-1)>0}", ["(-1, 1)", "(1, +inf)"]),
        (rational_cancelled_le, "{(x^2-1)/(x-1)<=0}", ["(-inf, -1]"]),
        (rational_neq, "{1/(x-1)!=0}", ["(-inf, 1)", "(1, +inf)"]),
        (rational_double_singleton, "{(x-1)^2/(x^2+1)<=0}", ["[1, 1]"]),
        (rational_identity_guard, "{(x-1)/(x-1)>=0}", ["(-inf, 1)", "(1, +inf)"]),
    );

    no_solution_suite!(
        (linear_constant_false, "{0x-1>0}"),
        (linear_constant_false_lt, "{0x+1<0}"),
        (linear_constant_neq, "{0x+0!=0}"),
        (quad_always_false, "{x^2+1<0}"),
        (quad_no_roots, "{x^2+4<0}"),
        (quad_double_lt, "{(x-1)^2<0}"),
        (quad_double_negative, "{x^2-6x+9<0}"),
        (rational_always_false, "{1/(x^2+1)<0}"),
        (rational_double_negative, "{(x-1)^2/(x^2+1)<0}"),
    );

    all_reals_suite!(
        (linear_constant_true, "{0x+2>0}"),
        (linear_constant_true_ge, "{0x+1>=0}"),
        (linear_constant_true_le, "{0x-1<=0}"),
        (linear_constant_zero, "{0x+0>=0}"),
        (quad_always_true, "{x^2+1>0}"),
        (quad_always_true_ge, "{x^2+4>0}"),
        (rational_always_true, "{1/(x^2+1)>0}"),
    );

    #[test]
    fn linear_method_is_selected() {
        assert_method("{2x+1<5}", MethodId::InequalityLinear);
    }

    #[test]
    fn polynomial_method_is_selected() {
        assert_method("{x^2-5x+6<0}", MethodId::InequalitySignChart);
    }

    #[test]
    fn rational_method_is_selected() {
        assert_method("{1/(x-1)<2}", MethodId::InequalitySignChart);
    }

    #[test]
    fn isolate_emits_preserving_obligation() {
        let solution = solve_ok("{2x+1<5}");
        assert!(solution.steps.iter().any(|step| matches!(
            &step.obligation,
            Obligation::InequalityPreserved {
                scale: Some(_),
                flipped: false
            }
        )));
    }

    #[test]
    fn negative_coefficient_emits_flip_obligation() {
        let solution = solve_ok("{-2x<4}");
        assert!(solution.steps.iter().any(|step| matches!(
            &step.obligation,
            Obligation::InequalityPreserved {
                scale: Some(_),
                flipped: true
            }
        )));
    }

    #[test]
    fn interval_answer_ends_with_sign_proof() {
        let solution = solve_ok("{x^2-5x+6<0}");
        assert_eq!(
            solution.steps.last().map(|step| &step.obligation),
            Some(&Obligation::IntervalSignProof)
        );
    }

    #[test]
    fn rational_domain_guards_are_collected() {
        let solution = solve_ok("{(x^2-1)/(x-1)>=0}");
        let x = math_core::ast::SymbolId::new("x");
        assert!(solution.domain.constraints.iter().any(|constraint| {
            matches!(constraint, math_core::ast::Constraint::NonZero(expr) if expr.free_symbols().contains(&x))
        }));
    }

    #[test]
    fn unsupported_transcendental_inequality_is_rejected() {
        let result = solve(&expression("{root2({x})+x<2}"), &Opts::default());
        assert!(matches!(result, Err(Unsupported::OutOfScope(_))));
    }

    #[test]
    fn cross_field_quadratic_surd_inequality_verifies() {
        let sol = solve_ok("{(x^2-2)*(x^2-3)<0}");
        assert_eq!(display_intervals(&sol).len(), 2);
    }

    #[test]
    fn higher_degree_double_root_all_reals_and_empty_verify() {
        assert_intervals("{(x-1)^2*(x^2+1)>=0}", &["(-inf, +inf)"]);
        assert_no_solution("{(x-1)^2*(x-2)^2<0}");
    }

    #[test]
    fn linear_normalization_step_commits_with_inequality_preserved() {
        let sol = solve_ok("{1+x<3}");
        assert!(!sol.steps.is_empty());
        assert_eq!(display_intervals(&sol), vec!["(-inf, 2)".to_string()]);
    }

    #[test]
    fn constant_symbol_free_inequality_is_rejected_cleanly() {
        let err = solve(&expression("{2<3}"), &Opts::default()).unwrap_err();
        assert_eq!(err, Unsupported::OutOfScope("constant_inequality"));
    }

    #[test]
    fn terminal_inequalities_carry_verified_sign_charts() {
        for input in [
            "{(x+1)*(x-3)^2>0}",
            "{(x-2)^2<=0}",
            "{1/(x-1)<2}",
            "{abs({x-1})<2}",
            "{abs({x-1})<=2}",
            "{abs({x})>2}",
            "{root2({x+3})<2}",
            "{ln({x-1})>0}",
        ] {
            let expr = expression(input);
            let (solution, report) =
                math_core::solve_with_report(&expr, &Opts::default()).expect("solve");
            assert!(report.passed(), "{input} failed verification");
            for step in &solution.steps {
                if step.kind == math_core::ast::StepKind::Transform {
                    assert_ne!(step.before, step.after, "{input} transform no-op");
                    assert_ne!(
                        math_core::display_ast::expr_to_display(&step.before),
                        math_core::display_ast::expr_to_display(&step.after),
                        "{input} visual no-op"
                    );
                }
            }
            let detail = &solution.steps.last().and_then(|step| step.detail.as_ref());
            let Some(StepDetail::SignChart {
                points, intervals, ..
            }) = detail
            else {
                panic!("{input} must carry a sign chart");
            };
            assert_eq!(intervals.len(), points.len() + 1, "{input}");
            assert!(intervals.iter().all(|interval| interval.test_point.is_some()));
        }
        // Scaled parametric linear inequality must simplify and verify cleanly.
        let scaled = expression("{2*a*x<=6}");
        let opts = Opts::default().with_target_var(math_core::ast::SymbolId::new("x"));
        let (sol, rep) = math_core::solve_with_report(&scaled, &opts).expect("scaled param ineq");
        assert!(rep.passed(), "scaled parametric inequality failed verify");
        assert!(matches!(sol.answer, math_core::ast::Answer::Conditional { .. }));
    }
}
