//! End-to-end coverage for absolute and transcendental inequalities.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Interval, MethodId, Opts, Solution};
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
    assert!(
        matches!(solution.answer, Answer::NoSolution { .. }),
        "{input}"
    );
}

fn assert_all_reals(input: &str) {
    assert_intervals(input, &["(-inf, +inf)"]);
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
mod abs_cases {
    use super::*;

    interval_suite!(
        (abs_lt_two, "{abs({x})<2}", ["(-2, 2)"]),
        (abs_gt_three, "{abs({x})>3}", ["(-inf, -3)", "(3, +inf)"]),
        (abs_x_minus_one_le_two, "{abs({x-1})<=2}", ["[-1, 3]"]),
        (abs_x_minus_one_gt_x_minus_three, "{abs({x-1})>x-3}", ["(-inf, +inf)"]),
        (abs_two_x_le_abs_x_plus_two, "{abs({2x-1})<=abs({x+2})}", ["[-1/3, 3]"]),
        (abs_gt_zero, "{abs({x})>0}", ["(-inf, 0)", "(0, +inf)"]),
        (abs_le_zero, "{abs({x})<=0}", ["[0, 0]"]),
        (abs_linear_le, "{abs({2x-1})<=5}", ["[-2, 3]"]),
        (abs_ge_abs, "{abs({x})>=abs({x-2})}", ["[1, +inf)"]),
    );
    no_solution_suite!(
        (abs_lt_zero, "{abs({x})<0}"),
        (abs_le_negative, "{abs({x})<=-1}"),
    );
    all_reals_suite!(
        (abs_ge_zero, "{abs({x})>=0}"),
        (abs_gt_negative, "{abs({x})>-2}"),
    );

    #[test]
    fn abs_uses_abs_split_method() {
        assert_eq!(solve_ok("{abs({x})<2}").method, MethodId::InequalityAbsSplit);
    }

    #[test]
    fn abs_answer_ends_with_sign_proof() {
        let solution = solve_ok("{abs({x})<2}");
        assert!(matches!(
            solution.steps.last().map(|step| &step.obligation),
            Some(math_core::ast::Obligation::IntervalSignProof)
        ));
    }
}

#[rustfmt::skip]
mod transcendental_cases {
    use super::*;

    interval_suite!(
        (sqrt_lt_linear, "{root2({x+1})<x-1}", ["(3, +inf)"]),
        (sqrt_le_constant, "{root2({x})<=3}", ["[0, 9]"]),
        (sqrt_gt_constant, "{root2({x})>2}", ["(4, +inf)"]),
        (sqrt_mirrored_rhs, "{3>=root2({x})}", ["[0, 9]"]),
        (abs_mirrored_rhs, "{3<abs({x})}", ["(-inf, -3)", "(3, +inf)"]),
        (exp_lt_constant, "{2^x<8}", ["(-inf, 3)"]),
        (exp_mirrored_rhs, "{8<2^x}", ["(3, +inf)"]),
        (exp_half_base_lt, "{(1/2)^x<8}", ["(-3, +inf)"]),
        (exp_ge_constant, "{2^x>=8}", ["[3, +inf)"]),
        (log_ge_constant, "{log({x},{2})>=3}", ["[8, +inf)"]),
        (log_lt_constant, "{log({x},{2})<3}", ["(0, 8)"]),
        (ln_ge_zero, "{ln({x})>=0}", ["[1, +inf)"]),
        (log10_lt_one, "{log10({x})<1}", ["(0, 10)"]),
    );
    no_solution_suite!(
        (sqrt_lt_negative, "{root2({x})<-1}"),
        (exp_lt_non_positive, "{2^x<=0}"),
        (exp_e_le_zero, "{exp({x})<=0}"),
        (abs_mirrored_negative, "{-1>abs({x})}"),
    );
    all_reals_suite!(
        (exp_gt_negative, "{2^x>-1}"),
        (exp_e_gt_negative, "{exp({x})>-1}"),
        (exp_ge_zero, "{2^x>=0}"),
    );

    #[test]
    fn transcendental_uses_dedicated_method() {
        assert_eq!(solve_ok("{root2({x})<2}").method, MethodId::InequalityTranscendental);
        assert_eq!(solve_ok("{2^x<8}").method, MethodId::InequalityTranscendental);
    }

    #[test]
    fn radical_domain_guard_is_collected() {
        let solution = solve_ok("{root2({x+1})<x-1}");
        let x = math_core::ast::SymbolId::new("x");
        assert!(solution.domain.constraints.iter().any(|constraint| {
            matches!(constraint, math_core::ast::Constraint::NonNegative(expr) if expr.free_symbols().contains(&x))
        }));
    }

    #[test]
    fn log_domain_guard_is_collected() {
        let solution = solve_ok("{log({x},{2})>=3}");
        let x = math_core::ast::SymbolId::new("x");
        assert!(solution.domain.constraints.iter().any(|constraint| {
            matches!(constraint, math_core::ast::Constraint::Positive(expr) if expr.free_symbols().contains(&x))
        }));
    }

    #[test]
    fn linear_natural_log_transcendental_bounds_verify_and_reject_tamper() {
        for input in [
            "{ln({4*x-3})<=-2}",
            "{ln({2*x+7})>2}",
            "{ln({-2*x+5})<=1}",
            "{ln({-3*x+2})>=-1}",
        ] {
            let sol = solve_ok(input);
            let mut forged = sol.clone();
            if let math_core::ast::Answer::IntervalSet { intervals, .. } = &mut forged.answer {
                let first = intervals[0].clone();
                let swapped = math_core::ast::Interval::new(
                    math_core::ast::Bound::closed(math_core::ast::Expr::int(0)),
                    first.upper().clone(),
                )
                .unwrap();
                intervals[0] = swapped;
            }
            assert!(
                !math_core::verify(&forged).passed(),
                "tampered bound accepted for {input}"
            );
        }
    }

    #[test]
    fn radical_irrational_endpoints_and_two_sided_exp_log_inequalities_verify() {
        for input in [
            "{root2({x+5})>x-3}",
            "{root2({x+6})>=x-3}",
            "{2^(2*x-4)<=4^(x+5)}",
            "{2^(3*x+4)>4^(x-5)}",
            "{ln({5*x+6})<=ln({x+5})}",
            "{ln({4*x+5})>ln({x+7})}",
            "{abs({x-6})<=x-6}",
            "{abs({x-6})>=x-6}",
            "{abs({x-6})<=6-x}",
        ] {
            let sol = solve_ok(input);
            assert!(math_core::verify(&sol).passed(), "failed to verify {input}");
        }
        for empty in [
            "{2^(2*x-5)>=4^(x+1)}",
            "{ln({x+1})>ln({x+2})}",
            "{root2({x+1})>x+3}",
            "{abs({x-6})<x-6}",
        ] {
            let sol = solve_ok(empty);
            assert!(
                matches!(sol.answer, math_core::ast::Answer::NoSolution { .. }),
                "expected NoSolution for {empty}"
            );
            assert!(math_core::verify(&sol).passed(), "failed to verify {empty}");
        }
    }

    #[test]
    fn piecewise_linear_sum_of_abs_inequalities_solve_and_verify() {
        let sol = solve_ok("{abs({x-1})+abs({x+2})<5}");
        assert!(math_core::verify(&sol).passed());
        assert_eq!(sol.confidence, math_core::Confidence::Proved);
        let math_core::ast::Answer::IntervalSet { intervals, .. } = &sol.answer else {
            panic!("expected IntervalSet, got {:?}", sol.answer);
        };
        assert_eq!(intervals.len(), 1);
        assert_eq!(
            intervals[0],
            math_core::ast::Interval::new(
                math_core::ast::Bound::open(math_core::ast::Expr::int(-3)),
                math_core::ast::Bound::open(math_core::ast::Expr::int(2)),
            )
            .unwrap()
        );
        for input in [
            "{abs({x-1})<5-abs({x+2})}",
            "{2*abs({x-3})-abs({x+1})>=4}",
            "{abs({x-1})+abs({x+2})+abs({x-4})<=10}",
            "{abs({x-1})+abs({x+2})<2}",
            "{abs({abs({x-2})+abs({x+3})})<=9}",
        ] {
            let s = solve_ok(input);
            assert!(math_core::verify(&s).passed(), "failed to verify {input}");
            assert_eq!(s.confidence, math_core::Confidence::Proved, "{input}");
        }
        // Tampered endpoint on piecewise-linear abs sum must be rejected by verifier.
        let mut forged = sol;
        if let math_core::ast::Answer::IntervalSet { intervals, .. } = &mut forged.answer {
            intervals[0] = math_core::ast::Interval::new(
                math_core::ast::Bound::open(math_core::ast::Expr::int(-2)),
                math_core::ast::Bound::open(math_core::ast::Expr::int(2)),
            )
            .unwrap();
        }
        assert!(!math_core::verify(&forged).passed());
    }
}

#[test]
fn affine_log_abs_log_quad_exp_and_reciprocal_pi_inequalities_verify() {
    for input in [
        "{-ln({x})+2>=0}",
        "{log({abs({-x+1})},{2})<0}",
        "{log({abs({x-1})},{2})<0}",
        "{2^(x+2)+4^x-12>0}",
        "{-6*2^x+4^x+8<0}",
        "{-20*2^x+4^x+64<0}",
        "{-2^(x+2)+4^x+3>=0}",
        "{-2^(x+2)+4^x>0}",
        "{6*10^(-7*x+1)+10^(7*x-1)-5<=0}",
        "{(frac({\\pi},{2}))^((x-1)^2)<=(frac({2},{\\pi}))^(-5*x+x^2-5)}",
        "{(frac({1},{2}))^(x-5)<=2^x}",
    ] {
        let _ = solve_ok(input);
    }
    assert_eq!(
        display_intervals(&solve_ok("{(frac({1},{2}))^(x-5)<=2^x}")),
        vec!["[5/2, +inf)"]
    );
}

#[test]
fn piecewise_rational_and_quadratic_abs_inequalities_prove() {
    for (input, expected) in [
        ("{x^2-abs({x})-2<0}", vec!["(-2, 2)"]),
        ("{x^2-abs({x})>0}", vec!["(-inf, -1)", "(1, +inf)"]),
        ("{-x^2-abs({x})+6>0}", vec!["(-2, 2)"]),
        ("{(abs({x})-2)*(x-1)>=0}", vec!["[-2, 1]", "[2, +inf)"]),
        ("{abs({x})*(-2*x+1)>0}", vec!["(-inf, 0)", "(0, 1/2)"]),
        ("{x^2-abs({x-1})-1<=0}", vec!["[-2, 1]"]),
        (
            "{abs({x+3})-abs({2*x-1})<frac({x},{2})+1}",
            vec!["(-inf, -2/5)", "(2, +inf)"],
        ),
        ("{abs({frac({x^2},{2})+x+1})<1}", vec!["(-2, 0)"]),
        ("{frac({abs({x-13})},{(-9*x+x^2-52)})<=0}", vec!["(-4, 13)"]),
        (
            "{abs({frac({(2*x-1)},{(x-1)})})>2}",
            vec!["(3/4, 1)", "(1, +inf)"],
        ),
    ] {
        let sol = solve_ok(input);
        assert_eq!(display_intervals(&sol), expected, "{input}");
    }
}
