//! Textbook step witnesses for symbolic trig identities, exact values and
//! multi-step derivatives.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Constraint, Expr, MethodId, StepDetail, SubProofRole};
use math_core::verify::fixtures::verify_trig_equiv;
use math_core::{Opts, canon, parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn same(actual: &Expr, expected: &Expr) -> bool {
    verify_trig_equiv(actual, expected)
        || matches!((canon(actual), canon(expected)), (Ok(left), Ok(right)) if left == right)
}

fn answer(solution: &math_core::ast::Solution) -> Expr {
    match &solution.answer {
        Answer::Expr(value) => value.clone(),
        other => panic!("expected expression answer, got {other:?}"),
    }
}

fn assert_steps(solution: &math_core::ast::Solution, min: usize) {
    assert!(
        solution.steps.len() >= min,
        "expected at least {min} steps, got {}",
        solution.steps.len()
    );
    for step in &solution.steps {
        assert!(
            step.before != step.after
                && math_core::display_ast::expr_to_display(&step.before)
                    != math_core::display_ast::expr_to_display(&step.after),
            "transform no-op in {:?}",
            step.rule
        );
    }
}

fn solve_verified(input: &str, opts: &Opts) -> math_core::ast::Solution {
    let solution = solve(&expr(input), opts).unwrap();
    assert!(
        verify(&solution).passed(),
        "verification failed for {input}"
    );
    assert_eq!(solution.confidence, math_core::ast::Confidence::Proved);
    assert_steps(&solution, 1);
    solution
}

fn trig_case(input: &str, expected: &str) {
    let solution = solve_verified(input, &Opts::new());
    assert_eq!(solution.method, MethodId::TrigStandard, "{input}");
    assert!(same(&answer(&solution), &expr(expected)), "{input}");
}

#[test]
fn symbolic_identities_verify_with_pole_guards() {
    let cases = [
        ("{sin({x})^2+cos({x})^2}", "{1}"),
        ("{1+tan({x})^2}", "{frac({1},{cos({x})^2})}"),
        ("{sec({x})^2-tan({x})^2}", "{1}"),
        ("{cosh({x})^2-sinh({x})^2}", "{1}"),
        ("{sin({-x})}", "{-sin({x})}"),
        ("{cos({-x})}", "{cos({x})}"),
        ("{sin({frac({pi},{2})-x})}", "{cos({x})}"),
        ("{2*sin({x})*cos({x})}", "{sin({2*x})}"),
        ("{cos({x})^2-sin({x})^2}", "{cos({2*x})}"),
    ];
    for (input, expected) in cases {
        trig_case(input, expected);
    }
    let tangent = solve_verified("{1+tan({x})^2}", &Opts::new());
    assert!(tangent.domain.constraints.iter().any(|constraint| {
        matches!(constraint, Constraint::NonZero(value)
            if *value == Expr::func(math_core::ast::FuncKind::Cos, vec![Expr::sym("x")]))
    }));
}

#[test]
fn exact_trig_values_have_no_noop_steps() {
    trig_case("{sin({frac({pi},{6})})+cos({frac({pi},{3})})}", "{1}");
    trig_case(
        "{sin({frac({7*pi},{6})})^2+cos({frac({7*pi},{6})})^2}",
        "{1}",
    );
    trig_case("{tan({frac({3*pi},{4})})}", "{-1}");
    trig_case("{sec({frac({pi},{3})})}", "{2}");
    trig_case("{csc({frac({pi},{4})})}", "{root2({2})}");
    trig_case("{asin({frac({1},{2})})}", "{frac({pi},{6})}");
    trig_case("{acos({-frac({root2({3})},{2})})}", "{frac({5*pi},{6})}");
    trig_case("{atan({1})}", "{frac({pi},{4})}");
    trig_case("{sinh({0})+cosh({0})}", "{1}");
}

#[test]
fn multi_step_first_derivatives_reach_textbook_depth() {
    let cases = [
        ("{derivation_diff({x},{6*x^3-9*x+4})}", "{18*x^2-9}"),
        (
            "{derivation_diff({x},{4*root2({x})-frac({3},{x^2})})}",
            "{frac({2},{root2({x})})+frac({6},{x^3})}",
        ),
        ("{derivation_diff({x},{(3*x^2+1)^5})}", "{30*x*(3*x^2+1)^4}"),
        (
            "{derivation_diff({x},{sin({4*x^2-1})})}",
            "{8*x*cos({4*x^2-1})}",
        ),
        (
            "{derivation_diff({x},{ln({x^2+1})})}",
            "{frac({2*x},{x^2+1})}",
        ),
        (
            "{derivation_diff({x},{x^2*sin({x})})}",
            "{2*x*sin({x})+x^2*cos({x})}",
        ),
        (
            "{derivation_diff({x},{frac({x^2+1},{x-3})})}",
            "{frac({x^2-6*x-1},{(x-3)^2})}",
        ),
        (
            "{derivation_diff({x},{x*\\e^(2*x)})}",
            "{\\e^(2*x)*(1+2*x)}",
        ),
        (
            "{derivation_diff({x},{atan({2*x})})}",
            "{frac({2},{1+4*x^2})}",
        ),
        (
            "{derivation_diff({x},{asin({x^2})})}",
            "{frac({2*x},{root2({1-(x^2)^2})})}",
        ),
        (
            "{derivation_diff({x},{cosh({3*x})+sinh({x})})}",
            "{3*sinh({3*x})+cosh({x})}",
        ),
    ];
    for (input, expected) in cases {
        let solution = match solve(&expr(input), &Opts::new()) {
            Ok(sol) => sol,
            Err(err) => panic!("failed on {input}: {err:?}"),
        };
        assert!(verify(&solution).passed(), "verify failed on {input}");
        assert_eq!(solution.method, MethodId::DerivStandard, "{input}");
        assert_steps(&solution, 2);
        assert!(same(&answer(&solution), &expr(expected)), "{input}");
        assert!(solution.steps.iter().any(|step| !step.args.is_empty()));
    }
}

#[test]
fn higher_order_derivatives_use_reduction_subproofs() {
    for (input, order, expected) in [
        ("{x^4-3*x^2+5*x}", 2, "{12*x^2-6}"),
        ("{sin({2*x})}", 3, "{-8*cos({2*x})}"),
        ("{\\e^(3*x)}", 2, "{9*\\e^(3*x)}"),
    ] {
        let solution = solve_verified(input, &Opts::new().with_deriv_order(order));
        assert_eq!(solution.method, MethodId::DerivHigherOrder, "{input}");
        assert_steps(&solution, usize::from(order));
        assert!(same(&answer(&solution), &expr(expected)), "{input}");
        let reductions = solution
            .steps
            .iter()
            .filter(|step| {
                matches!(
                    &step.detail,
                    Some(StepDetail::SubProof(proof))
                        if proof.role == SubProofRole::HigherOrderDeriv
                )
            })
            .count();
        assert_eq!(reductions, usize::from(order) - 1, "{input}");
    }
}

#[test]
fn unit_base_huge_exponent_and_inverse_trig_compositions_prove() {
    let huge = solve_verified("{1^(2^235423523)}", &Opts::new());
    assert!(same(&answer(&huge), &expr("{1}")));
    assert!(math_core::solve(&expr("{1^(frac({1},{0}))}"), &Opts::new()).is_err());
    let inv_cases = [
        (
            "{cos({asin({frac({2},{3})})})}",
            "{frac({root2({5})},{3})}",
            2,
        ),
        ("{cos({asin({frac({5},{13})})})}", "{frac({12},{13})}", 2),
        ("{tan({acos({frac({1},{3})})})}", "{2*root2({2})}", 2),
        ("{tan({acos({frac({-1},{3})})})}", "{-2*root2({2})}", 2),
        ("{acos({cos({7})})}", "{7-2*\\pi}", 1),
        ("{acos({sin({2})})}", "{2-frac({\\pi},{2})}", 2),
        ("{asin({sin({2})})}", "{\\pi-2}", 1),
    ];
    for (input, expected, min_steps) in inv_cases {
        let solution = solve_verified(input, &Opts::new());
        assert_steps(&solution, min_steps);
        assert!(
            same(&answer(&solution), &expr(expected)),
            "{input}: got {:?}",
            answer(&solution)
        );
    }
    assert!(math_core::solve(&expr("{cos({asin({2})})}"), &Opts::new()).is_err());
}

#[test]
fn rational_trig_identities_simplify_with_textbook_steps() {
    let cases = [
        (
            "{frac({cos({x})},{(sin({x})+1)})+frac({(sin({x})+1)},{cos({x})})}",
            "{frac({2},{cos({x})})}",
            1,
        ),
        (
            "{frac({1},{(-(tan({x}))^2+1)})+frac({1},{(-(cot({x}))^2+1)})}",
            "{1}",
            2,
        ),
        (
            "{frac({sec({x})},{sin({x})})-frac({sin({x})},{cos({x})})}",
            "{cot({x})}",
            3,
        ),
        (
            "{frac({cos({x})},{(-sin({x})+1)})-frac({cos({x})},{(sin({x})+1)})}",
            "{2*tan({x})}",
            2,
        ),
        (
            "{frac({cos({x})},{(sin({x})+1)})+frac({sin({x})},{cos({x})})}",
            "{frac({1},{cos({x})})}",
            1,
        ),
    ];
    for (input, expected, min_steps) in cases {
        let solution = solve_verified(input, &Opts::new());
        assert_eq!(solution.method, MethodId::TrigStandard, "{input}");
        assert_steps(&solution, min_steps);
        assert!(
            same(&answer(&solution), &expr(expected)),
            "{input}: got {:?}",
            answer(&solution)
        );
    }
}

#[test]
fn exact_trig_angle_sum_double_angle_and_twelfth_identities() {
    let cases = [
        (
            "{(sin({frac({\\pi},{8})}))^2-(cos({frac({\\pi},{8})}))^2}",
            "{-frac({root2({2})},{2})}",
        ),
        (
            "{sin({frac({\\pi},{12})})*cos({frac({\\pi},{12})})}",
            "{frac({1},{4})}",
        ),
        (
            "{-(sin({frac({\\pi},{12})}))^2+(cos({frac({\\pi},{12})}))^2}",
            "{frac({root2({3})},{2})}",
        ),
        (
            "{cos({frac({\\pi},{12})})}",
            "{frac({root2({6})+root2({2})},{4})}",
        ),
        ("{tan({frac({\\pi},{12})})}", "{2-root2({3})}"),
        (
            "{sin({frac({\\pi},{12})})-cos({frac({\\pi},{12})})}",
            "{-frac({root2({2})},{2})}",
        ),
        (
            "{sin({frac({7*\\pi},{180})})*cos({frac({37*\\pi},{180})})-sin({frac({83*\\pi},{180})})*sin({frac({37*\\pi},{180})})}",
            "{-frac({1},{2})}",
        ),
        (
            "{sin({frac({11*\\pi},{180})})*cos({frac({19*\\pi},{180})})+cos({frac({11*\\pi},{180})})*sin({frac({19*\\pi},{180})})}",
            "{frac({1},{2})}",
        ),
        (
            "{sin({frac({17*\\pi},{180})})*sin({frac({223*\\pi},{180})})+sin({frac({253*\\pi},{180})})*sin({frac({313*\\pi},{180})})}",
            "{frac({1},{2})}",
        ),
        (
            "{root2({3})*tan({frac({17*\\pi},{180})})*tan({frac({43*\\pi},{180})})+tan({frac({17*\\pi},{180})})+tan({frac({43*\\pi},{180})})}",
            "{root2({3})}",
        ),
        (
            "{atan({frac({5},{2})})+atan({frac({2},{5})})}",
            "{frac({\\pi},{2})}",
        ),
        ("{sin({x+y})*sin({x})+cos({x+y})*cos({x})}", "{cos({y})}"),
        (
            "{sin({x+y})*sin({x-y})-cos({x+y})*cos({x-y})}",
            "{-cos({2*x})}",
        ),
        ("{sin({x+frac({\\pi},{2})})}", "{cos({x})}"),
    ];
    for (input, expected) in cases {
        let solution = match solve(&expr(input), &Opts::new()) {
            Ok(sol) => sol,
            Err(err) => panic!("failed on {input}: {err:?}"),
        };
        assert!(verify(&solution).passed(), "verify failed on {input}");
        assert_eq!(solution.method, MethodId::TrigStandard, "{input}");
        assert!(
            same(&answer(&solution), &expr(expected)),
            "{input}: got {:?}",
            answer(&solution)
        );
    }
}
