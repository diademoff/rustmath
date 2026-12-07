//! M5-03 depth regressions: textbook intermediate steps for M1 and M2.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::*;
use math_core::verify::fixtures;
use math_core::{parse_protocol, solve, to_expr, verify};
fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}
fn solved(input: &str) -> Solution {
    solve(&expression(input), &Opts::default()).unwrap()
}
fn solved_with(input: &str, method: MethodId) -> Solution {
    solve(&expression(input), &Opts::default().with_method(method)).unwrap()
}
fn assert_proved(input: &str, solution: &Solution) {
    assert!(verify(solution).passed(), "{input}: {:?}", verify(solution));
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    for (index, step) in solution.steps.iter().enumerate() {
        assert_eq!(step.confidence, Confidence::Proved, "{input}: step {index}");
    }
}
fn assert_depth(input: &str, solution: &Solution, minimum: usize) {
    assert_proved(input, solution);
    assert!(
        solution.steps.len() >= minimum,
        "{input}: {} steps",
        solution.steps.len()
    );
}
fn root_set(roots: &[Expr]) -> Answer {
    fixtures::root_set(
        roots
            .iter()
            .map(|expr| fixtures::root(expr.clone(), 1))
            .collect(),
    )
}
fn sqrt(value: i64) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![Expr::int(value)])
}
fn surd(whole: i64, numer: i64, denom: i64, radicand: i64) -> Expr {
    let coefficient = Expr::rat(numer, denom);
    let term = if coefficient == Expr::int(1) {
        sqrt(radicand)
    } else {
        Expr::mul(vec![coefficient, sqrt(radicand)])
    };
    Expr::add(vec![Expr::int(whole), term])
}
macro_rules! depth {
    ($name:ident, $input:expr, $min:expr) => {
        #[test]
        fn $name() {
            let solution = solved($input);
            assert_depth($input, &solution, $min);
        }
    };
}
macro_rules! depth_roots {
    ($name:ident, $input:expr, $min:expr, $roots:expr) => {
        #[test]
        fn $name() {
            let solution = solved($input);
            assert_depth($input, &solution, $min);
            assert_eq!(solution.answer, root_set(&$roots));
        }
    };
}
const ADD: &str = "{frac({2},{3})+frac({5},{6})}";
const SUB: &str = "{frac({2},{3})-frac({5},{6})}";
const MUL: &str = "{frac({2},{3})*frac({5},{6})}";
const DIV: &str = "{frac({2},{3})/frac({5},{6})}";
const IRRATIONAL: &str = "{x^2-2x-1=0}";
depth!(fraction_addition_has_common_denominator_line, ADD, 3);
depth!(fraction_subtraction_has_common_denominator_line, SUB, 3);
depth!(fraction_multiplication_has_explicit_product_line, MUL, 3);
depth!(fraction_division_has_explicit_reciprocal_line, DIV, 3);
depth!(mixed_number_fraction_addition_is_unchanged, "{2/3+1}", 3);
depth_roots!(
    linear_standard_has_move_and_divide_steps,
    "{2x+3=7}",
    2,
    [Expr::int(2)]
);
depth_roots!(
    linear_both_sides_has_move_steps,
    "{3x-1=2x+4}",
    2,
    [Expr::int(5)]
);
depth_roots!(
    linear_parentheses_has_expansion_step,
    "{2(x+3)=14}",
    3,
    [Expr::int(4)]
);
depth_roots!(
    linear_fraction_coefficient_is_unchanged,
    "{frac({2x-1},{3})=frac({x+4},{2})}",
    3,
    [Expr::int(14)]
);
depth_roots!(
    linear_mixed_parentheses_is_unchanged,
    "{2(x+1)=3(x-2)+4}",
    2,
    [Expr::int(4)]
);
depth_roots!(
    quadratic_formula_has_full_depth,
    IRRATIONAL,
    3,
    [surd(1, -1, 1, 2), surd(1, 1, 1, 2)]
);
depth_roots!(
    quadratic_formula_scaled_removes_leading_coefficient,
    "{2x^2-4x-1=0}",
    3,
    [surd(1, -1, 2, 6), surd(1, 1, 2, 6)]
);
depth_roots!(
    quadratic_formula_shifted_is_unchanged,
    "{x^2+2x-1=0}",
    3,
    [surd(-1, -1, 1, 2), surd(-1, 1, 1, 2)]
);
depth_roots!(
    quadratic_factoring_has_factored_and_split_steps,
    "{x^2-5x+6=0}",
    2,
    [Expr::int(2), Expr::int(3)]
);
depth_roots!(
    quadratic_factoring_scaled_is_unchanged,
    "{6x^2-x-2=0}",
    2,
    [Expr::rat(-1, 2), Expr::rat(2, 3)]
);
depth_roots!(
    quadratic_factoring_difference_is_unchanged,
    "{x^2-4=0}",
    2,
    [Expr::int(-2), Expr::int(2)]
);
depth_roots!(
    absolute_equation_splits_into_cases,
    "{abs({x})=3}",
    2,
    [Expr::int(-3), Expr::int(3)]
);
depth_roots!(
    absolute_equation_case_step_is_implication,
    "{abs({x-1})=2x-5}",
    2,
    [Expr::int(4)]
);
depth_roots!(
    exponential_equation_has_injective_step,
    "{2^x=8}",
    2,
    [Expr::int(3)]
);
depth_roots!(
    logarithmic_equation_lifts_to_power,
    "{log({x},{2})=3}",
    3,
    [Expr::int(8)]
);
depth_roots!(
    logarithmic_equation_keeps_domain_filter,
    "{ln({x})+ln({x-3})=ln({4})}",
    2,
    [Expr::int(4)]
);
depth_roots!(
    radical_equation_raises_and_filters,
    "{root2({x})=3}",
    3,
    [Expr::int(9)]
);
depth_roots!(
    radical_equation_discards_extraneous_candidate,
    "{root2({x+1})=x-1}",
    3,
    [Expr::int(3)]
);
depth_roots!(
    rational_equation_clears_denominators,
    "{frac({x},{x-2})=3}",
    3,
    [Expr::int(3)]
);
depth_roots!(
    rational_equation_discards_pole,
    "{frac({x^2-1},{x-1})=0}",
    3,
    [Expr::int(-1)]
);
depth!(
    fraction_one_half_plus_one_third_has_common_denominator,
    "{frac({1},{2})+frac({1},{3})}",
    3
);
depth!(
    fraction_same_denominator_subtraction_is_unchanged,
    "{frac({3},{4})-frac({1},{4})}",
    3
);
depth!(
    fraction_one_half_times_four_fifths_is_unchanged,
    "{frac({1},{2})*frac({4},{5})}",
    3
);
depth_roots!(
    linear_three_x_both_sides_is_unchanged,
    "{5x+2=3x+10}",
    2,
    [Expr::int(4)]
);
depth_roots!(
    linear_fraction_coefficient_shift_is_unchanged,
    "{frac({x},{2})=5}",
    2,
    [Expr::int(10)]
);
depth!(
    quadratic_double_root_product_is_unchanged,
    "{x^2-6x+9=0}",
    2
);
depth_roots!(
    quadratic_large_factorization_is_unchanged,
    "{x^2+7x+12=0}",
    2,
    [Expr::int(-4), Expr::int(-3)]
);
depth_roots!(
    radical_zero_root_is_unchanged,
    "{root2({x})=0}",
    3,
    [Expr::int(0)]
);
depth_roots!(
    exponential_same_base_is_unchanged,
    "{3^x=81}",
    2,
    [Expr::int(4)]
);
depth_roots!(
    absolute_zero_case_is_unchanged,
    "{abs({x})=0}",
    2,
    [Expr::int(0)]
);
depth_roots!(
    rational_shifted_root_is_unchanged,
    "{frac({1},{x-1})=2}",
    3,
    [Expr::rat(3, 2)]
);
depth!(quadratic_perfect_square_is_unchanged, "{4x^2+4x+1=0}", 2);
depth_roots!(
    linear_negative_fraction_is_unchanged,
    "{frac({-2x},{5})=4}",
    2,
    [Expr::int(-10)]
);
depth_roots!(
    absolute_negative_shift_is_unchanged,
    "{abs({x+2})=5}",
    2,
    [Expr::int(-7), Expr::int(3)]
);
#[test]
fn quadratic_no_real_roots_keeps_proof() {
    let solution = solved("{x^2+1=0}");
    assert_depth("{x^2+1=0}", &solution, 2);
    assert_eq!(solution.answer, fixtures::no_solution(BaseSet::Real));
}
#[test]
fn quadratic_formula_shows_sqrt_and_roots() {
    let solution = solved(IRRATIONAL);
    let step = solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == "quad_formula_two_real")
        .expect("formula step");
    assert_eq!(step.args, vec![surd(1, 1, 1, 2), surd(1, -1, 1, 2)]);
    assert_eq!(
        solution.answer,
        root_set(&[surd(1, -1, 1, 2), surd(1, 1, 1, 2)])
    );
}
#[test]
fn quadratic_factoring_zero_product_step_names_factors() {
    let solution = solved_with("{x^2-5x+6=0}", MethodId::QuadraticFactoring);
    let step = solution.steps.last().expect("zero-product step");
    assert_eq!(step.rule.as_str(), "quad_zero_product");
    assert!(matches!(
        step.detail.as_ref(),
        Some(StepDetail::CaseSplit {
            kind: CaseSplitKind::ZeroProduct { multiplicities },
            ..
        }) if multiplicities == &[1, 1]
    ));
}
#[test]
fn absolute_two_sided_split_is_unchanged() {
    let input = "{abs({2x-1})=abs({x+3})}";
    let solution = solved(input);
    assert_depth(input, &solution, 2);
    assert_eq!(solution.answer, root_set(&[Expr::int(4), Expr::rat(-2, 3)]));
}
#[test]
fn every_m1_m2_method_emits_two_or_more_steps() {
    let cases = [
        (ADD, MethodId::ArithmeticStandard),
        ("{2x+3=7}", MethodId::LinearStandard),
        ("{x^2-5x+6=0}", MethodId::QuadraticFactoring),
        (IRRATIONAL, MethodId::QuadraticFormula),
        ("{frac({x},{x-2})=3}", MethodId::RationalEqStandard),
        ("{root2({x})=3}", MethodId::RadicalEqIsolateSquare),
        ("{2^x=8}", MethodId::ExponentialEqStandard),
        ("{log({x},{2})=3}", MethodId::LogarithmicEqStandard),
        ("{abs({x})=3}", MethodId::AbsoluteEqSplit),
        ("{2x+3<7}", MethodId::InequalityLinear),
        ("{x^2-5x+6>0}", MethodId::InequalitySignChart),
    ];
    for (input, method) in cases {
        let minimum = if method == MethodId::InequalitySignChart {
            1
        } else {
            2
        };
        assert_depth(input, &solved_with(input, method), minimum);
    }
}
#[test]
fn linear_division_step_identifies_coefficient() {
    let solution = solved("{6x=4}");
    let step = solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == "divide_leading_coeff")
        .expect("division step");
    assert!(step.args.contains(&Expr::int(6)));
}
