//! M4-10 end-to-end ODE coverage through `solve` and `verify`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Completeness, Confidence, Expr, FuncKind, MathConst, OdeForm, OdeSolution, Opts, RelOp,
    Solution, SymbolId, Unsupported,
};
use math_core::{solve, verify};

fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn sym(name: &str) -> Expr {
    Expr::sym(name)
}
fn sid(name: &str) -> SymbolId {
    SymbolId::new(name)
}
fn x() -> Expr {
    sym("x")
}
fn y() -> Expr {
    sym("y")
}
fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
fn pow(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}
fn div(num: Expr, den: Expr) -> Expr {
    mul(vec![num, pow(den, i(-1))])
}
fn neg(expr: Expr) -> Expr {
    mul(vec![i(-1), expr])
}
fn e() -> Expr {
    Expr::constant(MathConst::E)
}
fn exp(arg: Expr) -> Expr {
    pow(e(), arg)
}
fn sin(arg: Expr) -> Expr {
    Expr::func(FuncKind::Sin, vec![arg])
}
fn cos(arg: Expr) -> Expr {
    Expr::func(FuncKind::Cos, vec![arg])
}
fn dx(order: u8) -> Expr {
    Expr::deriv(y(), Some(sid("x")), order)
}
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn system(items: Vec<Expr>) -> Expr {
    Expr::system(items)
}

fn solve_ok(problem: &Expr) -> Solution {
    let solution = solve(problem, &Opts::new()).unwrap();
    assert!(
        verify(&solution).passed(),
        "verification failed for {problem}"
    );
    assert_eq!(solution.confidence, Confidence::Proved);
    solution
}
fn ode(solution: &Solution) -> &OdeSolution {
    match &solution.answer {
        Answer::Ode(value) => value,
        other => panic!("expected ODE answer, got {other:?}"),
    }
}
fn assert_ode(problem: &Expr, form: OdeForm, completeness: Completeness) -> OdeSolution {
    let solution = solve_ok(problem);
    let value = ode(&solution).clone();
    assert_eq!(value.form, form);
    assert_eq!(value.completeness, completeness);
    value
}
fn rejected(problem: &Expr) -> Unsupported {
    solve(problem, &Opts::new()).unwrap_err()
}

macro_rules! ode_cases {
    ($($name:ident => $problem:expr, $form:expr, $complete:expr;)*) => {
        $(#[test]
        fn $name() {
            assert_ode(&$problem, $form, $complete);
        })*
    };
}

#[rustfmt::skip]
ode_cases! {
    separable_y_equals_y => eq(dx(1), y()), OdeForm::Explicit, Completeness::SoundOnly;
    separable_x_times_y => eq(dx(1), mul(vec![x(), y()])), OdeForm::Explicit, Completeness::SoundOnly;
    separable_pure_quadrature => eq(dx(1), mul(vec![i(2), x()])), OdeForm::Explicit, Completeness::SoundOnly;
    separable_square => eq(dx(1), pow(y(), i(2))), OdeForm::Explicit, Completeness::SoundOnly;
    separable_mixed_square => eq(dx(1), mul(vec![x(), pow(y(), i(2))])), OdeForm::Explicit, Completeness::SoundOnly;
    separable_scaled => eq(dx(1), mul(vec![i(3), y()])), OdeForm::Explicit, Completeness::SoundOnly;
    separable_shifted => eq(dx(1), mul(vec![add(vec![x(), i(1)]), y()])), OdeForm::Explicit, Completeness::SoundOnly;
    separable_cube => eq(dx(1), pow(y(), i(3))), OdeForm::Implicit, Completeness::SoundOnly;
    separable_negative => eq(dx(1), neg(y())), OdeForm::Explicit, Completeness::SoundOnly;
    separable_quadratic_factor => eq(dx(1), mul(vec![pow(x(), i(2)), y()])), OdeForm::Explicit, Completeness::SoundOnly;
    linear_exponential => eq(add(vec![dx(1), mul(vec![i(2), y()])]), exp(x())), OdeForm::Explicit, Completeness::Complete;
    linear_polynomial => eq(add(vec![dx(1), y()]), x()), OdeForm::Explicit, Completeness::Complete;
    linear_sine => eq(add(vec![dx(1), y()]), sin(x())), OdeForm::Explicit, Completeness::Complete;
    linear_cosine => eq(add(vec![dx(1), y()]), cos(x())), OdeForm::Explicit, Completeness::Complete;
    linear_variable_coefficient => eq(add(vec![dx(1), mul(vec![i(2), x(), y()])]), x()), OdeForm::Explicit, Completeness::Complete;
    linear_constant_forcing => eq(add(vec![dx(1), mul(vec![i(3), y()])]), i(2)), OdeForm::Explicit, Completeness::Complete;
    linear_double_exponential => eq( add(vec![dx(1), mul(vec![i(2), y()])]), exp(mul(vec![i(2), x()])) ), OdeForm::Explicit, Completeness::Complete;
    linear_square_forcing => eq(add(vec![dx(1), mul(vec![i(4), y()])]), pow(x(), i(2))), OdeForm::Explicit, Completeness::Complete;
    linear_sum_forcing => eq( add(vec![dx(1), y()]), add(vec![x(), exp(mul(vec![i(2), x()]))]) ), OdeForm::Explicit, Completeness::Complete;
    linear_scaled_forcing => eq( add(vec![dx(1), mul(vec![i(2), x(), y()])]), mul(vec![i(2), x()]) ), OdeForm::Explicit, Completeness::Complete;
    bernoulli_x_y_square => eq(add(vec![dx(1), y()]), mul(vec![x(), pow(y(), i(2))])), OdeForm::Explicit, Completeness::SoundOnly;
    bernoulli_exponential_square => eq( add(vec![dx(1), mul(vec![i(2), y()])]), mul(vec![exp(x()), pow(y(), i(2))]) ), OdeForm::Explicit, Completeness::SoundOnly;
    bernoulli_shifted_square => eq( add(vec![dx(1), y()]), mul(vec![add(vec![x(), i(1)]), pow(y(), i(2))]) ), OdeForm::Explicit, Completeness::SoundOnly;
    bernoulli_shifted_rhs => eq( add(vec![dx(1), y()]), mul(vec![add(vec![x(), i(2)]), pow(y(), i(2))]) ), OdeForm::Explicit, Completeness::SoundOnly;
    bernoulli_polynomial_square => eq( add(vec![dx(1), y()]), mul(vec![pow(x(), i(2)), pow(y(), i(2))]) ), OdeForm::Explicit, Completeness::SoundOnly;
    bernoulli_with_three => eq( add(vec![dx(1), mul(vec![i(3), y()])]), mul(vec![x(), pow(y(), i(2))]) ), OdeForm::Explicit, Completeness::SoundOnly;
    homogeneous_flagship => eq(dx(1), add(vec![div(y(), x()), div(x(), y())])), OdeForm::Implicit, Completeness::SoundOnly;
    homogeneous_square_ratio => eq(dx(1), div(pow(y(), i(2)), pow(x(), i(2)))), OdeForm::Implicit, Completeness::SoundOnly;
    homogeneous_swapped => eq(dx(1), add(vec![div(x(), y()), div(y(), x())])), OdeForm::Implicit, Completeness::SoundOnly;
    homogeneous_ratio_plus_square => eq( dx(1), add(vec![div(y(), x()), div(pow(y(), i(2)), pow(x(), i(2)))]) ), OdeForm::Implicit, Completeness::SoundOnly;
    exact_xy_square => eq( add(vec![ mul(vec![i(2), x(), y()]), mul(vec![pow(x(), i(2)), dx(1)]) ]), i(0) ), OdeForm::Implicit, Completeness::SoundOnly;
    exact_y_plus_xy => eq(add(vec![y(), mul(vec![x(), dx(1)])]), i(0)), OdeForm::Implicit, Completeness::SoundOnly;
    exact_circle => eq( add(vec![mul(vec![i(2), x()]), mul(vec![i(2), y(), dx(1)])]), i(0) ), OdeForm::Implicit, Completeness::SoundOnly;
    exact_xy_square_slope => eq( add(vec![pow(y(), i(2)), mul(vec![i(2), x(), y(), dx(1)])]), i(0) ), OdeForm::Implicit, Completeness::SoundOnly;
    exact_x_plus_y => eq(add(vec![x(), mul(vec![y(), dx(1)])]), i(0)), OdeForm::Implicit, Completeness::SoundOnly;
    exact_shifted => eq( add(vec![ mul(vec![i(2), x(), y()]), mul(vec![add(vec![pow(x(), i(2)), i(1)]), dx(1)]) ]), i(0) ), OdeForm::Implicit, Completeness::SoundOnly;
    second_distinct_roots => eq(add(vec![dx(2), neg(y())]), i(0)), OdeForm::Explicit, Completeness::Complete;
    second_roots_one_two => eq( add(vec![dx(2), mul(vec![i(-3), dx(1)]), mul(vec![i(2), y()])]), i(0) ), OdeForm::Explicit, Completeness::Complete;
    second_zero_and_minus_one => eq(add(vec![dx(2), dx(1)]), i(0)), OdeForm::Explicit, Completeness::Complete;
    second_double_zero => eq(dx(2), i(0)), OdeForm::Explicit, Completeness::Complete;
    second_double_minus_one => eq(add(vec![dx(2), mul(vec![i(2), dx(1)]), y()]), i(0)), OdeForm::Explicit, Completeness::Complete;
    second_imaginary_unit => eq(add(vec![dx(2), y()]), i(0)), OdeForm::Explicit, Completeness::Complete;
    second_complex_pair => eq( add(vec![dx(2), mul(vec![i(2), dx(1)]), mul(vec![i(5), y()])]), i(0) ), OdeForm::Explicit, Completeness::Complete;
    second_pure_frequency => eq(add(vec![dx(2), mul(vec![i(4), y()])]), i(0)), OdeForm::Explicit, Completeness::Complete;
    second_roots_plus_minus_two => eq(add(vec![dx(2), mul(vec![i(-4), y()])]), i(0)), OdeForm::Explicit, Completeness::Complete;
    second_poly_resonant_double => eq(dx(2), x()), OdeForm::Explicit, Completeness::Complete;
    second_poly_resonant_single => eq(add(vec![dx(2), dx(1)]), x()), OdeForm::Explicit, Completeness::Complete;
    second_poly_square => eq(dx(2), pow(x(), i(2))), OdeForm::Explicit, Completeness::Complete;
    second_poly_no_resonance => eq(add(vec![dx(2), y()]), x()), OdeForm::Explicit, Completeness::Complete;
    second_poly_shifted => eq(add(vec![dx(2), neg(y())]), add(vec![pow(x(), i(2)), i(1)])), OdeForm::Explicit, Completeness::Complete;
    second_exp_resonant => eq(add(vec![dx(2), neg(y())]), exp(x())), OdeForm::Explicit, Completeness::Complete;
    second_exp_nonresonant => eq(add(vec![dx(2), neg(y())]), exp(mul(vec![i(2), x()]))), OdeForm::Explicit, Completeness::Complete;
    second_exp_mixed => eq(add(vec![dx(2), y()]), exp(x())), OdeForm::Explicit, Completeness::Complete;
    second_exp_double_resonant => eq(add(vec![dx(2), mul(vec![i(-2), dx(1)]), y()]), exp(x())), OdeForm::Explicit, Completeness::Complete;
    second_exp_with_first_derivative => eq(add(vec![dx(2), dx(1)]), exp(x())), OdeForm::Explicit, Completeness::Complete;
    second_sin_resonant => eq(add(vec![dx(2), y()]), sin(x())), OdeForm::Explicit, Completeness::Complete;
    second_cos_resonant => eq(add(vec![dx(2), y()]), cos(x())), OdeForm::Explicit, Completeness::Complete;
    second_sin_nonresonant => eq(add(vec![dx(2), y()]), sin(mul(vec![i(2), x()]))), OdeForm::Explicit, Completeness::Complete;
    second_cos_nonresonant => eq(add(vec![dx(2), y()]), cos(mul(vec![i(2), x()]))), OdeForm::Explicit, Completeness::Complete;
    second_sin_no_resonance => eq(add(vec![dx(2), neg(y())]), sin(x())), OdeForm::Explicit, Completeness::Complete;
    second_cos_resonant_four => eq( add(vec![dx(2), mul(vec![i(4), y()])]), cos(mul(vec![i(2), x()])) ), OdeForm::Explicit, Completeness::Complete;
}

#[test]
fn supports_third_order() {
    let solution = solve(&eq(add(vec![dx(3), y()]), i(0)), &Opts::new()).expect("third order");
    assert!(verify(&solution).passed());
}
#[test]
fn supports_fourth_order() {
    let solution = solve(&eq(dx(4), i(0)), &Opts::new()).expect("fourth order");
    assert!(verify(&solution).passed());
}
#[test]
fn rejects_variable_coefficients() {
    assert!(matches!(
        rejected(&eq(add(vec![mul(vec![x(), dx(2)]), y()]), i(0))),
        Unsupported::OutOfScope("ode_variable_coefficients: M5")
    ));
}
#[test]
fn rejects_nonlinear_second_order() {
    assert!(matches!(
        rejected(&eq(add(vec![dx(2), pow(y(), i(2))]), i(0))),
        Unsupported::OutOfScope("ode_variable_coefficients: M5")
    ));
}
#[test]
fn rejects_ode_system() {
    let problem = system(vec![
        eq(add(vec![dx(1), y()]), i(0)),
        eq(add(vec![dx(1), x()]), i(0)),
    ]);
    assert!(matches!(
        rejected(&problem),
        Unsupported::OutOfScope("ode_systems_laplace_series: M5")
    ));
}
#[test]
fn rejects_bad_system_condition() {
    let problem = system(vec![eq(dx(1), y()), eq(x(), i(1))]);
    assert!(matches!(
        rejected(&problem),
        Unsupported::OutOfScope("ode_systems_laplace_series: M5")
    ));
}
#[test]
fn rejects_derivative_order_conflict() {
    let opts = Opts::new().with_deriv_order(1);
    assert!(solve(&eq(dx(1), y()), &opts).is_err());
}
#[test]
fn rejects_area_conflict() {
    let opts = Opts::new().with_area_mode(true);
    assert!(solve(&eq(dx(1), y()), &opts).is_err());
}
#[test]
fn rejects_method_mismatch() {
    let opts = Opts::new().with_method(math_core::MethodId::OdeSecondOrder);
    assert!(solve(&eq(dx(1), y()), &opts).is_err());
}

#[test]
fn separable_relation_matches_expected_family() {
    let value = assert_ode(&eq(dx(1), y()), OdeForm::Explicit, Completeness::SoundOnly);
    assert!(value.constants.contains(&sid("C1")));
    assert_eq!(value.singular_solutions, vec![i(0)]);
}
#[test]
fn linear_solution_is_proved_and_complete() {
    let value = assert_ode(
        &eq(add(vec![dx(1), mul(vec![i(2), y()])]), exp(x())),
        OdeForm::Explicit,
        Completeness::Complete,
    );
    assert!(value.constants.contains(&sid("C1")));
    assert_eq!(value.singular_solutions.len(), 0);
}
#[test]
fn homogeneous_flagship_excludes_zero() {
    let value = assert_ode(
        &eq(dx(1), add(vec![div(y(), x()), div(x(), y())])),
        OdeForm::Implicit,
        Completeness::SoundOnly,
    );
    assert_eq!(value.excluded_values, vec![i(0)]);
}
#[test]
fn bernoulli_records_singular_zero() {
    let value = assert_ode(
        &eq(add(vec![dx(1), y()]), mul(vec![x(), pow(y(), i(2))])),
        OdeForm::Explicit,
        Completeness::SoundOnly,
    );
    assert_eq!(value.singular_solutions, vec![i(0)]);
}
#[test]
fn second_order_general_has_two_constants() {
    let value = assert_ode(
        &eq(add(vec![dx(2), y()]), i(0)),
        OdeForm::Explicit,
        Completeness::Complete,
    );
    assert_eq!(value.constants, vec![sid("C1"), sid("C2")]);
}
#[test]
fn implicit_exact_has_constant() {
    let value = assert_ode(
        &eq(
            add(vec![
                mul(vec![i(2), x(), y()]),
                mul(vec![pow(x(), i(2)), dx(1)]),
            ]),
            i(0),
        ),
        OdeForm::Implicit,
        Completeness::SoundOnly,
    );
    assert!(value.constants.contains(&sid("C1")));
}

#[test]
fn separated_integral_dy_over_y_equals_poly_plus_exp() {
    let left = Expr::integral(div(i(1), y()), Some(sid("y")), None);
    let right = Expr::integral(add(vec![pow(x(), i(2)), exp(x())]), Some(sid("x")), None);
    let problem = eq(left.clone(), right.clone());
    let solution = solve_ok(&problem);
    let value = ode(&solution);
    assert_eq!(value.form, OdeForm::Explicit);
    assert_eq!(value.completeness, Completeness::SoundOnly);
    assert_eq!(value.dependent_var, sid("y"));
    assert_eq!(value.independent_var, sid("x"));
    assert_eq!(value.constants, vec![sid("C1")]);
    assert!(value.singular_solutions.is_empty());
    assert_eq!(value.excluded_values, vec![i(0)]);
    assert!(solution.steps.len() >= 3);

    // Swapped sides produce the exact same verified explicit family.
    let swapped = assert_ode(&eq(right, left), OdeForm::Explicit, Completeness::SoundOnly);
    assert_eq!(swapped.relation, value.relation);

    // Tampering with the exponent or claiming y = 0 as singular must fail verification.
    let mut forged = solution.clone();
    let bad_rel = eq(
        y(),
        mul(vec![sym("C1"), exp(add(vec![pow(x(), i(2)), exp(x())]))]),
    );
    if let Answer::Ode(ode_ans) = &mut forged.answer {
        ode_ans.relation = bad_rel.clone();
    }
    if let Some(last) = forged.steps.last_mut() {
        last.after = bad_rel;
    }
    assert!(!verify(&forged).passed());
}

#[test]
fn separated_integral_implicit_trig_verifies() {
    let left = Expr::integral(cos(y()), Some(sid("y")), None);
    let right = Expr::integral(x(), Some(sid("x")), None);
    let value = assert_ode(&eq(left, right), OdeForm::Implicit, Completeness::SoundOnly);
    assert_eq!(value.constants, vec![sid("C1")]);
    assert!(value.excluded_values.is_empty());
}

#[test]
fn linear_ode_with_logarithmic_integrating_factor_verifies() {
    let cases = [
        eq(add(vec![dx(1), mul(vec![div(i(1), x()), y()])]), x()),
        eq(add(vec![dx(1), mul(vec![div(i(2), x()), y()])]), x()),
        eq(
            add(vec![dx(1), neg(mul(vec![div(i(1), x()), y()]))]),
            pow(x(), i(2)),
        ),
        eq(
            add(vec![dx(1), mul(vec![div(i(1), add(vec![x(), i(1)])), y()])]),
            i(1),
        ),
    ];
    for problem in cases {
        let solution = solve_ok(&problem);
        let value = ode(&solution);
        assert_eq!(value.form, OdeForm::Explicit);
        assert_eq!(value.completeness, Completeness::Complete);
        assert!(solution.steps.len() >= 3);
    }
}

#[test]
fn forced_second_order_ode_with_irrational_frequency_is_proved() {
    let cases = [
        eq(add(vec![dx(2), mul(vec![i(3), y()])]), cos(x())),
        eq(add(vec![dx(2), mul(vec![i(6), y()])]), cos(x())),
        eq(
            add(vec![dx(2), mul(vec![i(2), dx(1)]), mul(vec![i(4), y()])]),
            cos(x()),
        ),
    ];
    for problem in cases {
        let solution = solve_ok(&problem);
        assert_eq!(solution.confidence, Confidence::Proved);
        let value = ode(&solution);
        assert_eq!(value.form, OdeForm::Explicit);
        assert_eq!(value.completeness, Completeness::Complete);
        assert!(solution.steps.len() >= 2);
    }
}

#[test]
fn variation_of_parameters_supports_scaled_harmonic_frequency() {
    let cases = [
        eq(
            add(vec![dx(2), mul(vec![i(9), y()])]),
            Expr::func(math_core::ast::FuncKind::Sec, vec![mul(vec![i(3), x()])]),
        ),
        eq(
            add(vec![dx(2), mul(vec![i(4), y()])]),
            Expr::func(math_core::ast::FuncKind::Tan, vec![mul(vec![i(2), x()])]),
        ),
        eq(
            add(vec![dx(2), mul(vec![i(4), y()])]),
            Expr::func(math_core::ast::FuncKind::Csc, vec![mul(vec![i(2), x()])]),
        ),
    ];
    for (idx, problem) in cases.iter().enumerate() {
        let solution = solve(problem, &Opts::new())
            .unwrap_or_else(|e| panic!("case {idx} ({problem}) failed: {e:?}"));
        assert!(verify(&solution).passed(), "case {idx} verify failed");
        let value = ode(&solution);
        assert_eq!(value.form, OdeForm::Explicit);
    }
}

#[test]
fn separable_multi_root_and_fractional_integrating_factor_verify() {
    let inputs = [
        "{-3*y-y^2+derivation_diff({x},{y})+4=0}",
        "{x*derivation_diff({x},{y})-y^2+1=0}",
        "{-2*x^3+2*x*derivation_diff({x},{y})-y=0}",
        "{(x-1)*y+x^2*(y-1)*derivation_diff({x},{y})=0}",
        "{x^2*derivation_diff({x},{y})-(x-1)*y=0}",
        "{root2({y^2-1})*derivation_diff({x},{y})-root2({x^2-1})=0}",
        "{2*x*y-x*\\e^(-x^2)+derivation_diff({x},{y})=0}",
        "{cos({x})*y-frac({sin({2*x})},{2})+derivation_diff({x},{y})=0}",
        "{tan({x})*y-sin({2*x})+derivation_diff({x},{y})=0}",
        "{\\e^x-\\e^(x-y)+derivation_diff({x},{y})=0}",
        "{-frac({x},{ln({x})})+x*derivation_diff({x},{y})-y=0}",
        "{x*y^2+x*derivation_diff({x},{y})-y=0}",
        "{cos({x})*y-\\e^(-sin({x}))+derivation_diff({x},{y})=0}",
        "{-frac({root2({y^2-1})},{root2({x^2-1})})+derivation_diff({x},{y})=0}",
        "{x*derivation_diff({x},{y})-ln({y})*y=0}",
        "{3*x*derivation_diff({x},{y})-3*x*y^4*ln({x})-y=0}",
        "{(x-y)*y+(x^2-1)*derivation_diff({x},{y})=0}",
        "{(x^2-1)*derivation_diff({x},{y})-2*x*ln({y})*y=0}",
        "{root2({x^2-1})*derivation_diff({x},{y})-root2({y^2-1})=0}",
        "{-x^2*y+x^3*derivation_diff({x},{y})-y^2=0}",
    ];
    for input in inputs {
        let node = math_core::parse_protocol(input).unwrap();
        let problem = math_core::to_expr_for_solve(&node).unwrap();
        let solution =
            solve(&problem, &Opts::new()).unwrap_or_else(|e| panic!("ODE {input} failed: {e:?}"));
        assert!(verify(&solution).passed(), "ODE {input} failed verify");
    }
}

#[test]
fn linear_ode_rejects_dependent_var_in_derivative_coeff() {
    for input in [
        "{2*x+(x+y-1)*derivation_diff({x},{y})-y+3=0}",
        "{-x+(x+2*y+1)*derivation_diff({x},{y})-2*y+1=0}",
    ] {
        let node = math_core::parse_protocol(input).unwrap();
        let problem = math_core::to_expr_for_solve(&node).unwrap();
        let err = solve(&problem, &Opts::new()).unwrap_err();
        assert!(
            matches!(err, Unsupported::OutOfScope(_)),
            "expected clean Unsupported on non-linear ODE {input}, got {err:?}"
        );
    }
}

#[test]
fn separable_ode_with_non_enumerable_singular_divisor_is_out_of_scope() {
    for input in [
        "{derivation_diff({x},{y})*sin({2*x})+sin({2*y})=0}",
        "{derivation_diff({x},{y})-sin({y})=0}",
        "{derivation_diff({x},{y})-y^2+2=0}",
    ] {
        let node = math_core::parse_protocol(input).unwrap();
        let problem = math_core::to_expr_for_solve(&node).unwrap();
        let err = solve(&problem, &Opts::new()).unwrap_err();
        assert!(
            matches!(err, Unsupported::OutOfScope(_)),
            "expected clean Unsupported on non-enumerable singular divisor {input}, got {err:?}"
        );
    }
}
