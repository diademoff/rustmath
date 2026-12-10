//! Exponential, logarithmic and absolute-value equation coverage for M2-09.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, BaseSet, Confidence, Expr, Obligation, Opts, Solution, Unsupported};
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

fn rational(numerator: i64, denominator: i64) -> Expr {
    Expr::rat(numerator, denominator)
}

fn ln(value: Expr) -> Expr {
    Expr::ln(value)
}

fn log(value: Expr, base: Expr) -> Expr {
    Expr::log(value, base)
}

fn log10(value: Expr) -> Expr {
    Expr::log10(value)
}

fn assert_no_solution(input: &str) {
    assert_eq!(
        solve_ok(input).answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        },
        "{input}"
    );
}

fn assert_unsupported(input: &str, code: &'static str) {
    assert_eq!(
        solve(&expr(input), &Opts::new()),
        Err(Unsupported::OutOfScope(code)),
        "{input}"
    );
}

fn discarded(input: &str) -> Vec<Expr> {
    let solution = solve_ok(input);
    let last = solution.steps.last().expect("answer step");
    match &last.obligation {
        Obligation::DomainFilter { discarded } => discarded.clone(),
        other => panic!("expected a domain filter, got {other:?}"),
    }
}

#[test]
fn exp_two_to_three() {
    assert_roots("{2^x=8}", &[num(3)]);
}

#[test]
fn exp_two_to_five_takes_a_log() {
    assert_roots("{2^x=5}", &[log(num(5), num(2))]);
}

#[test]
fn exp_e_to_three() {
    assert_roots("{\\e^x=3}", &[ln(num(3))]);
}

#[test]
fn exp_ten_to_seven() {
    assert_roots("{10^x=7}", &[log10(num(7))]);
}

#[test]
fn exp_negative_constant_has_no_solution() {
    assert_no_solution("{2^x=-1}");
}

#[test]
fn exp_different_bases_align_on_two() {
    assert_roots("{4^x=8^(x-1)}", &[num(3)]);
}

#[test]
fn exp_quadratic_in_two_pow_x() {
    assert_roots("{4^x-3*2^x+2=0}", &[num(0), num(1)]);
}

#[test]
fn exp_quadratic_discards_negative_substitution() {
    assert_roots("{4^x+2^x-2=0}", &[num(0)]);
}

#[test]
fn exp_mixed_linear_form_is_rejected() {
    assert_unsupported("{x+2^x=5}", "mixed_transcendental_equation");
}

#[test]
fn exp_mixed_quadratic_form_is_rejected() {
    assert_unsupported("{2^x=x^2}", "mixed_transcendental_equation");
}

#[test]
fn exp_common_power_is_zero() {
    assert_roots("{2^x=1}", &[num(0)]);
}

#[test]
fn exp_exact_power_small() {
    assert_roots("{2^x=2}", &[num(1)]);
}

#[test]
fn exp_three_squared() {
    assert_roots("{3^x=9}", &[num(2)]);
}

#[test]
fn exp_five_squared() {
    assert_roots("{5^x=25}", &[num(2)]);
}

#[test]
fn exp_rational_exponent() {
    assert_roots("{4^x=2}", &[rational(1, 2)]);
}

#[test]
fn exp_linear_exponent() {
    assert_roots("{2^(x+1)=8}", &[num(2)]);
}

#[test]
fn exp_scaled_exponent() {
    assert_roots("{4^(2*x)=16}", &[num(1)]);
}

#[test]
fn exp_e_to_zero() {
    assert_roots("{\\e^x=1}", &[num(0)]);
}

#[test]
fn exp_ten_exact_power() {
    assert_roots("{10^x=100}", &[num(2)]);
}

#[test]
fn exp_ten_to_zero() {
    assert_roots("{10^x=1}", &[num(0)]);
}

#[test]
fn exp_seven_to_one() {
    assert_roots("{7^x=7}", &[num(1)]);
}

#[test]
fn exp_four_to_negative_has_no_solution() {
    assert_no_solution("{4^x=-2}");
}

#[test]
fn log_base_two_cubed() {
    assert_roots("{log({x},{2})=3}", &[num(8)]);
}

#[test]
fn log_natural_same_argument() {
    assert_roots("{ln({x})=ln({3})}", &[num(3)]);
}

#[test]
fn log_product_discards_extraneous_root() {
    assert_roots("{ln({x})+ln({x-3})=ln({4})}", &[num(4)]);
    assert_eq!(discarded("{ln({x})+ln({x-3})=ln({4})}"), vec![num(-1)]);
}

#[test]
fn log_base_ten_shift() {
    assert_roots("{log10({x-1})=2}", &[num(101)]);
}

#[test]
fn log_disjoint_domains_have_no_solution() {
    assert_no_solution("{ln({x-2})=ln({1-x})}");
}

#[test]
fn log_base_three_squared() {
    assert_roots("{log({x},{3})=2}", &[num(9)]);
}

#[test]
fn log_zero_target() {
    assert_roots("{log({x},{2})=0}", &[num(1)]);
}

#[test]
fn log_negative_target() {
    assert_roots("{log({x},{2})=-1}", &[rational(1, 2)]);
}

#[test]
fn log_natural_zero() {
    assert_roots("{ln({x})=0}", &[num(1)]);
}

#[test]
fn log_natural_constant() {
    assert_roots("{ln({x})=ln({5})}", &[num(5)]);
}

#[test]
fn log_base_ten_cubed() {
    assert_roots("{log10({x})=3}", &[num(1000)]);
}

#[test]
fn log_base_ten_zero() {
    assert_roots("{log10({x})=0}", &[num(1)]);
}

#[test]
fn log_quotient_rule() {
    assert_roots("{log({x},{2})-log({x-2},{2})=1}", &[num(4)]);
}

#[test]
fn log_shifted_same_base() {
    assert_roots("{ln({x+1})=ln({2*x-1})}", &[num(2)]);
}

#[test]
fn log_sum_same_base_product() {
    assert_roots("{log({x},{2})+log({x-2},{2})=3}", &[num(4)]);
}

#[test]
fn regression_soundness_and_symbolic_cases() {
    assert_roots("{exp({x})=1}", &[num(0)]);
    let e_eq = Expr::rel(
        math_core::ast::RelOp::Eq,
        Expr::pow(Expr::constant(math_core::ast::MathConst::E), Expr::sym("x")),
        Expr::constant(math_core::ast::MathConst::E),
    );
    let sol = solve(&e_eq, &Opts::new()).unwrap();
    assert!(math_core::verify::verify(&sol).passed());
    assert_eq!(roots(&sol), vec![num(1)]);
    assert_roots(
        "{ln({x})=2}",
        &[Expr::pow(
            Expr::constant(math_core::ast::MathConst::E),
            num(2),
        )],
    );
    assert_eq!(
        solve(&expr("{abs({x})=x}"), &Opts::new()).unwrap_err(),
        Unsupported::OutOfScope("abs_interval_solution")
    );
    assert_eq!(
        solve(&expr("{abs({x})=abs({x})}"), &Opts::new()).unwrap_err(),
        Unsupported::OutOfScope("abs_interval_solution")
    );
    assert_eq!(
        solve(&expr("{abs({x})=root2({x})}"), &Opts::new()).unwrap_err(),
        Unsupported::OutOfScope("mixed_transcendental_equation")
    );
    assert_eq!(
        solve(&expr("{2^x=2^x}"), &Opts::new()).unwrap_err(),
        Unsupported::OutOfScope("transcendental_identity")
    );
}

#[test]
fn t2_verified_exp_log_and_abs_soundness() {
    for valid in [
        "{\\e^(2*x)-7*\\e^(x)+12=0}",
        "{5^(2*x)-8*5^(x)+7=0}",
        "{4^(2*x)-9*4^(x)+8=0}",
        "{2^(x-4)=3^(2*x+2)}",
        "{ln({x+2})+ln({x+8})=ln({12})}",
        "{log({x+1},{2})+log({x+1},{4})=1}",
        "{log({x+1},{2})+log({x+1},{4})=5}",
        "{log10({x+3})+log10({x+6})=1}",
        "{log10({x+4})+log10({x+7})=2}",
        "{abs({x-3})-abs({x+2})=4}",
        "{abs({x-1})-abs({x+3})=3}",
        "{ln({x^2+4*x-5})=1}",
        "{ln({x^2+3*x-3})=2}",
    ] {
        let sol = solve(&expr(valid), &Opts::new()).unwrap();
        assert!(math_core::verify::verify(&sol).passed(), "failed: {valid}");
        let mut forged = sol.clone();
        if let Answer::RootSet { roots, .. } = &mut forged.answer {
            roots[0].expr = Expr::add(vec![roots[0].expr.clone(), num(1)]);
        }
        assert!(
            !math_core::verify::verify(&forged).passed(),
            "forged accepted: {valid}"
        );
    }
    assert_no_solution("{abs({-5*x+1})=-3*x-4}");
    assert_no_solution("{4^(x-3)=2^(2*x-2)}");
}

#[test]
fn shifted_exp_negative_degree_and_mixed_log_equations() {
    assert_roots("{8^x=32}", &[Expr::rat(5, 3)]);
    assert_roots("{2^(x+1)+4^x-3=0}", &[num(0)]);
    assert_roots("{4^x=2^(x+1)-1}", &[num(0)]);
    assert_roots("{-2^(x+1)+4^x=0}", &[num(1)]);
    assert_roots("{-3^(-x+2)+3^(x+2)=80}", &[num(2)]);
    assert_roots("{3^(-x)=3^(x+1)+2}", &[num(-1)]);
    assert_roots("{-3*2^(x+1)+4^x+8=0}", &[num(1), num(2)]);
    assert_roots("{-3*2^(-3*x+5)+5*2^(3*x-3)+7=0}", &[num(1)]);
    assert_roots("{frac({(3^(-x)+1)},{(3^x+1)})=3}", &[num(-1)]);
    assert_roots("{9^(x+2)=9^x+240}", &[Expr::rat(1, 2)]);
    assert_roots("{log({x},{4})+log({x},{16})+log({x},{2})=7}", &[num(16)]);
    assert_roots("{log({3*x+2},{2})=log({x+2},{2})+1}", &[num(2)]);
    assert_roots("{abs({x})-2-abs({-1})=2}", &[num(-5), num(5)]);
    for symbolic in ["{-2^(x+2)+4^x-12=0}", "{ln({x})+1=ln({x+1})}"] {
        let sol =
            solve(&expr(symbolic), &Opts::new()).unwrap_or_else(|e| panic!("{symbolic}: {e:?}"));
        assert!(
            math_core::verify::verify(&sol).passed(),
            "verify: {symbolic}"
        );
        assert_eq!(roots(&sol).len(), 1, "{symbolic}");
    }
}
