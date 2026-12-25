//! Wave 5 M4 integration tests: multi-factor Laplace & convolutions,
//! collapsed 4th-order prime ODEs + quadrature/missing-y integration,
//! and extended power series (multi-linear roots, Bertrand logs, irrational
//! stride-2 QuadSurd radii, and Cauchy root rational-base powers).
#![forbid(unsafe_code)]
#![allow(clippy::expect_used)]

use math_core::ast::{Answer, Confidence, Opts};
use math_core::{parse_protocol, solve_with_report, to_expr_for_solve};

fn solve_proved(proto: &str) -> Answer {
    let node = parse_protocol(proto).expect("parse protocol");
    let expr = to_expr_for_solve(&node).expect("to_expr_for_solve");
    let (sol, rep) = solve_with_report(&expr, &Opts::default()).expect("expected solution");
    assert!(rep.passed(), "verify failed for {proto}: {rep:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "{proto}");
    sol.answer
}

#[test]
fn solves_multi_factor_laplace_and_convolutions() {
    for proto in [
        // d4_14_34: t e^{-t} sin(t)
        "{laplace({t \\e^(-t) sin({t})},{t},{s})}",
        // d4_14_35: t e^{-t} sinh(t)
        "{laplace({t \\e^(-t) sinh({t})},{t},{s})}",
        // d4_14_38: integral_0^t tau e^{t-tau} sin(t-tau) dtau
        "{laplace({integral_def({0},{t},{τ \\e^(t-τ) sin({t-τ})},{τ})},{t},{s})}",
    ] {
        assert!(matches!(solve_proved(proto), Answer::Expr(_)), "{proto}");
    }
}

#[test]
fn solves_higher_order_quadrature_and_nested_prime_odes() {
    for proto in [
        // d4_10_330: y'''' - y'' = 0
        "{derivation2_prime({derivation2_prime({y})})-derivation2_prime({y})=0}",
        // d4_10_213: y'''' = 1/x
        "{derivation2_prime({derivation2_prime({y})})=frac({1},{x})}",
        // d4_10_214: x y''' = 2x + 3
        "{x*derivation_prime({derivation2_prime({y})})=2x+3}",
        // d4_10_237: x y''' + y'' - x - 1 = 0
        "{x*derivation_prime({derivation2_prime({y})})+derivation2_prime({y})-x-1=0}",
        // d4_14_110: autonomous ODE with dependent variable x -> independent variable t
        "{system({=({derivation_prime({derivation2_prime({x})})+x},{0})},{=({function({x},{0})},{0})},{=({eval_expr({x},{1},{0})},{-1})},{=({eval_expr({x},{2},{0})},{2})})}",
    ] {
        assert!(matches!(solve_proved(proto), Answer::Ode(_)), "{proto}");
    }
}

#[test]
fn solves_power_series_multi_radical_and_bertrand_endpoints() {
    for proto in [
        // d4_12_166: (z+1)^n / (n * 2^n * sqrt(2n+1)) -> R = 2, [-3, 1]
        "{sigma_def({n},{1},{\\infty},{frac({(z+1)^n},{n*2^n root2({2n+1})})})}",
        // d4_12_168: (-1)^(n+1) 2^(n+1) (z-4)^n / ((n+1) sqrt(ln(n+1))) -> R = 1/2
        "{sigma_def({n},{1},{\\infty},{frac({(-1)^(n+1)*2^(n+1)*(z-4)^n},{(n+1)*root2({ln({n+1})})})})}",
        // d4_12_185: (-1)^n z^n / (n 2^n ln(n)) -> R = 2, (-2, 2]
        "{sigma_def({n},{2},{\\infty},{frac({(-1)^n*z^n},{n*2^n*ln({n})})})}",
        // d4_12_186: z^(3n-1) / (8^(n+1) n (ln n)^3) -> R = 2, [-2, 2]
        "{sigma_def({n},{2},{\\infty},{frac({z^(3n-1)},{8^(n+1)*n*(ln({n}))^3})})}",
        // d4_12_194: (z+3)^n / (n sqrt(n)) -> R = 1, [-4, -2]
        "{sigma_def({n},{1},{\\infty},{frac({(z+3)^n},{n*root2({n})})})}",
    ] {
        assert!(matches!(solve_proved(proto), Answer::Series(_)), "{proto}");
    }
}

#[test]
fn solves_power_series_irrational_stride2_and_cauchy_root() {
    for proto in [
        // d4_12_169: 2^n (z-2)^(2n) / n -> R = sqrt(2)/2
        "{sigma_def({n},{1},{\\infty},{frac({2^n*(z-2)^(2n)},{n})})}",
        // d4_12_170: (-1)^n (z-3)^(2n) / ((2n+1) 3^n) -> R = sqrt(3)
        "{sigma_def({n},{1},{\\infty},{frac({(-1)^n*(z-3)^(2n)},{(2n+1)*3^n})})}",
        // d4_12_180: (z-3)^(2n+1) / (3^n (2n+1)) -> R = sqrt(3)
        "{sigma_def({n},{1},{\\infty},{frac({(z-3)^(2n+1)},{3^n*(2n+1)})})}",
        // d4_12_193: (-1)^(n+1) 2^n (z-3)^(2n-1) / (n(n+1)) -> R = sqrt(2)/2
        "{sigma_def({n},{1},{\\infty},{frac({(-1)^(n+1)*2^n*(z-3)^(2n-1)},{n*(n+1)})})}",
        // d4_12_195: (z-3)^(2n) / (n 2^n (ln n)^2) -> R = sqrt(2)
        "{sigma_def({n},{2},{\\infty},{frac({(z-3)^(2n)},{n*2^n*(ln({n}))^2})})}",
        // d4_12_172: ((n+1)/n)^n z^n -> R = 1, (-1, 1)
        "{sigma_def({n},{1},{\\infty},{(frac({n+1},{n}))^n*z^n})}",
        // d4_12_178: (n/(4n-1))^(2n+1) 2^n (z-1)^n -> R = 8, (-7, 9)
        "{sigma_def({n},{1},{\\infty},{(frac({n},{4n-1}))^(2n+1)*2^n*(z-1)^n})}",
        // d4_12_191: ((2n-1)/(3n+2))^(2n+1) (z-1)^n -> R = 9/4
        "{sigma_def({n},{1},{\\infty},{(frac({2n-1},{3n+2}))^(2n+1)*(z-1)^n})}",
    ] {
        assert!(matches!(solve_proved(proto), Answer::Series(_)), "{proto}");
    }
}
