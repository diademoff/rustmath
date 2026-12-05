//! M2 didactic rendering coverage for the embedded catalog.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::{Expr, MethodId, Opts, Solution, SymbolId, parse_protocol, solve, to_expr};
use math_steps::{Locale, render_solution};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn sol(input: &str) -> Solution {
    solve(&expr(input), &Opts::new()).unwrap()
}

fn rendered(input: &str, locale: Locale) -> math_steps::DidacticSolution {
    render_solution(&sol(input), locale).unwrap()
}

fn rendered_with(input: &str, opts: &Opts, locale: Locale) -> math_steps::DidacticSolution {
    render_solution(&solve(&expr(input), opts).unwrap(), locale).unwrap()
}

fn opts_var(name: &str) -> Opts {
    Opts::new().with_target_var(SymbolId::new(name))
}

fn opts_system(vars: &[&str]) -> Opts {
    Opts::new().with_system_vars(vars.iter().map(|name| SymbolId::new(*name)).collect())
}

#[test]
fn polynomial_renders_in_both_locales() {
    for locale in [Locale::En, Locale::Ru] {
        let card = rendered("{(x+1)(x-1)}", locale);
        assert_eq!(card.method_id, MethodId::PolyStandard);
        assert_eq!(card.answer, "-1 + x^2");
        assert!(!card.method_label.is_empty());
        assert!(card.steps.iter().all(|step| !step.text.contains("ARG")));
    }
}

#[test]
fn rational_expression_renders_in_both_locales() {
    for locale in [Locale::En, Locale::Ru] {
        let card = rendered("{frac({x^2-1},{x-1})}", locale);
        assert_eq!(card.method_id, MethodId::RationalStandard);
        assert_eq!(card.answer, "1 + x");
    }
}

#[test]
fn radical_equation_renders_in_both_locales() {
    for locale in [Locale::En, Locale::Ru] {
        let card = rendered("{root({4},{x})=2}", locale);
        assert_eq!(card.method_id, MethodId::RadicalEqIsolateSquare);
        assert_eq!(card.answer, "16");
    }
}

#[test]
fn exponential_and_logarithmic_equations_render_in_both_locales() {
    for locale in [Locale::En, Locale::Ru] {
        assert_eq!(rendered("{2^x=8}", locale).answer, "3");
        assert_eq!(rendered("{ln({x})=1}", locale).answer, "e");
    }
}

#[test]
fn absolute_value_equation_renders_in_both_locales() {
    for locale in [Locale::En, Locale::Ru] {
        let card = rendered("{abs({x})=2}", locale);
        assert_eq!(card.method_id, MethodId::AbsoluteEqSplit);
        assert_eq!(card.answer, "-2, 2");
    }
}

#[test]
fn polynomial_inequality_renders_intervals_in_both_locales() {
    for locale in [Locale::En, Locale::Ru] {
        let card = rendered("{x^2-5x+6<0}", locale);
        assert_eq!(card.method_id, MethodId::InequalitySignChart);
        assert_eq!(card.answer, "x ∈ (2, 3)");
    }
}

#[test]
fn inequality_union_renders_in_both_locales() {
    for locale in [Locale::En, Locale::Ru] {
        let answer = rendered("{x^2-5x+6>0}", locale).answer;
        assert!(answer.contains("(-inf, 2)"), "{answer}");
        assert!(answer.contains("(3, +inf)"), "{answer}");
        assert!(answer.contains('∪'), "{answer}");
    }
}

#[test]
fn empty_inequality_renders_localized_no_solution() {
    assert_eq!(rendered("{x^2+1<0}", Locale::En).answer, "No real solution");
    assert_eq!(
        rendered("{x^2+1<0}", Locale::Ru).answer,
        "Действительных корней нет"
    );
}

#[test]
fn parametric_quadratic_renders_all_six_branches() {
    let opts = opts_var("x");
    let en = rendered_with("{a*x^2+b*x+c=0}", &opts, Locale::En);
    assert_eq!(en.method_id, MethodId::ParametricStandard);
    for text in [
        "a = 0 and b = 0 and c = 0",
        "a = 0 and b = 0 and c != 0",
        "a = 0 and b != 0",
    ] {
        assert!(en.answer.contains(text), "{}", en.answer);
    }
    for text in [
        "-4a*c + b^2 = 0",
        "a != 0 and -4a*c + b^2 < 0",
        "a != 0 and -4a*c + b^2 > 0",
    ] {
        assert!(en.answer.contains(text), "{}", en.answer);
    }
    assert!(en.answer.starts_with("if "));
    let ru = rendered_with("{a*x^2+b*x+c=0}", &opts, Locale::Ru);
    assert!(ru.answer.starts_with("если "));
    assert!(ru.answer.contains("Действительных корней нет"));
}

#[test]
fn parametric_inequality_renders_three_branches() {
    let opts = opts_var("x");
    let en = rendered_with("{x^2>a}", &opts, Locale::En);
    assert_eq!(en.method_id, MethodId::InequalityParametric);
    for text in [
        "a = 0",
        "a < 0",
        "a > 0",
        "(-inf, +inf)",
        "(-inf, -sqrt(a))",
        "∪",
    ] {
        assert!(en.answer.contains(text), "{}", en.answer);
    }
    assert!(
        rendered_with("{x^2>a}", &opts, Locale::Ru)
            .answer
            .starts_with("если ")
    );
}

#[test]
fn numeric_2x2_system_renders_assignments() {
    let input = "{system({=({x+y},{3})},{=({x-y},{1})})}";
    for locale in [Locale::En, Locale::Ru] {
        let card = rendered(input, locale);
        assert_eq!(card.method_id, MethodId::SystemGaussian);
        assert_eq!(card.answer, "x = 2, y = 1");
        assert_eq!(card.alternatives.len(), 4);
        assert!(
            card.alternatives
                .iter()
                .all(|alt| !alt.method_label.is_empty())
        );
    }
}

#[test]
fn numeric_3x3_system_renders_assignments() {
    let input = "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}";
    for locale in [Locale::En, Locale::Ru] {
        let card = rendered(input, locale);
        assert_eq!(card.method_id, MethodId::SystemGaussian);
        assert_eq!(card.answer, "x = 2, y = 2, z = 2");
        assert_eq!(card.alternatives.len(), 4);
    }
}

#[test]
fn underdetermined_system_labels_free_variable() {
    let input = "{system({=({x+y},{2})},{=({2x+2y},{4})})}";
    assert_eq!(rendered(input, Locale::En).answer, "x = 2 - y (free: y)");
    assert_eq!(
        rendered(input, Locale::Ru).answer,
        "x = 2 - y (свободные: y)"
    );
}

#[test]
fn inconsistent_system_renders_no_solution() {
    let input = "{system({=({x+y},{1})},{=({x+y},{2})})}";
    assert_eq!(rendered(input, Locale::En).answer, "No real solution");
    assert_eq!(
        rendered(input, Locale::Ru).answer,
        "Действительных корней нет"
    );
}

#[test]
fn parametric_system_renders_three_branches() {
    let opts = opts_system(&["x", "y"]);
    let input = "{system({=({a*x+y},{1})},{=({x+a*y},{1})})}";
    let en = rendered_with(input, &opts, Locale::En);
    assert_eq!(en.method_id, MethodId::SystemParametric);
    for text in ["-1 + a = 0", "1 + a = 0", "x = 1 - y (free: y)"] {
        assert!(en.answer.contains(text), "{}", en.answer);
    }
    let ru = rendered_with(input, &opts, Locale::Ru);
    assert!(ru.answer.starts_with("если "));
    assert!(ru.answer.contains("(свободные: y)"));
}
