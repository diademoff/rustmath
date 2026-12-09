//! End-to-end didactic RU/EN rendering tests for Milestone 3 calculus.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{Confidence, Opts, parse_protocol, solve, to_expr, verify};
use math_steps::{DidacticSolution, Locale, render_solution};

fn render(input: &str, opts: &Opts, locale: Locale) -> DidacticSolution {
    let expr = to_expr(&parse_protocol(input).unwrap()).unwrap();
    let sol = solve(&expr, opts).unwrap();
    assert!(verify(&sol).passed(), "verify failed for {input}");
    render_solution(&sol, locale).unwrap()
}

fn assert_numeric_never_claims_proved(card: &DidacticSolution) {
    assert_eq!(card.confidence, Confidence::Numeric);
    assert!(
        card.verified,
        "a passing report marks numeric results verified"
    );
    let lower = card.confidence_label.to_lowercase();
    assert!(
        !lower.contains("proved") && !lower.contains("доказано"),
        "numeric label must never claim proved: {}",
        card.confidence_label
    );
    for step in &card.steps {
        if step.confidence == Confidence::Numeric {
            assert!(
                step.verified,
                "a passing step report marks numeric steps verified"
            );
            let s_lower = step.confidence_label.to_lowercase();
            assert!(
                !s_lower.contains("proved") && !s_lower.contains("доказано"),
                "numeric step label must never claim proved: {}",
                step.confidence_label
            );
        }
    }
}

#[test]
fn trig_exact_renders_in_en_and_ru() {
    let en = render("{sin({frac({pi},{6})})}", &Opts::new(), Locale::En);
    let ru = render("{sin({frac({pi},{6})})}", &Opts::new(), Locale::Ru);
    assert_eq!(en.answer, "1/2");
    assert_eq!(ru.answer, "1/2");
    assert!(en.verified && ru.verified);
    assert_ne!(en.method_label, ru.method_label);
}

#[test]
fn first_derivative_renders_proved_in_both_locales() {
    let en = render(
        "{derivation_diff({x},{sin({x^2})})}",
        &Opts::new(),
        Locale::En,
    );
    let ru = render(
        "{derivation_diff({x},{sin({x^2})})}",
        &Opts::new(),
        Locale::Ru,
    );
    assert_eq!(en.confidence, Confidence::Proved);
    assert_eq!(ru.confidence, Confidence::Proved);
    assert!(en.confidence_label.to_lowercase().contains("proved"));
    assert!(ru.confidence_label.to_lowercase().contains("доказано"));
    assert_ne!(en.steps[0].text, ru.steps[0].text);
}

#[test]
fn higher_order_derivative_renders_in_both_locales() {
    let opts = Opts::new().with_deriv_order(3);
    let en = render("{x^4}", &opts, Locale::En);
    let ru = render("{x^4}", &opts, Locale::Ru);
    assert_eq!(en.confidence, Confidence::Proved);
    assert_ne!(en.method_label, ru.method_label);
}

#[test]
fn proved_limit_renders_in_both_locales() {
    let en = render(
        "{lim({0},{frac({sin({x})},{x})})}",
        &Opts::new(),
        Locale::En,
    );
    let ru = render(
        "{lim({0},{frac({sin({x})},{x})})}",
        &Opts::new(),
        Locale::Ru,
    );
    assert_eq!(en.answer, "1");
    assert_eq!(ru.answer, "1");
    assert_eq!(en.confidence, Confidence::Proved);
}

#[test]
fn numeric_limit_never_renders_proved_en() {
    let en = render(
        "{lim({inf},{(1+frac({1},{x}))^x})}",
        &Opts::new(),
        Locale::En,
    );
    assert_numeric_never_claims_proved(&en);
    assert!(en.confidence_label.to_lowercase().contains("numeric"));
}

#[test]
fn numeric_limit_never_renders_proved_ru() {
    let ru = render(
        "{lim({inf},{(1+frac({1},{x}))^x})}",
        &Opts::new(),
        Locale::Ru,
    );
    assert_numeric_never_claims_proved(&ru);
    assert!(ru.confidence_label.to_lowercase().contains("численно"));
}

#[test]
fn numeric_trig_equation_never_renders_proved_both_locales() {
    let proved = render("{integral({3*sin({x})^2})}", &Opts::new(), Locale::En);
    assert_eq!(proved.confidence, Confidence::Proved);
    let en = render("{sin({x})=frac({1},{3})}", &Opts::new(), Locale::En);
    let ru = render("{sin({x})=frac({1},{3})}", &Opts::new(), Locale::Ru);
    assert_numeric_never_claims_proved(&en);
    assert_numeric_never_claims_proved(&ru);
}

#[test]
fn diverges_pos_neg_and_dne_render_localized() {
    let pos = render("{lim_right({0},{frac({1},{x})})}", &Opts::new(), Locale::En);
    assert_eq!(pos.answer, "+∞");
    let neg = render("{lim_left({0},{frac({1},{x})})}", &Opts::new(), Locale::Ru);
    assert_eq!(neg.answer, "-∞");
    let dne_en = render("{lim({0},{frac({1},{x})})}", &Opts::new(), Locale::En);
    let dne_ru = render("{lim({0},{frac({1},{x})})}", &Opts::new(), Locale::Ru);
    assert_eq!(dne_en.answer, "Does not exist");
    assert_eq!(dne_ru.answer, "Не существует");
}

#[test]
fn indefinite_integral_renders_with_constant_c() {
    let en = render("{integral({x^2})}", &Opts::new(), Locale::En);
    let ru = render("{integral({x^2})}", &Opts::new(), Locale::Ru);
    assert!(en.answer.ends_with("+ C"));
    assert!(ru.answer.ends_with("+ C"));
    assert_eq!(en.confidence, Confidence::Proved);
}

#[test]
fn substitution_and_by_parts_render_localized_methods() {
    let sub_en = render("{integral({x*\\e^(x^2)})}", &Opts::new(), Locale::En);
    let sub_ru = render("{integral({x*\\e^(x^2)})}", &Opts::new(), Locale::Ru);
    assert_ne!(sub_en.method_label, sub_ru.method_label);
    let parts_en = render("{integral({x*\\e^x})}", &Opts::new(), Locale::En);
    let parts_ru = render("{integral({x*\\e^x})}", &Opts::new(), Locale::Ru);
    assert_ne!(parts_en.method_label, parts_ru.method_label);
}

#[test]
fn partial_fractions_renders_in_both_locales() {
    let en = render("{integral({frac({1},{x^2-1})})}", &Opts::new(), Locale::En);
    let ru = render("{integral({frac({1},{x^2-1})})}", &Opts::new(), Locale::Ru);
    assert!(en.answer.contains("+ C"));
    assert_ne!(en.method_label, ru.method_label);
}

#[test]
fn definite_and_eval_bar_render_proved() {
    let def = render("{integral_def({0},{2},{x^2})}", &Opts::new(), Locale::En);
    assert_eq!(def.answer, "8/3");
    assert_eq!(def.confidence, Confidence::Proved);
    let bar = render(
        "{integralrightdash({x^2},{0},{1})}",
        &Opts::new(),
        Locale::Ru,
    );
    assert_eq!(bar.answer, "1");
    assert_eq!(bar.confidence, Confidence::Proved);
}

#[test]
fn improper_convergent_and_divergent_render() {
    let conv = render(
        "{integral_def({1},{inf},{frac({1},{x^2})})}",
        &Opts::new(),
        Locale::En,
    );
    assert_eq!(conv.answer, "1");
    let div = render(
        "{integral_def({1},{inf},{frac({1},{x})})}",
        &Opts::new(),
        Locale::Ru,
    );
    assert_eq!(div.answer, "+∞");
    assert_numeric_never_claims_proved(&div);
}

#[test]
fn area_under_curve_renders_in_both_locales() {
    let opts = Opts::new().with_area_mode(true);
    let en = render("{integral_def({-1},{1},{x^3})}", &opts, Locale::En);
    let ru = render("{integral_def({-1},{1},{x^3})}", &opts, Locale::Ru);
    assert_eq!(en.answer, "1/2");
    assert_eq!(ru.answer, "1/2");
    assert_eq!(en.confidence, Confidence::Proved);
    assert_ne!(en.method_label, ru.method_label);
}

#[test]
fn trig_area_renders_numeric_honestly() {
    let opts = Opts::new().with_area_mode(true);
    let en = render("{integral_def({0},{2*pi},{sin({x})})}", &opts, Locale::En);
    assert_eq!(en.answer, "4");
    assert_numeric_never_claims_proved(&en);
}
