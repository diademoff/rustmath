//! Golden RU/EN didactic walkthroughs for M3 trigonometry and derivatives.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render, render_with, walkthrough};
use math_core::Opts;
use math_steps::{DidacticSolution, Locale};

const TRIG_CASES: &[(&str, &str)] = &[
    ("trig_exact_sixth_pi", "{sin({pi/6})}"),
    ("trig_exact_two_thirds_pi", "{cos({2*pi/3})}"),
    ("trig_inverse_negative_half", "{asin({-1/2})}"),
    ("trig_inverse_root_three", "{atan({root2({3})})}"),
    ("trig_pythagorean_identity", "{sin({x})^2+cos({x})^2}"),
    ("trig_double_angle_identity", "{cos({x})^2-sin({x})^2}"),
    ("trig_degrees_thirty", "{sin({deg({30})})}"),
    ("trig_degrees_one_fifty", "{sin({deg({150})})}"),
    ("trig_reciprocal_sec", "{sec({frac({pi},{3})})}"),
    ("trig_reciprocal_csc", "{csc({frac({pi},{6})})}"),
];

const DERIV_CASES: &[(&str, &str)] = &[
    ("deriv_poly_cubic", "{derivation_diff({x},{x^3+2*x})}"),
    ("deriv_poly_quartic", "{derivation_diff({x},{3*x^4-x^2+5})}"),
    ("deriv_chain_sine", "{derivation_diff({x},{sin({2*x})})}"),
    ("deriv_chain_log", "{derivation_diff({x},{ln({x^2+3})})}"),
    ("deriv_product_exp", "{derivation_diff({x},{x^2*\\e^(x)})}"),
    (
        "deriv_quotient_rational",
        "{derivation_diff({x},{frac({x+1},{x^2+3})})}",
    ),
    (
        "deriv_inverse_tangent",
        "{derivation_diff({x},{atan({3*x})})}",
    ),
    (
        "deriv_hyperbolic_sine",
        "{derivation_diff({x},{sinh({2*x})})}",
    ),
];

const HIGHER_CASES: &[(&str, &str)] = &[
    ("deriv_higher_quintic", "{x^5+2*x^2}"),
    ("deriv_higher_trig", "{sin({2*x})+3}"),
];

fn snap(slug: &str, locale: Locale, card: &DidacticSolution) {
    assert!(card.verified, "unverified snapshot: {slug}");
    let rendered = walkthrough(card);
    assert_clean(&rendered);
    let code = if locale == Locale::En { "en" } else { "ru" };
    insta::assert_snapshot!(format!("{slug}_{code}"), rendered);
}

#[test]
fn m3_trig_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body) in TRIG_CASES {
        for locale in [Locale::En, Locale::Ru] {
            snap(slug, locale, &render(body, locale));
        }
    }
}

#[test]
fn m3_derivative_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body) in DERIV_CASES {
        for locale in [Locale::En, Locale::Ru] {
            snap(slug, locale, &render(body, locale));
        }
    }
}

#[test]
fn m3_higher_derivative_walkthroughs_render_full_ru_and_en_snapshots() {
    let opts = Opts::new().with_deriv_order(3);
    for (slug, body) in HIGHER_CASES {
        for locale in [Locale::En, Locale::Ru] {
            snap(slug, locale, &render_with(body, &opts, locale));
        }
    }
}
