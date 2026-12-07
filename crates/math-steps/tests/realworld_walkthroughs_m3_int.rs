//! Golden RU/EN didactic walkthroughs for M3 integrals and areas.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render, render_with, walkthrough};
use math_core::Opts;
use math_steps::{DidacticSolution, Locale};

const INDEFINITE_CASES: &[(&str, &str)] = &[
    ("int_poly_quadratic", "{integral({x^2+3*x},{x})}"),
    ("int_poly_quartic", "{integral({4*x^4+x^2},{x})}"),
    ("int_usub_exponential", "{integral({2*x*\\e^(x^2)},{x})}"),
    ("int_usub_cosine", "{integral({2*x*cos({x^2+1})},{x})}"),
    ("int_parts_exponential", "{integral({x*\\e^x},{x})}"),
    ("int_parts_logarithm", "{integral({ln({3*x})},{x})}"),
    (
        "int_partial_frac_distinct",
        "{integral({frac({1},{x^2-1})},{x})}",
    ),
    (
        "int_partial_frac_repeated",
        "{integral({frac({2},{x*(x+2)^2})},{x})}",
    ),
    (
        "int_usub_with_parts_alternative",
        "{integral({sin({2*x})*cos({2*x})},{x})}",
    ),
    (
        "int_usub_with_partial_frac_alternative",
        "{integral({frac({2*x},{x^2-9})},{x})}",
    ),
];

const DEFINITE_CASES: &[(&str, &str)] = &[
    ("int_definite_square", "{integral_def({0},{2},{x^2},{x})}"),
    (
        "int_definite_reciprocal",
        "{integral_def({1},{4},{frac({2},{x})},{x})}",
    ),
    (
        "int_definite_cosine",
        "{integral_def({0},{pi},{2*cos({x})},{x})}",
    ),
    (
        "int_improper_convergent",
        "{integral_def({1},{inf},{frac({1},{x^2})},{x})}",
    ),
    (
        "int_improper_divergent",
        "{integral_def({1},{inf},{frac({1},{x})},{x})}",
    ),
    (
        "int_double_linear",
        "{integral_def({0},{1},{integral_def({0},{2},{x+y},{y})},{x})}",
    ),
];

const AREA_CASES: &[(&str, &str)] = &[
    (
        "area_poly_two_zeros",
        "{integral_def({-2},{2},{x^2-1},{x})}",
    ),
    (
        "area_poly_scaled_square",
        "{integral_def({-2},{2},{3*x^2-3},{x})}",
    ),
    (
        "area_trig_full_period",
        "{integral_def({0},{2*pi},{sin({x})},{x})}",
    ),
    (
        "area_signed_irrational",
        "{integral_def({-3},{3},{2-x^2},{x})}",
    ),
];

fn snap(slug: &str, locale: Locale, card: &DidacticSolution) {
    assert!(card.verified, "unverified snapshot: {slug}");
    let rendered = walkthrough(card);
    assert_clean(&rendered);
    let code = if locale == Locale::En { "en" } else { "ru" };
    insta::assert_snapshot!(format!("{slug}_{code}"), rendered);
}

#[test]
fn m3_integral_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body) in INDEFINITE_CASES {
        for locale in [Locale::En, Locale::Ru] {
            snap(slug, locale, &render(body, locale));
        }
    }
    for (slug, body) in DEFINITE_CASES {
        for locale in [Locale::En, Locale::Ru] {
            snap(slug, locale, &render(body, locale));
        }
    }
}

#[test]
fn m3_area_walkthroughs_render_full_ru_and_en_snapshots() {
    let opts = Opts::new().with_area_mode(true);
    for (slug, body) in AREA_CASES {
        for locale in [Locale::En, Locale::Ru] {
            snap(slug, locale, &render_with(body, &opts, locale));
        }
    }
}
