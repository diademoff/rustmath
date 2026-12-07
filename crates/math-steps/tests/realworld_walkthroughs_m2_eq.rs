//! Golden RU/EN didactic walkthroughs for representative M2 equation domains.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render, walkthrough};
use math_steps::Locale;

const CASES: &[(&str, &str)] = &[
    ("rational_simplify", "{frac({x^2-1},{x-1})}"),
    ("rational_pole_equation", "{frac({x^2-1},{x-1})=0}"),
    (
        "rational_two_fractions",
        "{frac({1},{x-1})+frac({1},{x+1})=frac({4},{x^2-1})}",
    ),
    ("radical_extraneous", "{root2({x+1})=x-1}"),
    ("radical_difference", "{root2({2*x-1})-root2({x-4})=2}"),
    ("cubic_factoring", "{x^3-6*x^2+11*x-6=0}"),
    ("absolute_value", "{abs({2*x-4})=10}"),
    ("exponential_quadratic", "{4^x-3*2^x+2=0}"),
    ("logarithmic_extraneous", "{ln({x})+ln({x-1})=ln({6})}"),
];

#[test]
fn m2_equation_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body) in CASES {
        for locale in [Locale::En, Locale::Ru] {
            let rendered = walkthrough(&render(body, locale));
            assert_clean(&rendered);
            let name = format!("{slug}_{}", if locale == Locale::En { "en" } else { "ru" });
            insta::assert_snapshot!(name, rendered);
        }
    }
}
