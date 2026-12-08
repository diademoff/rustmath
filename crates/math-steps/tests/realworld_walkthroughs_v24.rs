//! Golden RU/EN didactic walkthroughs for the v2.4 advanced algebra corpus.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render_with, walkthrough};
use math_core::Opts;
use math_steps::Locale;

const CASES: &[(&str, &str)] = &[
    (
        "circle_and_line_system",
        "system({=({x^2+y^2},{25})},{=({x+y},{7})})",
    ),
    (
        "parabola_and_line_system",
        "system({=({y},{x^2})},{=({y},{x+2})})",
    ),
    (
        "symmetric_squares_system",
        "system({=({x^2+y^2},{13})},{=({x*y},{6})})",
    ),
    (
        "fractional_nonlinear_system",
        "system({=({x+y},{4})},{=({frac({1},{x})+frac({1},{y})},{1})})",
    ),
    (
        "triangular_3x3_system",
        "system({=({x+y+z},{3})},{=({x-y},{1})},{=({x^2+y^2+z^2},{5})})",
    ),
    ("biquadratic_equation", "{x^4-5*x^2+4=0}"),
    ("skew_palindromic_equation", "{x^4+4*x^3+x^2-4*x+1=0}"),
    ("cubic_exponential_substitution", "{8^x-6*4^x+11*2^x-6=0}"),
    ("logarithmic_base_change", "{log({x},{2})+log({x},{4})=3}"),
    ("absolute_value_interval", "{abs({x})+abs({x-1})=1}"),
    ("nested_absolute_inequality", "{abs({abs({x})-2})<1}"),
    (
        "logarithmic_fractional_base",
        "{log({x},{frac({1},{2})})>1}",
    ),
];

fn snapshots(cases: &[(&str, &str)]) {
    for (slug, body) in cases {
        for locale in [Locale::En, Locale::Ru] {
            let rendered = walkthrough(&render_with(body, &Opts::new(), locale));
            assert_clean(&rendered);
            let name = format!("{slug}_{}", if locale == Locale::En { "en" } else { "ru" });
            insta::assert_snapshot!(name, rendered);
        }
    }
}

#[test]
fn v24_walkthroughs_render_full_ru_and_en_snapshots() {
    snapshots(CASES);
}
