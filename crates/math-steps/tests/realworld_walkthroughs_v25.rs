//! Golden RU/EN didactic walkthroughs for the v2.5 calculus and multivariable corpus.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render_with, walkthrough};
use math_core::Opts;
use math_steps::Locale;

const CASES: &[(&str, &str)] = &[
    (
        "implicit_diff_circle",
        "{derivation_diff({x},{x^2+y^2=25})}",
    ),
    ("log_diff_variable_power", "{derivation_diff({x},{x^x})}"),
    ("gradient_2d_circle", "{grad({x^2+y^2},{x},{y})}"),
    ("gradient_3d_product", "{grad({x*y*z},{x},{y},{z})}"),
    ("maclaurin_sine", "{maclaurin({sin({x})},{x},{5})}"),
    (
        "shifted_taylor_exponential",
        "{taylor({exp({2*x})},{x},{1},{3})}",
    ),
    ("trig_sub_sine", "{integral({root2({9-x^2})},{x})}"),
    (
        "trig_sub_tangent",
        "{integral({frac({1},{root2({x^2+9})})},{x})}",
    ),
    (
        "trig_sub_secant",
        "{integral({frac({1},{root2({x^2-9})})},{x})}",
    ),
    (
        "weierstrass_half_angle",
        "{integral({frac({1},{2+cos({x})})},{x})}",
    ),
    (
        "rationalizing_root_sub",
        "{integral({frac({1},{1+root2({x})})},{x})}",
    ),
    (
        "iterated_triple_integral",
        "{integral_def({0},{1},{integral_def({0},{1},{integral_def({0},{1},{x*y*z},{x})},{y})},{z})}",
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
fn v25_walkthroughs_render_full_ru_and_en_snapshots() {
    snapshots(CASES);
}
