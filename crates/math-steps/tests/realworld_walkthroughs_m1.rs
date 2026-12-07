//! Golden RU/EN didactic walkthroughs for representative M1 problems.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render, walkthrough};
use math_steps::Locale;

const CASES: &[(&str, &str)] = &[
    ("signed_fraction", "{frac({-6},{8})}"),
    ("fraction_product", "{frac({2},{3})*frac({5},{6})}"),
    ("order_of_operations", "{2+3*4-5}"),
    ("nested_linear", "{3*(2*x-5)+4=2*(x+1)-7}"),
    ("fractional_linear", "{frac({x+1},{3})+frac({x-2},{4})=2}"),
    ("monic_multi_method", "{x^2-5*x+6=0}"),
    ("non_monic_rational", "{2*x^2-3*x-2=0}"),
    ("irrational_roots", "{x^2-6*x+1=0}"),
    ("double_root", "{9*x^2-24*x+16=0}"),
    ("no_real_roots", "{2*x^2+6*x+7=0}"),
];

#[test]
fn m1_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body) in CASES {
        for locale in [Locale::En, Locale::Ru] {
            let rendered = walkthrough(&render(body, locale));
            assert_clean(&rendered);
            let name = format!("{slug}_{}", if locale == Locale::En { "en" } else { "ru" });
            insta::assert_snapshot!(name, rendered);
        }
    }
}
