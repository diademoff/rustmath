//! Golden RU/EN didactic walkthroughs for representative M2 linear systems.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render_with, walkthrough};
use math_core::{Opts, SymbolId};
use math_steps::Locale;

const CASES: &[(&str, &str, &[&str])] = &[
    (
        "unique_2x2",
        "{system({=({3*x-y},{7})},{=({2*x+3*y},{1})})}",
        &["x", "y"],
    ),
    (
        "unique_3x3",
        "{system({=({x-2*y+3*z},{7})},{=({2*x+y+z},{4})},{=({-3*x+2*y-2*z},{-10})})}",
        &["x", "y", "z"],
    ),
    (
        "inconsistent_2x2",
        "{system({=({x-y},{6})},{=({-2*x+2*y},{1})})}",
        &["x", "y"],
    ),
    (
        "parametric_2x2",
        "{system({=({a*x+y},{1})},{=({x+y},{2})})}",
        &["x", "y"],
    ),
];

#[test]
fn m2_system_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body, vars) in CASES {
        let opts =
            Opts::new().with_system_vars(vars.iter().map(|name| SymbolId::new(*name)).collect());
        for locale in [Locale::En, Locale::Ru] {
            let rendered = walkthrough(&render_with(body, &opts, locale));
            assert_clean(&rendered);
            let name = format!("{slug}_{}", if locale == Locale::En { "en" } else { "ru" });
            insta::assert_snapshot!(name, rendered);
        }
    }
}
