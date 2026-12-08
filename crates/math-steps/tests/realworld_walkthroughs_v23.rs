//! Golden RU/EN didactic walkthroughs for the expanded v2.3 corpus topics.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render_with, walkthrough};
use math_core::{Opts, SymbolId};
use math_steps::Locale;

const CASES: &[(&str, &str)] = &[
    (
        "mixed_fraction_sum",
        "{mfrac({2},{1},{3})+mfrac({1},{1},{2})}",
    ),
    ("percentage_of_number", "{percent({25})*80}"),
    ("euclidean_gcd", "{gcd({48},{18})}"),
    ("prime_factorization", "{prime_factor({72})}"),
    ("nested_radical_denest", "{root2({3+2*root2({2})})}"),
    ("basic_trig_equation", "{sin({x})=frac({1},{2})}"),
    ("quadratic_trig_equation", "{2*cos({x})^2-cos({x})-1=0}"),
    ("trig_inequality", "{sin({x})>frac({1},{2})}"),
    ("bounded_inequality_system", "{system({x>1},{x<5})}"),
    ("polynomial_long_division", "{polydiv({x^3-1},{x-1})}"),
];

const LITERAL_CASES: &[(&str, &str, &str)] = &[
    ("circle_area_for_radius", "{A=pi*r^2}", "r"),
    ("parallel_resistors_for_voltage", "{1/f=1/u+1/v}", "v"),
];

fn snapshots(cases: &[(&str, &str)], opts: &Opts) {
    for (slug, body) in cases {
        for locale in [Locale::En, Locale::Ru] {
            let rendered = walkthrough(&render_with(body, opts, locale));
            assert_clean(&rendered);
            let name = format!("{slug}_{}", if locale == Locale::En { "en" } else { "ru" });
            insta::assert_snapshot!(name, rendered);
        }
    }
}

#[test]
fn v23_walkthroughs_render_full_ru_and_en_snapshots() {
    snapshots(CASES, &Opts::new());
}

#[test]
fn v23_literal_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body, var) in LITERAL_CASES {
        let opts = Opts::new().with_target_var(SymbolId::new(*var));
        snapshots(&[(*slug, *body)], &opts);
    }
}
