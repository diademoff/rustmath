//! Golden RU/EN didactic walkthroughs for M2 inequalities and parametric cases.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render_with, walkthrough};
use math_core::{Opts, SymbolId};
use math_steps::Locale;

const CASES: &[(&str, &str)] = &[
    ("even_multiplicity", "{(x+1)*(x-3)^2>0}"),
    ("isolated_point", "{(x-2)^2<=0}"),
    ("rational_pole_inequality", "{frac({x^2-4},{x-1})>=0}"),
    ("absolute_value_inequality", "{abs({2*x-4})<10}"),
    ("radical_inequality", "{root2({x+3})<2}"),
];

const PARAMETRIC_CASES: &[(&str, &str)] = &[
    ("parametric_quadratic", "{a*x^2-2*x+1=0}"),
    ("parametric_linear_inequality", "{2*a*x<=6}"),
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
fn m2_inequality_walkthroughs_render_full_ru_and_en_snapshots() {
    snapshots(CASES, &Opts::new());
}

#[test]
fn m2_parametric_walkthroughs_render_full_ru_and_en_snapshots() {
    snapshots(
        PARAMETRIC_CASES,
        &Opts::new().with_target_var(SymbolId::new("x")),
    );
}
