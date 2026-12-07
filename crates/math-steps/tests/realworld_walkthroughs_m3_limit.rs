//! Golden RU/EN didactic walkthroughs for M3 limits.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render, walkthrough};
use math_steps::{DidacticSolution, Locale};

const DIRECT_CASES: &[(&str, &str)] = &[
    ("limit_direct_quadratic", "{lim({x},{2},{x^2+1})}"),
    ("limit_direct_cubic", "{lim({x},{-1},{3*x^3-x+2})}"),
    ("limit_direct_exponential", "{lim({x},{0},{\\e^(x)+2})}"),
];

const ALGEBRAIC_CASES: &[(&str, &str)] = &[
    (
        "limit_zz_difference_squares",
        "{lim({x},{2},{frac({x^2-4},{x-2})})}",
    ),
    (
        "limit_zz_factored_cubic",
        "{lim({x},{3},{frac({x^2-7*x+12},{x-3})})}",
    ),
    (
        "limit_zz_conjugate_radical",
        "{lim({x},{0},{frac({root2({9+x})-3},{x})})}",
    ),
];

const SERIES_CASES: &[(&str, &str)] = &[
    (
        "limit_lhopital_sine_over_x",
        "{lim({x},{0},{sin({3*x})/x})}",
    ),
    (
        "limit_lhopital_exp_over_x",
        "{lim({x},{0},{frac({\\e^(2*x)-1},{x})})}",
    ),
    (
        "limit_taylor_one_minus_cos",
        "{lim({x},{0},{(1-cos({2*x}))/x^2})}",
    ),
    (
        "limit_taylor_exp_correction",
        "{lim({x},{0},{(\\e^(3*x)-1-3*x)/x^2})}",
    ),
];

const INFINITY_CASES: &[(&str, &str)] = &[
    (
        "limit_inf_rational",
        "{lim({x},{inf},{frac({2*x^2+1},{x^2+3})})}",
    ),
    ("limit_inf_exp_log_lift", "{lim({x},{inf},{(1+2/x)^(3*x)})}"),
    ("limit_inf_exp_over_square", "{lim({x},{inf},{\\e^x/x^2})}"),
    ("limit_pole_right", "{lim_right({x},{3},{frac({2},{x-3})})}"),
    ("limit_pole_left", "{lim_left({x},{3},{frac({2},{x-3})})}"),
];

fn snap(slug: &str, locale: Locale, card: &DidacticSolution) {
    assert!(card.verified, "unverified snapshot: {slug}");
    let rendered = walkthrough(card);
    assert_clean(&rendered);
    let code = if locale == Locale::En { "en" } else { "ru" };
    insta::assert_snapshot!(format!("{slug}_{code}"), rendered);
}

#[test]
fn m3_limit_walkthroughs_render_full_ru_and_en_snapshots() {
    let groups = [DIRECT_CASES, ALGEBRAIC_CASES, SERIES_CASES, INFINITY_CASES];
    for cases in groups {
        for (slug, body) in cases {
            for locale in [Locale::En, Locale::Ru] {
                snap(slug, locale, &render(body, locale));
            }
        }
    }
}
