//! Golden RU/EN didactic walkthroughs for verified algebra, calculus, and
//! inequality expansions: common radical factor clearing, Laurent/1^inf limits,
//! trig-power/Ostrogradsky/Chebyshev/Weierstrass/repeated-quadratic integrals,
//! nested non-negative abs inequalities, and scaled/reordered radical equations.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render, walkthrough};
use math_steps::Locale;

const CASES: &[(&str, &str)] = &[
    (
        "quad_common_radical_factor",
        "{-frac({13*x},{root2({3})})-frac({7*x^2},{root2({3})})-frac({2},{root2({3})})=0}",
    ),
    (
        "abs_eq_common_radical",
        "{abs({frac({x},{root2({3})})-frac({13},{root2({3})})})=frac({1},{root2({3})})}",
    ),
    (
        "sys2_common_radical",
        "system({=({frac({15*x},{root2({2})})+frac({7*y},{root2({2})})-frac({11},{root2({2})})},{0})},{=({frac({15*x},{root2({2})})-frac({3*y},{root2({2})})-frac({31},{root2({2})})},{0})})",
    ),
    (
        "exp_eq_scaled_log_root",
        "{3^(frac({x},{14}))=frac({1},{10})}",
    ),
    (
        "deriv_high_power_quotient",
        "{derivation_diff({x},{frac({1},{(x^2+1)^5})})}",
    ),
    (
        "limit_cot_laurent",
        "{lim({x},{0},{frac({1},{x^2})-(cot({x}))^2})}",
    ),
    (
        "limit_one_to_inf_finite",
        "{lim({x},{0},{(frac({sin({2*x})},{2*x}))^(frac({1},{4*x^2}))})}",
    ),
    (
        "limit_inf_ln_laurent",
        "{lim_left({x},{\\infty},{x-x^2*ln({frac({1},{x})+1})})}",
    ),
    (
        "int_trig_odd_recip",
        "{integral({frac({1},{(sin({x}))^7*cos({x})})},{x})}",
    ),
    (
        "int_trig_even_product",
        "{integral({(sin({x}))^4*(cos({x}))^6},{x})}",
    ),
    (
        "int_ostrogradsky_cubic",
        "{integral({frac({x^3},{root2({x+x^2+1})})},{x})}",
    ),
    (
        "int_chebyshev_sqrt",
        "{integral({-frac({2*(x^2+4)^(frac({1},{2}))},{x^4})},{x})}",
    ),
    (
        "int_pfd_repeated_quad",
        "{integral({frac({(3*x+4)},{(x+x^2+7)^2})},{x})}",
    ),
    (
        "int_weierstrass_scaled",
        "{integral({frac({3},{(sin({2*x})+3+cos({2*x}))})},{x})}",
    ),
    (
        "int_log_proportional_usub",
        "{integral({frac({21*x^2},{(7*x^3+2)*ln({-frac({7*x^3},{2})-1})})},{x})}",
    ),
    (
        "ineq_nested_nonneg_abs",
        "{abs({abs({x-2})+abs({x+3})})<=9}",
    ),
    (
        "radical_eq_reordered_quad",
        "{-root2({5*x+3*x^2+1})+root2({5*x+3*x^2+8})=1}",
    ),
    (
        "radical_eq_scaled_product",
        "{root2({3})*root2({x})+root2({2*x-1})=9}",
    ),
];

#[test]
fn v32_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body) in CASES {
        for locale in [Locale::En, Locale::Ru] {
            let card = render(body, locale);
            assert!(card.verified, "unverified walkthrough: {slug}");
            assert!(!card.steps.is_empty(), "empty steps: {slug}");
            let rendered = walkthrough(&card);
            assert_clean(&rendered);
            let code = if locale == Locale::En { "en" } else { "ru" };
            insta::assert_snapshot!(format!("{slug}_{code}"), rendered);
        }
    }
}
