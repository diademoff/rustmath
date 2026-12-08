//! Golden RU/EN didactic walkthroughs for the v2.6 ODE, Laplace and matrix corpus.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render_with, walkthrough};
use math_core::Opts;
use math_steps::Locale;

const CASES: &[(&str, &str)] = &[
    (
        "cauchy_euler_real",
        "{x^2*nderivation_diff({x},{2},{y})-2*x*derivation_diff({x},{y})+2*y=0}",
    ),
    (
        "cauchy_euler_complex",
        "{x^2*nderivation_diff({x},{2},{y})+x*derivation_diff({x},{y})+y=0}",
    ),
    (
        "third_order_constant",
        "{nderivation_diff({x},{3},{y})-6*nderivation_diff({x},{2},{y})+11*derivation_diff({x},{y})-6*y=0}",
    ),
    (
        "system_2x2_real",
        "system({=({derivation_diff({t},{x})},{x+y})},{=({derivation_diff({t},{y})},{4*x+y})})",
    ),
    (
        "laplace_shifted_sine",
        "{laplace({\\e^(2*t)*sin({t})},{t},{s})}",
    ),
    (
        "inverse_laplace_partial_fractions",
        "{ilaplace({(s+3)/((s+1)*(s+2))},{s},{t})}",
    ),
    (
        "inverse_laplace_complete_square",
        "{ilaplace({(s+1)/(s^2+2*s+5)},{s},{t})}",
    ),
    (
        "matrix_inverse_pow_syntax",
        "{mat({mat_row({1},{2})},{mat_row({3},{4})})^-1}",
    ),
    (
        "lu_three_by_three",
        "{lu({mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})},{mat_row({7},{8},{10})})})}",
    ),
    (
        "qr_two_by_two",
        "{qr({mat({mat_row({1},{1})},{mat_row({1},{0})})})}",
    ),
    (
        "nullspace_rank_deficient",
        "{nullspace({mat({mat_row({1},{2})},{mat_row({2},{4})})})}",
    ),
    (
        "colspace_basis",
        "{colspace({mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})})})}",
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
fn v26_walkthroughs_render_full_ru_and_en_snapshots() {
    snapshots(CASES);
}
