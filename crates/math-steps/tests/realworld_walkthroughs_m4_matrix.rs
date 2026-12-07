//! Golden RU/EN didactic walkthroughs for M4 matrices and vectors.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render_with, walkthrough_with_display};
use math_core::Opts;
use math_core::ast::MethodId;
use math_steps::{DidacticSolution, Locale};

type Case = (&'static str, &'static str, Option<MethodId>);

/// Matrix arithmetic, determinants, Gauss-Jordan inverses, rank, eigen and
/// vector dot/cross/norm families.
const CASES: &[Case] = &[
    (
        "matrix_add",
        "{mat({mat_row({1},{2})},{mat_row({3},{4})})+mat({mat_row({5},{6})},{mat_row({7},{8})})}",
        None,
    ),
    (
        "matrix_subtract",
        "{mat({mat_row({5},{6})},{mat_row({7},{8})})-mat({mat_row({1},{2})},{mat_row({3},{4})})}",
        None,
    ),
    (
        "matrix_multiply",
        "{mat({mat_row({1},{2})},{mat_row({3},{4})})*mat({mat_row({5},{6})},{mat_row({7},{8})})}",
        None,
    ),
    (
        "matrix_det_2x2",
        "{det({mat({mat_row({1},{2})},{mat_row({3},{4})})})}",
        None,
    ),
    (
        "matrix_det_3x3",
        "{det({mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})},{mat_row({7},{8},{10})})})}",
        None,
    ),
    (
        "matrix_inverse_2x2",
        "{mat({mat_row({1},{2})},{mat_row({3},{4})})}",
        Some(MethodId::MatrixInverse),
    ),
    (
        "matrix_inverse_3x3",
        "{mat({mat_row({2},{1},{0})},{mat_row({1},{2},{1})},{mat_row({0},{1},{2})})}",
        Some(MethodId::MatrixInverse),
    ),
    (
        "matrix_rank",
        "{mat({mat_row({1},{2},{3})},{mat_row({2},{4},{6})},{mat_row({0},{1},{1})})}",
        Some(MethodId::MatrixRank),
    ),
    (
        "matrix_eigen",
        "{mat({mat_row({2},{0})},{mat_row({0},{3})})}",
        Some(MethodId::MatrixEigen),
    ),
    (
        "vector_dot",
        "{mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})})}",
        Some(MethodId::VectorOps),
    ),
    (
        "vector_cross",
        "{mat({mat_row({1},{2},{3})})*mat({mat_row({4},{5},{6})})}",
        Some(MethodId::VectorOps),
    ),
    ("vector_norm", "{abs({mat({mat_row({3},{4})})})}", None),
];

fn opts(method: Option<MethodId>) -> Opts {
    match method {
        Some(method) => Opts::new().with_method(method),
        None => Opts::new(),
    }
}

fn snap(slug: &str, locale: Locale, card: &DidacticSolution) {
    assert!(card.verified, "unverified snapshot: {slug}");
    let rendered = walkthrough_with_display(card);
    assert_clean(&rendered);
    let code = if locale == Locale::En { "en" } else { "ru" };
    insta::assert_snapshot!(format!("{slug}_{code}"), rendered);
}

#[test]
fn m4_matrix_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body, method) in CASES {
        for locale in [Locale::En, Locale::Ru] {
            snap(slug, locale, &render_with(body, &opts(*method), locale));
        }
    }
}
