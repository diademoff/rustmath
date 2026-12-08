//! Unit tests for matrix answer text and Gauss-Jordan dividers.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{Answer, Confidence, Expr, MatrixStepKind, Obligation, RuleId, Step};

use crate::card::Locale;
use crate::catalog::Catalog;
use crate::render_answer_text::answer_expr_text;
use crate::render_spans::render_answer_text;
use crate::render_step_detail::augmented_col;

fn matrix(rows: Vec<Vec<i64>>) -> Expr {
    Expr::matrix(
        rows.into_iter()
            .map(|row| row.into_iter().map(Expr::int).collect())
            .collect(),
    )
}

#[test]
fn matrix_answers_render_as_brackets_without_protocol_syntax() {
    let answer = Answer::Expr(matrix(vec![vec![1, 2]]));
    let catalog = Catalog::embedded().unwrap();
    let text = render_answer_text(&answer, &catalog, Locale::En, Confidence::Proved, false);
    assert_eq!(text, "[[1, 2]]");
    assert!(!text.contains("{mat_row("));
    assert_eq!(
        answer_expr_text(&matrix(vec![vec![1, 2]]), false),
        "[[1, 2]]"
    );
}

#[test]
fn matrix_multi_step_solutions_render_in_both_locales() {
    let inverse_opts = math_core::Opts::new().with_method(math_core::ast::MethodId::MatrixInverse);
    let eigen_opts = math_core::Opts::new().with_method(math_core::ast::MethodId::MatrixEigen);
    let cases = [
        (matrix(vec![vec![1, 2], vec![3, 4]]), inverse_opts),
        (matrix(vec![vec![2, 1], vec![1, 2]]), eigen_opts),
    ];
    for (problem, opts) in cases {
        let solution = math_core::solve(&problem, &opts).unwrap();
        for locale in [Locale::En, Locale::Ru] {
            let rendered = crate::render_solution(&solution, locale).unwrap();
            assert!(!rendered.steps.is_empty());
        }
    }
}

#[test]
fn inverse_row_ops_keep_the_divider_on_both_sides() {
    let before = matrix(vec![vec![1, 2]]);
    let after = matrix(vec![vec![1, 0]]);
    let step = Step::transform(
        RuleId::new("matrix_row_op"),
        before.clone(),
        after.clone(),
        Obligation::MatrixStep {
            kind: MatrixStepKind::RowOp,
        },
        Confidence::Proved,
        vec![],
    );
    assert_eq!(augmented_col(&before, &step), Some(1));
    assert_eq!(augmented_col(&after, &step), Some(1));
}
