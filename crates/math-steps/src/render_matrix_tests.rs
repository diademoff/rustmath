//! Unit tests for matrix answer text and Gauss-Jordan dividers.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{Answer, Confidence, Expr, MatrixStepKind, Obligation, RuleId, Step};

use crate::card::Locale;
use crate::catalog::Catalog;
use crate::render_answer_text::answer_expr_text;
use crate::render_spans::render_answer_text;
use crate::render_step_detail::augmented_col;
use math_core::display_ast::{DisplayNodeKind, expr_to_display};

#[test]
fn vector_products_show_operands_and_ordered_components() {
    let u = matrix(vec![vec![7, 1, 5]]);
    let v = matrix(vec![vec![3, 8, 4]]);
    for kind in [
        math_core::ast::FuncKind::Dot,
        math_core::ast::FuncKind::Cross,
    ] {
        let problem = Expr::func(kind, vec![u.clone(), v.clone()]);
        let solution = math_core::solve(&problem, &math_core::Opts::new()).unwrap();
        let cards = crate::render_solution(&solution, Locale::Fr).unwrap();
        let first = &cards.steps[0];
        let DisplayNodeKind::Mul { factors } = &first.before_display.as_ref().unwrap().node else {
            panic!("expected infix vector product")
        };
        let cross = kind == math_core::ast::FuncKind::Cross;
        for factor in factors {
            assert!(
                matches!(&factor.node, DisplayNodeKind::Matrix { rows, .. } if rows.len() == if cross { 3 } else { 1 })
            );
        }
        if !cross {
            let DisplayNodeKind::Add { terms } = &first.after_display.as_ref().unwrap().node else {
                panic!("expected component sum")
            };
            for (term, (a, b)) in terms.iter().zip([(7, 3), (1, 8), (5, 4)]) {
                assert_eq!(
                    term.node,
                    DisplayNodeKind::Mul {
                        factors: vec![
                            expr_to_display(&Expr::int(a)),
                            expr_to_display(&Expr::int(b))
                        ]
                    }
                );
            }
        }
    }
}

#[test]
fn product_keeps_zero_terms() {
    let problem = Expr::mul(vec![
        matrix(vec![vec![1, 2], vec![3, 4]]),
        matrix(vec![vec![2, 0], vec![1, 3]]),
    ]);
    let solution = math_core::solve(&problem, &math_core::Opts::new()).unwrap();
    let cards = crate::render_solution(&solution, Locale::Fr).unwrap();
    let DisplayNodeKind::Matrix { rows, .. } = &cards.steps[0].after_display.as_ref().unwrap().node
    else {
        panic!("expected matrix")
    };
    assert!(matches!(&rows[0][1].node, DisplayNodeKind::Add { terms } if terms.len() == 2));
}

#[test]
fn inverse_and_eigen_titles_show_the_work() {
    use math_core::ast::MethodId;
    for (problem, method, index, count) in [
        (
            matrix(vec![vec![4, 7], vec![2, 6]]),
            MethodId::MatrixInverse,
            1,
            4,
        ),
        (
            matrix(vec![vec![2, 1], vec![1, 2]]),
            MethodId::MatrixEigen,
            1,
            6,
        ),
    ] {
        let solution =
            math_core::solve(&problem, &math_core::Opts::new().with_method(method)).unwrap();
        let cards = crate::render_solution(&solution, Locale::Fr).unwrap();
        let title = &cards.steps[index].title_spans;
        assert!(
            title
                .iter()
                .filter(|s| matches!(s, crate::card::TextSpan::Math { .. }))
                .count()
                >= count,
            "{title:?}"
        );
    }
}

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
fn coordinate_and_extremum_pairs_render_without_protocol_names() {
    let tuple = |args| Expr::func_call(math_core::SymbolId::new("tuple_expr"), 0, args);
    let coords = tuple(vec![Expr::rat(4, 13), Expr::rat(6, 13)]);
    assert_eq!(answer_expr_text(&coords, false), "(4/13, 6/13)");
    let value = tuple(vec![coords, Expr::rat(7, 3)]);
    assert_eq!(answer_expr_text(&value, true), "((4/13, 6/13), 2 1/3)");
    let unknown = tuple(vec![Expr::int(2)]);
    assert_eq!(answer_expr_text(&unknown, false), unknown.to_string());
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
