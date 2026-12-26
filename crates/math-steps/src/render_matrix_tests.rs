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
fn extrema_in_plain_comparisons_keep_the_set_and_its_domain() {
    let call = |name, args| Expr::func_call(math_core::SymbolId::new(name), 0, args);
    let x = Expr::sym("x");
    let reals = call("set_R", vec![Expr::int(0)]);
    let bound = call("set_in", vec![x.clone(), reals]);
    let equation = Expr::rel(
        math_core::RelOp::Eq,
        Expr::pow(x.clone(), Expr::int(2)),
        Expr::int(4),
    );
    let roots = |var| call("set_builder", vec![var, equation.clone()]);
    let left = call("opt_max", vec![roots(x)]);
    let right = call("opt_min", vec![roots(bound)]);
    let answer = Expr::rel(math_core::RelOp::Gt, left, right);
    assert_eq!(
        answer_expr_text(&answer, false),
        "max({x | x^2 = 4}) > min({x ∈ ℝ | x^2 = 4})"
    );
    let list = call("set_list", vec![Expr::rat(7, 3), Expr::int(4)]);
    assert_eq!(
        answer_expr_text(&call("opt_min", vec![list]), true),
        "min(2 1/3, 4)"
    );
    let other = call("opt_min", vec![Expr::sym("x")]);
    assert_eq!(answer_expr_text(&other, false), other.to_string());
}

#[test]
fn extrema_distinguish_points_from_values_and_preserve_unrecognized_domains() {
    let call = |name, args| Expr::func_call(math_core::SymbolId::new(name), 0, args);
    let x = Expr::sym("x");
    let square = Expr::pow(x.clone(), Expr::int(2));
    let on = |set| call("set_in", vec![x.clone(), set]);
    let argmin = |dom| call("opt_argmin", vec![dom, square.clone()]);
    let interval = call("interval_oc", vec![Expr::int(-1), Expr::int(4)]);
    assert_eq!(
        answer_expr_text(&argmin(on(interval)), false),
        "arg min_{x ∈ (-1, 4]}(x^2)"
    );
    let real = call("set_R", vec![Expr::int(0)]);
    let excluded = Expr::mul(vec![Expr::rat(1, 2), call("set_Z", vec![Expr::int(0)])]);
    let domain = on(call("set_diff", vec![real, excluded]));
    let maximum = call("opt_max", vec![domain, square.clone()]);
    assert_eq!(
        answer_expr_text(&maximum, false),
        "max_{x ∈ ℝ ∖ (1/2)ℤ}(x^2)"
    );
    let set = |name| call(name, vec![Expr::int(0)]);
    let inner = call("set_diff", vec![set("set_Z"), set("set_N")]);
    let nested = on(call("set_diff", vec![set("set_R"), inner]));
    assert_eq!(
        answer_expr_text(&argmin(nested), false),
        "arg min_{x ∈ ℝ ∖ (ℤ ∖ ℕ)}(x^2)"
    );
    for unknown in [
        argmin(on(call("set_R", vec![Expr::int(7)]))),
        argmin(on(call("interval_oc", vec![Expr::int(1)]))),
        argmin(Expr::sym("y")),
        call("opt_min", vec![x.clone(), square.clone(), Expr::int(3)]),
        Expr::func_call(math_core::SymbolId::new("opt_min"), 1, vec![x, square]),
    ] {
        assert_eq!(answer_expr_text(&unknown, false), unknown.to_string());
    }
}

#[test]
fn comparison_calculations_use_the_full_witness_on_a_circle() {
    let call = |name, args| Expr::func_call(math_core::SymbolId::new(name), 0, args);
    let (x, y) = (Expr::sym("x"), Expr::sym("y"));
    let square = |x| Expr::pow(x, Expr::int(2));
    let eq = |l, r| Expr::rel(math_core::RelOp::Eq, l, r);
    let constraint = eq(
        Expr::add(vec![square(x.clone()), square(y.clone())]),
        Expr::int(1),
    );
    let assignments = Expr::system(vec![
        eq(x.clone(), Expr::int(1)),
        eq(y.clone(), Expr::int(0)),
    ]);
    for domain in [constraint.clone(), Expr::system(vec![constraint])] {
        let opt = call("opt_max", vec![domain, x.clone()]);
        let before = call("compare_real", vec![opt.clone(), Expr::int(0)]);
        let after = Expr::rel(math_core::RelOp::Gt, opt, Expr::int(0));
        let step = Step::transform(
            RuleId::new("opt_extremum_cert"),
            before,
            after.clone(),
            Obligation::ExprIdentity,
            Confidence::Proved,
            vec![Expr::int(1), assignments.clone()],
        );
        let rows = crate::render_school_exact::rows(&step, &Answer::Expr(after)).unwrap();
        assert!(rows.contains(&vec![x.clone(), Expr::int(1)]));
        assert!(rows.contains(&vec![y.clone(), Expr::int(0)]));
        assert!(rows.contains(&vec![
            Expr::add(vec![square(Expr::int(1)), square(Expr::int(0))]),
            Expr::int(1)
        ]));
    }
}

#[test]
fn extrema_do_not_display_an_excluded_witness() {
    let call = |name, args| Expr::func_call(math_core::SymbolId::new(name), 0, args);
    let pi = Expr::constant(math_core::MathConst::Pi);
    let theta = |n| Expr::mul(vec![Expr::rat(1, n), pi.clone()]);
    let x = Expr::sym("x");
    let abs = |kind| {
        Expr::func(
            math_core::FuncKind::Abs,
            vec![Expr::func(kind, vec![x.clone()])],
        )
    };
    let obj = Expr::add(vec![
        abs(math_core::FuncKind::Tan),
        abs(math_core::FuncKind::Cot),
    ]);
    for n in [2, 4, 8] {
        let excluded = Expr::mul(vec![theta(n), call("set_Z", vec![Expr::int(0)])]);
        let set = call(
            "set_diff",
            vec![call("set_R", vec![Expr::int(0)]), excluded],
        );
        let domain = call("set_in", vec![x.clone(), set]);
        let step = Step::transform(
            RuleId::new("opt_extremum_cert"),
            call("opt_min", vec![domain, obj.clone()]),
            Expr::int(2),
            Obligation::ExprIdentity,
            Confidence::Proved,
            vec![theta(4)],
        );
        let rows = crate::render_school_exact::rows(&step, &Answer::Expr(Expr::int(2)));
        assert_eq!(rows.is_some(), n == 2, "excluded (π/{n})ℤ");
    }
}

#[test]
fn comparing_an_optimizer_substitutes_the_location_but_compares_the_requested_quantity() {
    let call = |name, args| Expr::func_call(math_core::SymbolId::new(name), 0, args);
    let x = Expr::sym("x");
    let objective = |x| Expr::add(vec![Expr::pow(x, Expr::int(2)), Expr::int(3)]);
    for (name, value, witness, op) in [
        ("opt_argmin", 0, 3, math_core::RelOp::Gt),
        ("opt_min", 3, 0, math_core::RelOp::Lt),
    ] {
        let opt = call(name, vec![x.clone(), objective(x.clone())]);
        let before = call("compare_real", vec![Expr::int(2), opt.clone()]);
        let after = Expr::rel(op, Expr::int(2), opt);
        let step = Step::transform(
            RuleId::new("opt_extremum_cert"),
            before,
            after.clone(),
            Obligation::ExprIdentity,
            Confidence::Proved,
            vec![Expr::int(value), Expr::int(witness)],
        );
        let rows = crate::render_school_exact::rows(&step, &Answer::Expr(after)).unwrap();
        assert!(rows.contains(&vec![Expr::sym("x"), Expr::int(0)]));
        assert!(rows.contains(&vec![objective(Expr::int(0)), Expr::int(3)]));
        assert_eq!(
            rows.last(),
            Some(&vec![Expr::rel(op, Expr::int(2), Expr::int(value))])
        );
        assert!(crate::render_school_exact::rows(&step, &Answer::Expr(Expr::int(1))).is_none());
    }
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
