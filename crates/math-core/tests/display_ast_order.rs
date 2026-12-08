//! Textbook ordering, numeric root sorting and interval DTO tests for `display_ast`.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::display_ast::{
    AtomKind, DisplayNode, DisplayNodeKind, DisplayOpts, EndpointDto, MatrixDelim, StackDelim,
    UnaryOp, expr_to_display, expr_to_display_with_opts, interval_set_to_display,
    sort_roots_for_display,
};
use math_core::num::Int;
use math_core::verify::fixtures;
use math_core::{
    Bound, CoreNode, CoreNodeType, Expr, FuncKind, Interval, MathConst, Root, SymbolId,
};

#[test]
fn sum_orders_terms_by_descending_polynomial_degree() {
    let expr = Expr::add(vec![
        Expr::int(6),
        Expr::pow(Expr::sym("x"), Expr::int(2)),
        Expr::mul(vec![Expr::int(-5), Expr::sym("x")]),
    ]);
    let DisplayNodeKind::Add { terms } = expr_to_display(&expr).node else {
        panic!("expected Add");
    };
    assert_eq!(terms.len(), 3);
    assert!(matches!(terms[0].node, DisplayNodeKind::Pow { .. }));
    assert!(matches!(
        terms[1].node,
        DisplayNodeKind::Unary {
            op: UnaryOp::Neg,
            ..
        }
    ));
    assert_eq!(terms[2], DisplayNode::atom(AtomKind::Number, "6"));
}

#[test]
fn sum_orders_ode_terms_by_descending_derivative_order() {
    let expr = Expr::add(vec![
        Expr::sym("y"),
        Expr::Deriv {
            body: Box::new(Expr::sym("y")),
            var: None,
            order: 2,
        },
        Expr::mul(vec![
            Expr::int(-3),
            Expr::Deriv {
                body: Box::new(Expr::sym("y")),
                var: None,
                order: 1,
            },
        ]),
    ]);
    let DisplayNodeKind::Add { terms } = expr_to_display(&expr).node else {
        panic!("expected Add");
    };
    assert!(matches!(
        terms[0].node,
        DisplayNodeKind::Prime { order: 2, .. }
    ));
    assert!(matches!(
        terms[1].node,
        DisplayNodeKind::Unary {
            op: UnaryOp::Neg,
            ..
        }
    ));
    assert_eq!(terms[2], DisplayNode::atom(AtomKind::Symbol, "y"));
}

#[test]
fn reciprocal_of_sum_orders_denominator_terms_without_extra_parens() {
    let expr = Expr::pow(
        Expr::add(vec![Expr::int(-1), Expr::sym("x")]),
        Expr::int(-1),
    );
    let DisplayNodeKind::Frac { num, den } = expr_to_display(&expr).node else {
        panic!("expected Frac");
    };
    assert_eq!(*num, DisplayNode::atom(AtomKind::Number, "1"));
    let DisplayNodeKind::Add { terms } = den.node else {
        panic!("expected Add denominator");
    };
    assert_eq!(terms[0], DisplayNode::atom(AtomKind::Symbol, "x"));
    assert!(matches!(
        terms[1].node,
        DisplayNodeKind::Unary {
            op: UnaryOp::Neg,
            ..
        }
    ));
}

#[test]
fn real_constant_precedes_pure_imaginary_term() {
    let expr = Expr::add(vec![
        Expr::mul(vec![Expr::int(2), Expr::constant(MathConst::I)]),
        Expr::int(3),
    ]);
    let DisplayNodeKind::Add { terms } = expr_to_display(&expr).node else {
        panic!("expected Add");
    };
    assert_eq!(terms[0], DisplayNode::atom(AtomKind::Number, "3"));
    assert!(matches!(terms[1].node, DisplayNodeKind::Mul { .. }));
}

#[test]
fn roots_sort_by_numeric_value_including_big_integers() {
    let sqrt_two = Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]);
    let negative_sqrt_two = Expr::mul(vec![Expr::int(-1), sqrt_two.clone()]);
    let huge = Expr::Int(Int::parse_decimal("10000000000000000000000000").expect("big int"));
    let roots = vec![
        fixtures::root(huge.clone(), 1),
        fixtures::root(Expr::int(1), 1),
        fixtures::root(Expr::rat(-5, 2), 1),
        fixtures::root(sqrt_two.clone(), 1),
        fixtures::root(negative_sqrt_two.clone(), 1),
    ];
    let sorted: Vec<Expr> = sort_roots_for_display(&roots)
        .into_iter()
        .map(|root| root.expr)
        .collect();
    assert_eq!(
        sorted,
        vec![
            Expr::rat(-5, 2),
            negative_sqrt_two,
            Expr::int(1),
            sqrt_two,
            huge,
        ]
    );
}

#[test]
fn non_real_roots_follow_real_roots_in_expression_order() {
    let complex = Expr::add(vec![Expr::int(1), Expr::constant(MathConst::I)]);
    let roots: Vec<Root> = vec![
        fixtures::root(Expr::sym("z"), 1),
        fixtures::root(complex.clone(), 1),
        fixtures::root(Expr::int(2), 1),
    ];
    let sorted: Vec<Expr> = sort_roots_for_display(&roots)
        .into_iter()
        .map(|root| root.expr)
        .collect();
    assert_eq!(sorted, vec![Expr::int(2), Expr::sym("z"), complex]);
}

#[test]
fn interval_sets_map_to_endpoint_dtos() {
    let finite = Interval::new(Bound::closed(Expr::int(1)), Bound::open(Expr::int(3)))
        .expect("valid interval");
    let display = interval_set_to_display(&[finite, Interval::all_reals()]);
    let DisplayNodeKind::IntervalSet { items } = display.node else {
        panic!("expected interval set");
    };
    assert_eq!(
        items[0].lower,
        EndpointDto::Finite {
            value: DisplayNode::atom(AtomKind::Number, "1"),
            inclusive: true,
        }
    );
    assert_eq!(
        items[0].upper,
        EndpointDto::Finite {
            value: DisplayNode::atom(AtomKind::Number, "3"),
            inclusive: false,
        }
    );
    assert_eq!(items[1].lower, EndpointDto::NegInf);
    assert_eq!(items[1].upper, EndpointDto::PosInf);
}

#[test]
fn matrix_determinant_funccall_and_opaque_convert() {
    let inner = Expr::matrix(vec![vec![Expr::int(9)]]);
    let matrix = Expr::matrix(vec![
        vec![Expr::int(1), inner],
        vec![Expr::int(3), Expr::int(4)],
    ]);
    let opts = DisplayOpts {
        augmented_col: Some(1),
        stack_delim: StackDelim::Brace,
        mixed_answers: false,
    };
    let DisplayNodeKind::Matrix {
        delim,
        augmented_col,
        rows,
    } = expr_to_display_with_opts(&matrix, opts).node
    else {
        panic!("expected outer matrix");
    };
    assert_eq!(delim, MatrixDelim::Bracket);
    assert_eq!(augmented_col, Some(1));
    assert!(matches!(
        rows[0][1].node,
        DisplayNodeKind::Matrix {
            augmented_col: None,
            ..
        }
    ));
    let plain = Expr::matrix(vec![vec![Expr::int(1), Expr::int(2)]]);
    assert!(matches!(
        expr_to_display(&Expr::det(plain)).node,
        DisplayNodeKind::Matrix {
            delim: MatrixDelim::Bar,
            ..
        }
    ));
    assert!(matches!(
        expr_to_display(&Expr::det(Expr::sym("A"))).node,
        DisplayNodeKind::Func { ref name, .. } if name == "det"
    ));
    assert!(matches!(
        expr_to_display(&Expr::func_call(SymbolId::new("y"), 1, vec![Expr::int(2)])).node,
        DisplayNodeKind::Func { ref name, order: 1, .. } if name == "y"
    ));
    let opaque = Expr::opaque(CoreNode::leaf(CoreNodeType::Text, "raw"));
    assert_eq!(
        expr_to_display(&opaque),
        DisplayNode::atom(AtomKind::Symbol, "TEXT(raw)")
    );
}
