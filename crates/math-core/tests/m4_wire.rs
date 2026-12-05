//! M4-01 contract tests: wire promotions, pinned order, canon rules and options.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{CoreNode, CoreNodeType, Expr, FuncKind, MathConst, RelOp, SymbolId};
use math_core::{to_core_node, to_expr};

fn var(name: &str) -> CoreNode {
    CoreNode::leaf(CoreNodeType::Variable, name)
}

fn num(value: &str) -> CoreNode {
    CoreNode::leaf(CoreNodeType::Constant, value)
}

fn node(kind: CoreNodeType, children: Vec<CoreNode>) -> CoreNode {
    CoreNode::branch(kind, children)
}

fn row(cells: Vec<CoreNode>) -> CoreNode {
    node(CoreNodeType::MatrixRow, cells)
}

fn matrix(rows: Vec<Vec<CoreNode>>) -> CoreNode {
    node(CoreNodeType::Matrix, rows.into_iter().map(row).collect())
}

fn roundtrip(expr: &Expr) -> Expr {
    to_expr(&to_core_node(expr)).unwrap()
}

fn two_by_two() -> CoreNode {
    matrix(vec![vec![num("1"), num("2")], vec![num("3"), num("4")]])
}

fn matrix_a() -> Expr {
    Expr::matrix(vec![vec![Expr::sym("a")]])
}

#[test]
fn matrix_wire_round_trip() {
    let expr = to_expr(&two_by_two()).unwrap();
    assert_eq!(
        expr,
        Expr::matrix(vec![
            vec![Expr::int(1), Expr::int(2)],
            vec![Expr::int(3), Expr::int(4)],
        ])
    );
    assert_eq!(roundtrip(&expr), expr);
}

#[test]
fn nested_matrix_is_rejected() {
    let nested = matrix(vec![vec![num("1")]]);
    let outer = node(CoreNodeType::Matrix, vec![row(vec![nested])]);
    let error = to_expr(&outer).unwrap_err();
    assert_eq!(error.code, "matrix_dim_or_nesting");
}

#[test]
fn rel_and_system_cells_are_rejected() {
    let rel = node(CoreNodeType::Equals, vec![num("1"), num("1")]);
    let matrix_rel = node(CoreNodeType::Matrix, vec![row(vec![rel])]);
    let error = to_expr(&matrix_rel).unwrap_err();
    assert_eq!(error.code, "matrix_dim_or_nesting");
    let system = node(
        CoreNodeType::System,
        vec![node(CoreNodeType::Equals, vec![num("1"), num("1")])],
    );
    let matrix_system = node(CoreNodeType::Matrix, vec![row(vec![system])]);
    let error = to_expr(&matrix_system).unwrap_err();
    assert_eq!(error.code, "matrix_dim_or_nesting");
}

#[test]
fn arg_wire_round_trip() {
    let wire = node(CoreNodeType::Function, vec![var("arg"), num("3")]);
    let expr = to_expr(&wire).unwrap();
    assert_eq!(expr, Expr::func(FuncKind::Arg, vec![Expr::int(3)]));
    assert_eq!(roundtrip(&expr), expr);
    let nested = Expr::func(
        FuncKind::Arg,
        vec![Expr::add(vec![Expr::int(1), Expr::sym("x")])],
    );
    assert_eq!(roundtrip(&nested), nested);
}

#[test]
fn zero_arg_func_call_is_rejected() {
    let wire = node(CoreNodeType::Function, vec![var("y")]);
    assert!(to_expr(&wire).is_err());
    let wire = node(CoreNodeType::EvaluateExpression, vec![var("y"), num("1")]);
    assert!(to_expr(&wire).is_err());
}

#[test]
fn non_rectangular_matrix_is_rejected() {
    let bad = node(
        CoreNodeType::Matrix,
        vec![row(vec![num("1"), num("2")]), row(vec![num("3")])],
    );
    assert!(to_expr(&bad).is_err());
}

#[test]
fn oversized_matrix_is_rejected() {
    let bad = node(
        CoreNodeType::Matrix,
        (0..6).map(|_| row(vec![num("1")])).collect(),
    );
    assert!(to_expr(&bad).is_err());
}

#[test]
fn determinant_variants_round_trip() {
    for kind in [
        CoreNodeType::Determinant,
        CoreNodeType::Determinant2,
        CoreNodeType::Determinant3,
        CoreNodeType::Determinant3Sarrus,
        CoreNodeType::Determinant4,
        CoreNodeType::Determinant5,
    ] {
        let expr = to_expr(&node(kind, vec![two_by_two()])).unwrap();
        assert_eq!(expr, Expr::det(to_expr(&two_by_two()).unwrap()));
        assert_eq!(roundtrip(&expr), expr);
    }
}

#[test]
fn sum_wire_round_trip() {
    let wire = node(
        CoreNodeType::SigmaDefinite,
        vec![var("i"), num("1"), num("5"), var("i")],
    );
    let expr = to_expr(&wire).unwrap();
    assert_eq!(
        expr,
        Expr::sum(
            Expr::sym("i"),
            SymbolId::new("i"),
            Expr::int(1),
            Expr::int(5)
        )
    );
    assert_eq!(roundtrip(&expr), expr);
}

#[test]
fn sum_binds_body_variable_only() {
    let expr = Expr::sum(
        Expr::add(vec![Expr::sym("i"), Expr::sym("n")]),
        SymbolId::new("i"),
        Expr::int(1),
        Expr::sym("k"),
    );
    let free: Vec<String> = expr
        .free_symbols()
        .into_iter()
        .map(|name| name.as_str().to_owned())
        .collect();
    assert_eq!(free, vec!["k".to_owned(), "n".to_owned()]);
}

#[test]
fn factorial_wire_round_trip() {
    let expr = to_expr(&node(CoreNodeType::Factorial, vec![num("5")])).unwrap();
    assert_eq!(expr, Expr::func(FuncKind::Factorial, vec![Expr::int(5)]));
    assert_eq!(roundtrip(&expr), expr);
}

#[test]
fn choose_wire_variants_round_trip() {
    for kind in [
        CoreNodeType::Choose,
        CoreNodeType::ChooseLeftSubscriptRightSubscript,
        CoreNodeType::ChooseLocalize,
    ] {
        let expr = to_expr(&node(kind, vec![num("5"), num("2")])).unwrap();
        assert_eq!(
            expr,
            Expr::func(FuncKind::Choose, vec![Expr::int(5), Expr::int(2)])
        );
        assert_eq!(roundtrip(&expr), expr);
    }
}

#[test]
fn permutation_wire_variants_round_trip() {
    for kind in [
        CoreNodeType::PartialPermutationLeftSubscriptRightSubscript,
        CoreNodeType::Variation,
    ] {
        let expr = to_expr(&node(kind, vec![num("5"), num("2")])).unwrap();
        assert_eq!(
            expr,
            Expr::func(FuncKind::Perm, vec![Expr::int(5), Expr::int(2)])
        );
        assert_eq!(roundtrip(&expr), expr);
    }
}

#[test]
fn empty_imaginary_is_the_unit() {
    let expr = to_expr(&CoreNode::empty(CoreNodeType::Imaginary)).unwrap();
    assert_eq!(expr, Expr::constant(MathConst::I));
    assert_eq!(roundtrip(&expr), expr);
}

#[test]
fn empty_child_imaginary_is_the_unit() {
    let wire = node(
        CoreNodeType::Imaginary,
        vec![CoreNode::empty(CoreNodeType::Empty)],
    );
    assert_eq!(to_expr(&wire).unwrap(), Expr::constant(MathConst::I));
}

#[test]
fn non_empty_imaginary_is_typed_im() {
    let wire = node(CoreNodeType::Imaginary, vec![num("3")]);
    let expr = to_expr(&wire).unwrap();
    assert_eq!(expr, Expr::func(FuncKind::Im, vec![Expr::int(3)]));
    assert_eq!(roundtrip(&expr), expr);
}

#[test]
fn real_and_conjugate_wire_round_trip() {
    let real = to_expr(&node(CoreNodeType::Real, vec![num("3")])).unwrap();
    assert_eq!(real, Expr::func(FuncKind::Re, vec![Expr::int(3)]));
    assert_eq!(roundtrip(&real), real);
    let conj = to_expr(&node(CoreNodeType::Conjugate, vec![num("3")])).unwrap();
    assert_eq!(conj, Expr::func(FuncKind::Conj, vec![Expr::int(3)]));
    assert_eq!(roundtrip(&conj), conj);
}

#[test]
fn function_call_wire_round_trip() {
    let wire = node(CoreNodeType::Function, vec![var("y"), num("0")]);
    let expr = to_expr(&wire).unwrap();
    assert_eq!(
        expr,
        Expr::func_call(SymbolId::new("y"), 0, vec![Expr::int(0)])
    );
    assert_eq!(roundtrip(&expr), expr);
    assert_eq!(expr.free_symbols().len(), 1);
}

#[test]
fn evaluation_wire_round_trip() {
    let wire = node(
        CoreNodeType::EvaluateExpression,
        vec![var("y"), num("1"), num("0")],
    );
    let expr = to_expr(&wire).unwrap();
    assert_eq!(
        expr,
        Expr::func_call(SymbolId::new("y"), 1, vec![Expr::int(0)])
    );
    assert_eq!(roundtrip(&expr), expr);
}

#[test]
fn pinned_ord_rank_is_monotone() {
    let variants = vec![
        Expr::int(0),
        Expr::rat(1, 2),
        Expr::constant(MathConst::Pi),
        Expr::sym("x"),
        Expr::pow(Expr::int(2), Expr::int(3)),
        Expr::mul(vec![Expr::int(2), Expr::sym("x")]),
        Expr::add(vec![Expr::int(1), Expr::sym("x")]),
        Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]),
        Expr::rel(RelOp::Eq, Expr::int(1), Expr::int(2)),
        Expr::system(vec![Expr::rel(RelOp::Eq, Expr::int(1), Expr::int(1))]),
        Expr::deriv(Expr::sym("x"), Some(SymbolId::new("x")), 1),
        Expr::limit(
            Expr::sym("x"),
            None,
            Expr::int(0),
            math_core::LimitDir::Both,
        ),
        Expr::integral(Expr::sym("x"), None, None),
        Expr::eval_bar(Expr::sym("x"), None, Expr::int(0), Expr::int(1)),
        Expr::sum(
            Expr::sym("i"),
            SymbolId::new("i"),
            Expr::int(1),
            Expr::int(2),
        ),
        matrix_a(),
        Expr::det(matrix_a()),
        Expr::func_call(SymbolId::new("y"), 0, vec![Expr::int(0)]),
        Expr::opaque(CoreNode::leaf(CoreNodeType::Text, "x")),
    ];
    assert!(variants.windows(2).all(|pair| pair[0] < pair[1]));
}
