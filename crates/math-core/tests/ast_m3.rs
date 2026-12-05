//! M3 AST promotion and round-trip tests.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    CoreNode, CoreNodeType, Expr, FuncKind, LimitDir, MathConst, Opts, RelOp, SymbolId,
};
use math_core::{parse_protocol, to_core_node, to_expr};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn roundtrip(input: &str) -> Expr {
    let original = expr(input);
    to_expr(&to_core_node(&original)).unwrap()
}

fn assert_roundtrip(input: &str) {
    assert_eq!(roundtrip(input), expr(input), "{input}");
}

fn sym(name: &str) -> SymbolId {
    SymbolId::new(name)
}

fn names(value: &Expr) -> Vec<String> {
    value
        .free_symbols()
        .into_iter()
        .map(|symbol| symbol.as_str().to_owned())
        .collect()
}

#[test]
fn sin_cos_roundtrip() {
    for input in ["{sin({x})}", "{cos({x})}"] {
        assert_roundtrip(input);
    }
    assert!(matches!(expr("{sin({x})}"), Expr::Func(FuncKind::Sin, _)));
}

#[test]
fn tan_cot_sec_csc_roundtrip() {
    for input in ["{tan({x})}", "{cot({x})}", "{sec({x})}", "{csc({x})}"] {
        assert_roundtrip(input);
    }
}

#[test]
fn inverse_trig_roundtrip() {
    for input in [
        "{asin({x})}",
        "{acos({x})}",
        "{atan({x})}",
        "{acot({x})}",
        "{asec({x})}",
        "{acsc({x})}",
    ] {
        assert_roundtrip(input);
    }
}

#[test]
fn hyperbolic_roundtrip() {
    for input in [
        "{sinh({x})}",
        "{cosh({x})}",
        "{tanh({x})}",
        "{coth({x})}",
        "{sech({x})}",
        "{csch({x})}",
    ] {
        assert_roundtrip(input);
    }
}

#[test]
fn inverse_hyperbolic_roundtrip() {
    for input in [
        "{asinh({x})}",
        "{acosh({x})}",
        "{atanh({x})}",
        "{acoth({x})}",
        "{asech({x})}",
        "{acsch({x})}",
    ] {
        assert_roundtrip(input);
    }
}

#[test]
fn sign_roundtrip() {
    assert_roundtrip("{sign({x})}");
}

#[test]
fn degree_roundtrip() {
    assert_roundtrip("{deg({30})}");
    assert_eq!(
        expr("{deg({30})}"),
        Expr::mul(vec![
            Expr::int(30),
            Expr::constant(MathConst::Pi),
            Expr::pow(Expr::int(180), Expr::int(-1)),
        ])
    );
}

#[test]
fn composed_degree_roundtrip() {
    assert_roundtrip("{sin({deg({45})})}");
}

#[test]
fn infinity_roundtrip() {
    assert_roundtrip("{inf}");
    assert!(expr("{inf}").is_pos_infinity());
}

#[test]
fn negative_infinity_roundtrip() {
    let node = CoreNode::branch(
        CoreNodeType::Negative,
        vec![CoreNode::leaf(CoreNodeType::Constant, "∞")],
    );
    let value = to_expr(&node).unwrap();
    assert!(value.is_neg_infinity());
    assert_eq!(to_core_node(&value).kind, CoreNodeType::Negative);
    assert_eq!(to_expr(&to_core_node(&value)).unwrap(), value);
}

#[test]
fn derivation_prime_roundtrip() {
    assert_roundtrip("{derivation_prime({x^2})}");
}

#[test]
fn prime_roundtrip() {
    assert_roundtrip("{prime({x^2})}");
}

#[test]
fn derivation2_prime_roundtrip() {
    assert_roundtrip("{derivation2_prime({x^2})}");
}

#[test]
fn derivation_diff_roundtrip() {
    assert_roundtrip("{derivation_diff({x},{x^2})}");
    assert!(matches!(
        expr("{derivation_diff({x},{x^2})}"),
        Expr::Deriv {
            var: Some(_),
            order: 1,
            ..
        }
    ));
}

#[test]
fn limit_roundtrip() {
    assert_roundtrip("{lim({2},{x^2})}");
    assert!(matches!(
        expr("{lim({2},{x^2})}"),
        Expr::Limit {
            var: None,
            dir: LimitDir::Both,
            ..
        }
    ));
}

#[test]
fn limit_left_roundtrip() {
    assert_roundtrip("{lim_left({2},{x^2})}");
}

#[test]
fn limit_right_roundtrip() {
    assert_roundtrip("{lim_right({2},{x^2})}");
}

#[test]
fn integral_roundtrip() {
    assert_roundtrip("{integral({x^2})}");
}

#[test]
fn integral_def_roundtrip() {
    assert_roundtrip("{integral_def({0},{2},{x^2})}");
}

#[test]
fn integral_right_dash_roundtrip() {
    assert_roundtrip("{integralrightdash({x^2},{0},{2})}");
}

#[test]
fn nested_iterated_integral_roundtrip() {
    assert_roundtrip("{integral_def({0},{1},{integral_def({0},{2},{x*y})})}");
}

#[test]
fn integral_with_var_roundtrip() {
    let value = Expr::integral(Expr::sym("x"), Some(sym("x")), None);
    assert_eq!(to_expr(&to_core_node(&value)).unwrap(), value);
}

#[test]
fn definite_integral_with_var_roundtrip() {
    let value = Expr::integral(
        Expr::sym("x"),
        Some(sym("x")),
        Some((Expr::int(0), Expr::int(1))),
    );
    assert_eq!(to_expr(&to_core_node(&value)).unwrap(), value);
}

#[test]
fn eval_bar_with_var_roundtrip() {
    let value = Expr::eval_bar(Expr::sym("x"), Some(sym("x")), Expr::int(0), Expr::int(1));
    assert_eq!(to_expr(&to_core_node(&value)).unwrap(), value);
}

#[test]
fn higher_order_derivative_roundtrip() {
    let value = Expr::deriv(Expr::sym("x"), Some(sym("x")), 3);
    assert_eq!(to_expr(&to_core_node(&value)).unwrap(), value);
}

#[test]
fn calculus_ord_rank_invariants() {
    let ordered = [
        Expr::int(1),
        Expr::rat(1, 2),
        Expr::constant(MathConst::Pi),
        Expr::sym("x"),
        Expr::pow(Expr::sym("x"), Expr::int(2)),
        Expr::mul(vec![Expr::sym("x")]),
        Expr::add(vec![Expr::sym("x")]),
        Expr::func(FuncKind::Sin, vec![Expr::sym("x")]),
        Expr::rel(RelOp::Eq, Expr::int(0), Expr::int(0)),
        Expr::system(vec![]),
        Expr::deriv(Expr::sym("x"), None, 1),
        Expr::limit(Expr::sym("x"), None, Expr::int(0), LimitDir::Both),
        Expr::integral(Expr::sym("x"), None, None),
        Expr::eval_bar(Expr::sym("x"), None, Expr::int(0), Expr::int(1)),
        Expr::opaque(CoreNode::leaf(CoreNodeType::Text, "t")),
    ];
    for pair in ordered.windows(2) {
        assert!(pair[0] < pair[1], "{} !< {}", pair[0], pair[1]);
    }
}

#[test]
fn derivative_ord_is_deterministic() {
    let low = Expr::deriv(Expr::sym("x"), None, 1);
    let high = Expr::deriv(Expr::sym("x"), None, 2);
    assert!(low < high);
    assert_eq!(low.cmp(&low), core::cmp::Ordering::Equal);
}

#[test]
fn derivative_free_symbols_include_variable() {
    let value = Expr::deriv(Expr::sym("y"), Some(sym("x")), 1);
    assert_eq!(names(&value), vec!["x", "y"]);
}

#[test]
fn limit_free_symbols_scope_bound_variable() {
    let value = Expr::limit(
        Expr::sym("x"),
        Some(sym("x")),
        Expr::sym("y"),
        LimitDir::Both,
    );
    assert_eq!(names(&value), vec!["y"]);
}

#[test]
fn definite_integral_free_symbols_scope_body_not_bounds() {
    let value = Expr::integral(
        Expr::sym("x"),
        Some(sym("x")),
        Some((Expr::sym("a"), Expr::sym("b"))),
    );
    assert_eq!(names(&value), vec!["a", "b"]);
}

#[test]
fn indefinite_integral_free_symbols_include_variable() {
    let value = Expr::integral(Expr::sym("x"), Some(sym("x")), None);
    assert_eq!(names(&value), vec!["x"]);
}

#[test]
fn eval_bar_free_symbols_scope_body() {
    let value = Expr::eval_bar(
        Expr::sym("x"),
        Some(sym("x")),
        Expr::sym("a"),
        Expr::sym("b"),
    );
    assert_eq!(names(&value), vec!["a", "b"]);
}

#[test]
fn opts_area_mode_default_and_builder() {
    assert!(!Opts::new().area_mode());
    assert!(Opts::new().with_area_mode(true).area_mode());
}

#[test]
fn opts_deriv_order_default_and_builder() {
    assert_eq!(Opts::new().deriv_order(), None);
    assert_eq!(Opts::new().with_deriv_order(3).deriv_order(), Some(3));
}

#[test]
fn calculus_nodes_are_not_opaque() {
    assert!(!Expr::deriv(Expr::sym("x"), None, 1).contains_opaque());
    assert!(!Expr::integral(Expr::sym("x"), None, None).contains_opaque());
}

#[test]
fn calculus_depth_and_node_count() {
    let value = Expr::deriv(Expr::sym("x"), None, 1);
    assert_eq!(value.depth(), 2);
    assert_eq!(value.node_count(), 2);
}

#[test]
fn infinity_display_is_deterministic() {
    assert_eq!(Expr::infinity().to_string(), "inf");
    assert_eq!(Expr::neg_infinity().to_string(), "-1*inf");
}

#[test]
fn public_reexports_include_m3_types() {
    assert!(matches!(
        math_core::LimitDir::Both,
        math_core::LimitDir::Both
    ));
    assert!(math_core::DivergenceKind::PosInfinity < math_core::DivergenceKind::NegInfinity);
}
