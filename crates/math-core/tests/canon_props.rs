//! Property and unit coverage for `math_core::canon`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::Unsupported;
use math_core::ast::{CoreNode, CoreNodeType, Expr, FuncKind, RelOp};
use math_core::canon::{MAX_EXPR_DEPTH, QuadSurd, canon, canon_expand};
use math_core::num::{Int, Rat};
use proptest::prelude::*;
use proptest::test_runner::{Config as ProptestConfig, RngSeed};

fn i(value: i64) -> Expr {
    Expr::int(value)
}

fn sym(name: &str) -> Expr {
    Expr::sym(name)
}

fn sqrt(value: i64) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![i(value)])
}

fn rat(num: i64, den: i64) -> Expr {
    Expr::rat(num, den)
}

fn sum(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}

fn product(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}

// --- constants and structural canonicalization ------------------------------

#[test]
fn canon_reduces_fractions() {
    assert_eq!(canon(&rat(6, 8)).unwrap(), rat(3, 4));
}

#[test]
fn canon_folds_rational_product() {
    let expr = product(vec![rat(3, 2), rat(4, 9)]);
    assert_eq!(canon(&expr).unwrap(), rat(2, 3));
}

#[test]
fn canon_simplifies_square_roots() {
    assert_eq!(canon(&sqrt(12)).unwrap(), product(vec![i(2), sqrt(3)]));
    assert_eq!(canon(&sqrt(16)).unwrap(), i(4));
}

#[test]
fn canon_is_structurally_deterministic() {
    let expr = sum(vec![sym("b"), product(vec![i(2), sym("a")]), i(1)]);
    let first = canon(&expr).unwrap();
    let second = canon(&expr).unwrap();
    assert_eq!(first, second);
    assert_eq!(first.to_string(), second.to_string());
}

#[test]
fn canon_normalizes_relations_independently() {
    let expr = Expr::rel(RelOp::Eq, sum(vec![i(2), i(3)]), product(vec![i(2), i(3)]));
    assert_eq!(canon(&expr).unwrap(), Expr::rel(RelOp::Eq, i(5), i(6)));
}

// --- domain preservation -----------------------------------------------------

#[test]
fn canon_does_not_cancel_x_over_x() {
    let expr = product(vec![sym("x"), Expr::pow(sym("x"), i(-1))]);
    assert_ne!(canon(&expr).unwrap(), i(1));
}

#[test]
fn canon_does_not_zero_times_inverse() {
    let expr = product(vec![i(0), Expr::pow(sym("x"), i(-1))]);
    assert_ne!(canon(&expr).unwrap(), i(0));
}

#[test]
fn canon_zero_times_polynomial_is_zero() {
    let expr = product(vec![i(0), Expr::pow(sym("x"), i(2))]);
    assert_eq!(canon(&expr).unwrap(), i(0));
}

#[test]
fn canon_does_not_drop_symbolic_zero_power() {
    let expr = Expr::pow(sym("x"), i(0));
    assert_eq!(canon(&expr).unwrap(), expr);
}

#[test]
fn canon_rejects_zero_pow_zero() {
    assert_eq!(
        canon(&Expr::pow(i(0), i(0))),
        Err(Unsupported::OutOfScope("indeterminate_zero_pow_zero"))
    );
}

#[test]
fn canon_rejects_zero_negative_power() {
    assert_eq!(
        canon(&Expr::pow(i(0), i(-2))),
        Err(Unsupported::OutOfScope("division_by_zero"))
    );
}

#[test]
fn canon_leaves_negative_base_half_power() {
    let expr = Expr::pow(i(-1), rat(1, 2));
    assert_eq!(canon(&expr).unwrap(), expr);
}

#[test]
fn canon_rejects_excessive_depth() {
    let mut expr = sym("x");
    for _ in 0..=MAX_EXPR_DEPTH {
        expr = Expr::pow(expr, i(1));
    }
    assert_eq!(
        canon(&expr),
        Err(Unsupported::OutOfScope("expr_depth_exceeded"))
    );
}

#[test]
fn canon_preserves_opaque_subtree() {
    let node = CoreNode::leaf(CoreNodeType::Variable, "x");
    let expr = Expr::opaque(node);
    assert_eq!(canon(&expr).unwrap(), expr);
    assert_eq!(canon_expand(&expr).unwrap(), expr);
}

// --- expansion completeness --------------------------------------------------

#[test]
fn expand_distributes_constant_sum() {
    let left = product(vec![i(2), sum(vec![sym("x"), i(1)])]);
    let right = sum(vec![product(vec![i(2), sym("x")]), i(2)]);
    assert_eq!(canon_expand(&left).unwrap(), canon_expand(&right).unwrap());
}

#[test]
fn expand_square_of_binomial() {
    let left = Expr::pow(sum(vec![sym("x"), i(1)]), i(2));
    let right = sum(vec![
        Expr::pow(sym("x"), i(2)),
        product(vec![i(2), sym("x")]),
        i(1),
    ]);
    assert_eq!(canon_expand(&left).unwrap(), canon_expand(&right).unwrap());
}

#[test]
fn expand_surd_binomial() {
    let left = Expr::pow(sum(vec![i(1), sqrt(5)]), i(2));
    let right = sum(vec![i(6), product(vec![i(2), sqrt(5)])]);
    assert_eq!(canon_expand(&left).unwrap(), canon_expand(&right).unwrap());
}

#[test]
fn expand_quadratic_root_substitution_is_zero() {
    let root = product(vec![rat(1, 2), sum(vec![i(1), sqrt(5)])]);
    let polynomial = sum(vec![
        Expr::pow(root.clone(), i(2)),
        product(vec![i(-1), root]),
        i(-1),
    ]);
    assert_eq!(canon_expand(&polynomial).unwrap(), i(0));
}

#[test]
fn surd_substitution_verifies_quadratic_root() {
    let root = QuadSurd::new(
        Rat::new(Int::one(), Int::from_i64(2)).unwrap(),
        Rat::new(Int::one(), Int::from_i64(2)).unwrap(),
        Int::from_i64(5),
    )
    .unwrap();
    let value = root
        .checked_pow(2)
        .unwrap()
        .checked_sub(&root)
        .unwrap()
        .checked_sub(&QuadSurd::from_rat(&Rat::one()))
        .unwrap();
    assert!(value.is_zero());
}

#[test]
fn expand_leaves_canonical_forms_alone() {
    let expr = product(vec![i(3), Expr::pow(sym("x"), i(2))]);
    assert_eq!(canon_expand(&expr).unwrap(), canon(&expr).unwrap());
}

// --- property tests ----------------------------------------------------------

fn arb_expr() -> impl Strategy<Value = Expr> {
    let leaf = prop_oneof![
        (-6i64..=6).prop_map(Expr::int),
        Just(sym("x")),
        Just(sym("y")),
        (1i64..=24).prop_map(sqrt),
    ];
    leaf.prop_recursive(3, 32, 4, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| sum(vec![a, b])),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| product(vec![a, b])),
            (inner, -3i32..=3).prop_map(|(base, power)| {
                Expr::pow(base, Expr::Int(Int::from_i64(i64::from(power))))
            }),
        ]
    })
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 64, rng_seed: RngSeed::Fixed(0x5EED_0401), ..ProptestConfig::default() })]

    #[test]
    fn prop_canon_is_idempotent(expr in arb_expr()) {
        if let Ok(once) = canon(&expr) {
            prop_assert_eq!(canon(&once).unwrap(), once);
        }
    }

    #[test]
    fn prop_canon_expand_is_idempotent(expr in arb_expr()) {
        if let Ok(once) = canon_expand(&expr) {
            prop_assert_eq!(canon_expand(&once).unwrap(), once);
        }
    }

    #[test]
    fn prop_canon_add_is_commutative(left in arb_expr(), right in arb_expr()) {
        prop_assert_eq!(
            canon(&sum(vec![left.clone(), right.clone()])),
            canon(&sum(vec![right, left]))
        );
    }

    #[test]
    fn prop_canon_mul_is_commutative(left in arb_expr(), right in arb_expr()) {
        prop_assert_eq!(
            canon(&product(vec![left.clone(), right.clone()])),
            canon(&product(vec![right, left]))
        );
    }

    #[test]
    fn prop_canon_is_deterministic(expr in arb_expr()) {
        if let Ok(first) = canon(&expr) {
            let second = canon(&expr).unwrap();
            prop_assert_eq!(first.to_string(), second.to_string());
            prop_assert_eq!(first.cmp(&second), core::cmp::Ordering::Equal);
        }
    }
}
