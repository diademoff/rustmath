//! Deterministic canonical normal form and exact `Q(sqrt(d))` surd arithmetic.
//!
//! [`canon`] is the lightweight normal form used between rewriting steps: it
//! flattens and sorts sums and products, folds exact constants and surds, and
//! combines like terms without ever dropping a domain restriction.
//!
//! [`canon_expand`] additionally distributes products and small powers so that
//! algebraic equivalence can be tested (`2*(x+1) == 2x+2`). Expansion is
//! capped by [`MAX_EXPAND_TERMS`].

pub(crate) mod eval;
mod interval_exp;
mod log_rules;
mod normalize;
mod normalize_collect;
mod normalize_m3;
mod normalize_m4;
mod powers_logs;
mod sqrt_fold;
mod trig;
mod trig_special;

pub mod interval;
pub mod surd;

pub use surd::{QuadSurd, Surd};
pub(crate) use trig::rewrite_reciprocals;

use crate::ast::{Expr, Unsupported};

/// Maximum structural depth accepted during canonicalization.
pub const MAX_EXPR_DEPTH: usize = 128;

/// Maximum number of product terms produced by [`canon_expand`].
pub const MAX_EXPAND_TERMS: usize = 256;

/// Returns the deterministic canonical form of `expr`.
///
/// The result is idempotent, sorted by [`Expr`]'s total order, and strictly
/// domain-preserving: `x / x` is never rewritten to `1`.
pub fn canon(expr: &Expr) -> Result<Expr, Unsupported> {
    normalize::canon(expr)
}

/// Returns a canonical form with polynomial and quadratic-surd expansion.
///
/// Unlike [`canon`], products of sums and small positive integer powers are
/// distributed, so structurally different but algebraically equal inputs
/// share one normal form.
pub fn canon_expand(expr: &Expr) -> Result<Expr, Unsupported> {
    normalize::canon_expand(expr)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::ast::{CoreNode, CoreNodeType, FuncKind, RelOp};
    use crate::num::{Int, Rat};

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

    fn surd(num: i64, den: i64, radicand: i64) -> QuadSurd {
        QuadSurd::new(
            Rat::new(Int::from_i64(num), Int::from_i64(den)).unwrap(),
            Rat::new(Int::from_i64(1), Int::from_i64(den)).unwrap(),
            Int::from_i64(radicand),
        )
        .unwrap()
    }

    fn sum(items: Vec<Expr>) -> Expr {
        Expr::add(items)
    }

    fn product(items: Vec<Expr>) -> Expr {
        Expr::mul(items)
    }

    #[test]
    fn depth_limit_is_enforced() {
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
    fn depth_limit_accepts_exactly_the_budget() {
        let mut expr = sym("x");
        for _ in 0..MAX_EXPR_DEPTH {
            expr = Expr::pow(expr, i(1));
        }
        assert_eq!(canon(&expr).unwrap(), sym("x"));
    }

    #[test]
    fn opaque_children_are_untouched() {
        let node = CoreNode::leaf(CoreNodeType::Constant, "1+1");
        let expr = Expr::opaque(node);
        assert_eq!(canon(&expr).unwrap(), expr);
        assert_eq!(canon_expand(&expr).unwrap(), expr);
    }

    #[test]
    fn surd_from_sqrt_int_extracts_square_factor() {
        let value = QuadSurd::from_sqrt_int(&Int::from_i64(12)).unwrap();
        assert_eq!(value.b(), &Rat::from_i64(2));
        assert_eq!(value.d(), &Int::from_i64(3));
    }

    #[test]
    fn surd_from_perfect_square_is_rational() {
        let value = QuadSurd::from_sqrt_int(&Int::from_i64(16)).unwrap();
        assert_eq!(value.a(), &Rat::from_i64(4));
        assert!(value.b().is_zero());
        assert_eq!(value.d(), &Int::one());
    }

    #[test]
    fn surd_from_sqrt_rational_uses_denominator() {
        let value = QuadSurd::from_sqrt_rat(&Rat::new(Int::one(), Int::from_i64(2)).unwrap());
        let value = value.unwrap();
        assert_eq!(value.b(), &Rat::new(Int::one(), Int::from_i64(2)).unwrap());
        assert_eq!(value.d(), &Int::from_i64(2));
    }

    #[test]
    fn surd_rejects_negative_radicand() {
        assert_eq!(
            QuadSurd::from_sqrt_int(&Int::from_i64(-4)),
            Err(Unsupported::OutOfScope("non_real_power"))
        );
    }

    #[test]
    fn surd_alias_is_usable() {
        let value: Surd = QuadSurd::from_rat(&Rat::from_i64(1));
        assert!(!value.is_zero());
    }

    #[test]
    fn surd_add_combines_like_radicals() {
        let root = QuadSurd::from_sqrt_int(&Int::from_i64(2)).unwrap();
        let total = root.checked_add(&root).unwrap();
        assert_eq!(total.b(), &Rat::from_i64(2));
        assert_eq!(total.d(), &Int::from_i64(2));
    }

    #[test]
    fn surd_add_rejects_distinct_radicals() {
        let root2 = QuadSurd::from_sqrt_int(&Int::from_i64(2)).unwrap();
        let root3 = QuadSurd::from_sqrt_int(&Int::from_i64(3)).unwrap();
        assert!(root2.checked_add(&root3).is_err());
    }

    #[test]
    fn surd_sub_cancels_equal_values() {
        let root = QuadSurd::from_sqrt_int(&Int::from_i64(5)).unwrap();
        assert!(root.checked_sub(&root).unwrap().is_zero());
    }

    #[test]
    fn surd_mul_squares_the_radical() {
        let root = QuadSurd::from_sqrt_int(&Int::from_i64(2)).unwrap();
        assert_eq!(root.checked_mul(&root).unwrap().a(), &Rat::from_i64(2));
    }

    #[test]
    fn surd_mul_with_rational_scales_coefficient() {
        let root = QuadSurd::from_sqrt_int(&Int::from_i64(3)).unwrap();
        let scaler = QuadSurd::from_rat(&Rat::from_i64(2));
        assert_eq!(root.checked_mul(&scaler).unwrap().b(), &Rat::from_i64(2));
    }

    #[test]
    fn surd_div_rationalizes_denominator() {
        let one = QuadSurd::from_rat(&Rat::one());
        let root5 = QuadSurd::from_sqrt_int(&Int::from_i64(5)).unwrap();
        let quotient = one.checked_div(&one.checked_add(&root5).unwrap()).unwrap();
        assert_eq!(quotient, surd(-1, 4, 5));
    }

    #[test]
    fn surd_div_by_zero_is_rejected() {
        let one = QuadSurd::from_rat(&Rat::one());
        let zero = QuadSurd::from_rat(&Rat::zero());
        assert_eq!(
            one.checked_div(&zero),
            Err(Unsupported::OutOfScope("division_by_zero"))
        );
    }

    #[test]
    fn surd_pow_zero_is_one() {
        let root = QuadSurd::from_sqrt_int(&Int::from_i64(7)).unwrap();
        assert_eq!(
            root.checked_pow(0).unwrap(),
            QuadSurd::from_rat(&Rat::one())
        );
    }

    #[test]
    fn surd_pow_four_is_exact() {
        let root = QuadSurd::from_sqrt_int(&Int::from_i64(2)).unwrap();
        assert_eq!(root.checked_pow(4).unwrap().a(), &Rat::from_i64(4));
    }

    #[test]
    fn surd_to_expr_roundtrips() {
        let value = surd(3, 2, 5);
        assert_eq!(
            QuadSurd::try_from_expr(&value.to_expr()).unwrap(),
            Some(value)
        );
    }

    #[test]
    fn surd_try_from_expr_rejects_symbols() {
        assert_eq!(QuadSurd::try_from_expr(&sym("x")).unwrap(), None);
    }

    #[test]
    fn canon_folds_integer_addition() {
        assert_eq!(canon(&sum(vec![i(2), i(3)])).unwrap(), i(5));
    }

    #[test]
    fn canon_collapses_integer_rationals() {
        assert_eq!(canon(&rat(6, 3)).unwrap(), i(2));
    }

    #[test]
    fn canon_drops_additive_zero() {
        assert_eq!(canon(&sum(vec![sym("x"), i(0)])).unwrap(), sym("x"));
    }

    #[test]
    fn canon_drops_multiplicative_one() {
        assert_eq!(canon(&product(vec![i(1), sym("x")])).unwrap(), sym("x"));
    }

    #[test]
    fn canon_flattens_nested_sums() {
        let expr = sum(vec![i(1), sum(vec![i(2), i(3)])]);
        assert_eq!(canon(&expr).unwrap(), i(6));
    }

    #[test]
    fn canon_flattens_nested_products() {
        let expr = product(vec![i(2), product(vec![i(3), sym("x")])]);
        assert_eq!(canon(&expr).unwrap(), product(vec![i(6), sym("x")]));
    }

    #[test]
    fn canon_sorts_terms_and_factors() {
        assert_eq!(
            canon(&sum(vec![sym("b"), sym("a")])).unwrap(),
            sum(vec![sym("a"), sym("b")])
        );
        assert_eq!(
            canon(&product(vec![sym("b"), sym("a")])).unwrap(),
            product(vec![sym("a"), sym("b")])
        );
    }

    #[test]
    fn canon_combines_like_terms() {
        let expr = sum(vec![
            product(vec![i(2), sym("x")]),
            product(vec![i(3), sym("x")]),
        ]);
        assert_eq!(canon(&expr).unwrap(), product(vec![i(5), sym("x")]));
    }

    #[test]
    fn canon_cancels_opposite_terms() {
        let expr = sum(vec![sym("x"), product(vec![i(-1), sym("x")])]);
        assert_eq!(canon(&expr).unwrap(), i(0));
    }

    #[test]
    fn canon_combines_like_radicals() {
        let expr = sum(vec![sqrt(2), product(vec![i(2), sqrt(2)])]);
        assert_eq!(canon(&expr).unwrap(), product(vec![i(3), sqrt(2)]));
    }

    #[test]
    fn canon_simplifies_square_roots() {
        assert_eq!(canon(&sqrt(12)).unwrap(), product(vec![i(2), sqrt(3)]));
        assert_eq!(canon(&sqrt(49)).unwrap(), i(7));
    }

    #[test]
    fn canon_simplifies_sqrt_of_rational() {
        let expr = Expr::func(FuncKind::Sqrt, vec![rat(1, 2)]);
        assert_eq!(canon(&expr).unwrap(), product(vec![rat(1, 2), sqrt(2)]));
    }

    #[test]
    fn canon_leaves_negative_square_root_unsimplified() {
        let expr = sqrt(-4);
        assert_eq!(canon(&expr).unwrap(), expr);
    }

    #[test]
    fn canon_squares_a_constant_surd() {
        assert_eq!(canon(&Expr::pow(sqrt(5), i(2))).unwrap(), i(5));
    }

    #[test]
    fn canon_keeps_symbolic_square_of_root() {
        let expr = Expr::pow(Expr::func(FuncKind::Sqrt, vec![sym("x")]), i(2));
        assert_eq!(canon(&expr).unwrap(), expr);
    }

    #[test]
    fn canon_combines_positive_powers() {
        let expr = product(vec![Expr::pow(sym("x"), i(2)), Expr::pow(sym("x"), i(3))]);
        assert_eq!(canon(&expr).unwrap(), Expr::pow(sym("x"), i(5)));
        assert_eq!(canon(&Expr::pow(sym("x"), i(1))).unwrap(), sym("x"));
    }

    #[test]
    fn canon_canonicalizes_relation_sides() {
        let expr = Expr::rel(RelOp::Eq, sum(vec![i(1), i(2)]), product(vec![i(2), i(3)]));
        assert_eq!(canon(&expr).unwrap(), Expr::rel(RelOp::Eq, i(3), i(6)));
    }
}
