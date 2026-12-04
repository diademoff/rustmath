//! Exact factorization and rational-expression behavior.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Expr, SymbolId, Unsupported};
use math_core::num::{Int, Rat};
use math_core::poly::UniPoly;
use math_core::poly::factor::{
    Factorization, factor_unipoly, factorization_to_expr, rational_roots, square_free_decomposition,
};
use math_core::poly::rational::{RationalForm, extract_rational, rational_to_expr};

fn r(value: i64) -> Rat {
    Rat::from_i64(value)
}
fn f(num: i64, den: i64) -> Rat {
    Rat::new(Int::from_i64(num), Int::from_i64(den)).unwrap()
}
fn p(coeffs: &[i64]) -> UniPoly {
    UniPoly::from_coeffs(coeffs.iter().map(|value| r(*value)).collect()).unwrap()
}
fn pr(coeffs: &[Rat]) -> UniPoly {
    UniPoly::from_coeffs(coeffs.to_vec()).unwrap()
}
fn x() -> SymbolId {
    SymbolId::new("x")
}
fn e(value: i64) -> Expr {
    Expr::int(value)
}
fn s(name: &str) -> Expr {
    Expr::sym(name)
}
fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
fn pow(base: Expr, exponent: i64) -> Expr {
    Expr::pow(base, e(exponent))
}
fn expand(factorization: &Factorization) -> UniPoly {
    let mut result = UniPoly::constant(factorization.content.clone());
    for factor in &factorization.factors {
        for _ in 0..factor.multiplicity {
            result = result.checked_mul(&factor.poly).unwrap();
        }
    }
    result
}
fn factor(coeffs: &[i64]) -> Factorization {
    let original = p(coeffs);
    let result = factor_unipoly(&original).unwrap();
    assert_eq!(expand(&result), original);
    result
}
fn multiplicity(factorization: &Factorization, coeffs: &[i64]) -> u32 {
    let wanted = p(coeffs);
    factorization
        .factors
        .iter()
        .find(|factor| factor.poly == wanted)
        .map_or(0, |factor| factor.multiplicity)
}
fn extract(expr: &Expr) -> RationalForm {
    extract_rational(expr, &x()).unwrap().unwrap()
}
fn poly_expr(coeffs: &[i64]) -> Expr {
    p(coeffs).to_expr(&x())
}
macro_rules! case {
    ($name:ident, $body:block) => {
        #[test]
        fn $name() $body
    };
}

case!(factor_constant, {
    let result = factor(&[5]);
    assert_eq!(result.content, r(5));
    assert!(result.factors.is_empty());
});
case!(factor_zero, {
    let result = factor_unipoly(&UniPoly::zero()).unwrap();
    assert!(result.content.is_zero() && result.factors.is_empty());
});
case!(factor_linear, {
    let result = factor(&[3, 2]);
    assert_eq!(result.content, r(2));
    assert_eq!(
        result.factors,
        vec![math_core::poly::factor::Factor {
            poly: pr(&[f(3, 2), r(1)]),
            multiplicity: 1,
        }]
    );
});
case!(factor_linear_integer_root, {
    let result = factor(&[-2, 1]);
    assert_eq!(result.content, r(1));
    assert_eq!(multiplicity(&result, &[-2, 1]), 1);
});
case!(factor_quadratic_rational, {
    let result = factor(&[-1, 0, 1]);
    assert_eq!(multiplicity(&result, &[-1, 1]), 1);
    assert_eq!(multiplicity(&result, &[1, 1]), 1);
});
case!(factor_quadratic_irreducible, {
    let result = factor(&[1, 0, 1]);
    assert_eq!(result.factors.len(), 1);
    assert_eq!(result.factors[0].poly, p(&[1, 0, 1]));
});
case!(factor_quadratic_content, {
    let result = factor(&[2, 4, 2]);
    assert_eq!(result.content, r(2));
    assert_eq!(multiplicity(&result, &[1, 1]), 2);
});
case!(factor_cubic_three_roots, {
    let result = factor(&[-6, 11, -6, 1]);
    assert_eq!(multiplicity(&result, &[-1, 1]), 1);
    assert_eq!(multiplicity(&result, &[-2, 1]), 1);
    assert_eq!(multiplicity(&result, &[-3, 1]), 1);
});
case!(factor_cubic_difference_cubes, {
    let result = factor(&[-8, 0, 0, 1]);
    assert_eq!(multiplicity(&result, &[-2, 1]), 1);
    assert_eq!(multiplicity(&result, &[4, 2, 1]), 1);
});
case!(factor_cubic_sum_cubes, {
    let result = factor(&[27, 0, 0, 1]);
    assert_eq!(multiplicity(&result, &[3, 1]), 1);
    assert_eq!(multiplicity(&result, &[9, -3, 1]), 1);
});
case!(factor_cubic_irreducible, {
    let result = factor(&[-2, 0, 0, 1]);
    assert_eq!(result.factors.len(), 1);
    assert_eq!(result.factors[0].poly, p(&[-2, 0, 0, 1]));
});
case!(factor_quartic_four_roots, {
    let result = factor(&[4, 0, -5, 0, 1]);
    for root in [-2, -1, 1, 2] {
        assert_eq!(multiplicity(&result, &[-root, 1]), 1);
    }
});
case!(factor_quartic_difference_squares, {
    let result = factor(&[-1, 0, 0, 0, 1]);
    assert_eq!(multiplicity(&result, &[-1, 1]), 1);
    assert_eq!(multiplicity(&result, &[1, 1]), 1);
    assert_eq!(multiplicity(&result, &[1, 0, 1]), 1);
});
case!(factor_quartic_sophie_germain, {
    let result = factor(&[4, 0, 0, 0, 1]);
    assert_eq!(multiplicity(&result, &[2, -2, 1]), 1);
    assert_eq!(multiplicity(&result, &[2, 2, 1]), 1);
    assert_eq!(result.factors.len(), 2);
});
case!(factor_quartic_partial, {
    let result = factor(&[3, 0, -4, 0, 1]);
    assert_eq!(multiplicity(&result, &[-1, 1]), 1);
    assert_eq!(multiplicity(&result, &[1, 1]), 1);
    assert_eq!(multiplicity(&result, &[-3, 0, 1]), 1);
});
case!(factor_quartic_irreducible, {
    let result = factor(&[1, 1, 0, 0, 1]);
    assert_eq!(result.factors.len(), 1);
    assert_eq!(result.factors[0].poly, p(&[1, 1, 0, 0, 1]));
});
case!(factor_quartic_plus_one, {
    let result = factor(&[1, 0, 0, 0, 1]);
    assert_eq!(result.factors.len(), 1);
    assert_eq!(result.factors[0].poly, p(&[1, 0, 0, 0, 1]));
});
case!(factor_repeated_roots, {
    let mut original = UniPoly::one();
    for _ in 0..3 {
        original = original.checked_mul(&p(&[-1, 1])).unwrap();
    }
    for _ in 0..2 {
        original = original.checked_mul(&p(&[2, 1])).unwrap();
    }
    let result = factor_unipoly(&original).unwrap();
    assert_eq!(expand(&result), original);
    assert_eq!(multiplicity(&result, &[-1, 1]), 3);
    assert_eq!(multiplicity(&result, &[2, 1]), 2);
});
case!(factor_repeated_quadratic, {
    let result = factor(&[1, 0, 2, 0, 1]);
    assert_eq!(multiplicity(&result, &[1, 0, 1]), 2);
    assert_eq!(result.factors.len(), 1);
});
case!(factor_rational_coefficients, {
    let original = pr(&[f(-1, 2), r(0), f(1, 2)]);
    let result = factor_unipoly(&original).unwrap();
    assert_eq!(expand(&result), original);
    assert_eq!(result.content, f(1, 2));
    assert_eq!(multiplicity(&result, &[-1, 1]), 1);
    assert_eq!(multiplicity(&result, &[1, 1]), 1);
});
case!(factor_rational_linear_content, {
    let original = pr(&[f(4, 5), f(2, 3)]);
    let result = factor_unipoly(&original).unwrap();
    assert_eq!(expand(&result), original);
    assert_eq!(result.content, f(2, 3));
    assert_eq!(result.factors.len(), 1);
    assert_eq!(result.factors[0].poly, pr(&[f(6, 5), r(1)]));
});
case!(factor_budget_constant, {
    let value = p(&[1_000_000_001, 1]);
    assert!(matches!(
        factor_unipoly(&value),
        Err(Unsupported::OutOfScope("factor_budget_exceeded"))
    ));
});
case!(factor_budget_leading, {
    let value = p(&[1, 1_000_000_001]);
    assert!(matches!(
        factor_unipoly(&value),
        Err(Unsupported::OutOfScope("factor_budget_exceeded"))
    ));
});
case!(factor_budget_candidates, {
    let value = p(&[720_720, 0, 247_110_827]);
    assert!(matches!(
        rational_roots(&value),
        Err(Unsupported::OutOfScope("factor_budget_exceeded"))
    ));
});
case!(square_free_square_free, {
    let factors = square_free_decomposition(&p(&[-1, 0, 1])).unwrap();
    assert_eq!(factors.len(), 1);
    assert_eq!(factors[0].multiplicity, 1);
});
case!(square_free_repeated, {
    let mut original = UniPoly::one();
    for base in [p(&[-1, 1]), p(&[2, 1])] {
        let times = if base == p(&[-1, 1]) { 3 } else { 2 };
        for _ in 0..times {
            original = original.checked_mul(&base).unwrap();
        }
    }
    let factors = square_free_decomposition(&original).unwrap();
    assert_eq!(
        expand(&Factorization {
            content: r(1),
            factors
        }),
        original
    );
});
case!(square_free_constant, {
    assert!(square_free_decomposition(&p(&[7])).unwrap().is_empty());
});
case!(rational_roots_zero_first, {
    let roots = rational_roots(&p(&[0, 0, 0, -2, 1])).unwrap();
    assert_eq!(roots, vec![(r(0), 3), (r(2), 1)]);
});
case!(rational_roots_fraction, {
    let roots = rational_roots(&p(&[-3, 2])).unwrap();
    assert_eq!(roots, vec![(f(3, 2), 1)]);
});
case!(rational_roots_multiplicity, {
    let roots = rational_roots(&p(&[2, -3, 0, 1])).unwrap();
    assert_eq!(roots, vec![(r(-2), 1), (r(1), 2)]);
});
case!(rational_roots_none, {
    assert!(rational_roots(&p(&[1, 0, 1])).unwrap().is_empty());
});
case!(factor_sextic_cube_split, {
    let result = factor(&[6, 0, 0, 5, 0, 0, 1]);
    assert_eq!(multiplicity(&result, &[2, 0, 0, 1]), 1);
    assert_eq!(multiplicity(&result, &[3, 0, 0, 1]), 1);
});
case!(factor_sextic_x2_cube_split, {
    let result = factor(&[27, 0, 0, 0, 0, 0, 1]);
    assert_eq!(multiplicity(&result, &[3, 0, 1]), 1);
    assert_eq!(multiplicity(&result, &[3, -3, 1]), 1);
    assert_eq!(multiplicity(&result, &[3, 3, 1]), 1);
    assert!(
        result
            .factors
            .iter()
            .all(|factor| factor.poly.degree().unwrap() <= 2)
    );
});
case!(factor_sextic_irreducible_pattern, {
    let result = factor(&[1, 0, 0, 1, 0, 0, 1]);
    assert_eq!(result.factors.len(), 1);
    assert_eq!(result.factors[0].poly.degree(), Some(6));
});
case!(factor_factors_are_monic, {
    let result = factor(&[-6, 11, -6, 1]);
    assert!(
        result
            .factors
            .iter()
            .all(|factor| factor.poly.leading_coeff() == Some(&r(1)))
    );
});
case!(factor_sorted_deterministically, {
    let result = factor(&[-6, 11, -6, 1]);
    let mut expected = result.factors.clone();
    expected.sort_by(|left, right| {
        left.poly
            .degree()
            .cmp(&right.poly.degree())
            .then_with(|| left.poly.coeffs().cmp(right.poly.coeffs()))
    });
    assert_eq!(result.factors, expected);
});
case!(factor_expr_linear, {
    let result = factor(&[-1, 1]);
    assert_eq!(
        factorization_to_expr(&result, &x()),
        add(vec![e(-1), s("x")])
    );
});
case!(factor_expr_repeated, {
    let result = factor(&[1, -2, 1]);
    assert_eq!(
        factorization_to_expr(&result, &x()),
        pow(add(vec![e(-1), s("x")]), 2)
    );
});
case!(factor_expr_content, {
    let result = factor(&[3, 2]);
    assert_eq!(
        factorization_to_expr(&result, &x()),
        mul(vec![e(2), add(vec![Expr::rat(3, 2), s("x")])])
    );
});
case!(factor_expr_constant_and_zero, {
    assert_eq!(factorization_to_expr(&factor(&[5]), &x()), e(5));
    assert_eq!(
        factorization_to_expr(&factor_unipoly(&UniPoly::zero()).unwrap(), &x()),
        e(0)
    );
});
case!(extract_sum_reciprocals, {
    let expr = add(vec![pow(s("x"), -1), pow(add(vec![s("x"), e(1)]), -1)]);
    let form = extract(&expr);
    assert_eq!(form.numer, p(&[1, 2]));
    assert_eq!(form.denom, p(&[0, 1, 1]));
    assert_eq!(form.guards, vec![s("x"), add(vec![e(1), s("x")])]);
});
case!(extract_cancel_linear, {
    let expr = mul(vec![poly_expr(&[-1, 0, 1]), pow(poly_expr(&[-1, 1]), -1)]);
    let form = extract(&expr);
    assert_eq!(form.numer, p(&[1, 1]));
    assert_eq!(form.denom, UniPoly::one());
    assert_eq!(form.guards, vec![add(vec![e(-1), s("x")])]);
});
case!(extract_cancel_quadratic, {
    let expr = mul(vec![
        poly_expr(&[-4, 0, 1]),
        pow(poly_expr(&[-2, -1, 1]), -1),
    ]);
    let form = extract(&expr);
    assert_eq!(form.numer, p(&[2, 1]));
    assert_eq!(form.denom, p(&[1, 1]));
    assert_eq!(form.guards, vec![poly_expr(&[-2, -1, 1])]);
});
case!(extract_zero_denominator, {
    let expr = pow(e(0), -1);
    assert!(matches!(
        extract_rational(&expr, &x()),
        Err(Unsupported::OutOfScope("division_by_zero"))
    ));
});
case!(extract_visible_zero_division, {
    let expr = Expr::rat(1, 0);
    assert!(matches!(
        extract_rational(&expr, &x()),
        Err(Unsupported::OutOfScope("division_by_zero"))
    ));
});
case!(extract_non_rational_function, {
    let expr = Expr::ln(s("x"));
    assert!(extract_rational(&expr, &x()).unwrap().is_none());
});
case!(extract_fractional_power, {
    let expr = Expr::pow(s("x"), Expr::rat(1, 2));
    assert!(extract_rational(&expr, &x()).unwrap().is_none());
});
case!(extract_extra_variable, {
    let expr = add(vec![s("x"), s("y")]);
    assert!(extract_rational(&expr, &x()).unwrap().is_none());
});
case!(extract_polynomial, {
    let expr = poly_expr(&[1, -2, 3]);
    let form = extract(&expr);
    assert_eq!(form.numer, p(&[1, -2, 3]));
    assert_eq!(form.denom, UniPoly::one());
    assert!(form.guards.is_empty());
});
case!(extract_negative_power, {
    let form = extract(&pow(s("x"), -2));
    assert_eq!(form.numer, UniPoly::one());
    assert_eq!(form.denom, p(&[0, 0, 1]));
    assert_eq!(form.guards, vec![s("x")]);
});
case!(extract_deduplicates_guards, {
    let expr = add(vec![pow(s("x"), -1), mul(vec![e(2), pow(s("x"), -1)])]);
    let form = extract(&expr);
    assert_eq!(form.numer, p(&[3]));
    assert_eq!(form.denom, p(&[0, 1]));
    assert_eq!(form.guards, vec![s("x")]);
});
case!(extract_product_denominator_guard, {
    let expr = pow(mul(vec![s("x"), add(vec![s("x"), e(1)])]), -1);
    let form = extract(&expr);
    assert_eq!(form.numer, UniPoly::one());
    assert_eq!(form.denom, p(&[0, 1, 1]));
    assert_eq!(form.guards, vec![poly_expr(&[0, 1, 1])]);
});
case!(extract_cancels_to_one, {
    let expr = mul(vec![s("x"), pow(s("x"), -1)]);
    let form = extract(&expr);
    assert_eq!(form.numer, UniPoly::one());
    assert_eq!(form.denom, UniPoly::one());
    assert_eq!(form.guards, vec![s("x")]);
});
case!(extract_scales_denominator_monic, {
    let expr = pow(add(vec![mul(vec![e(2), s("x")]), e(4)]), -1);
    let form = extract(&expr);
    assert_eq!(form.numer, pr(&[f(1, 2)]));
    assert_eq!(form.denom, p(&[2, 1]));
    assert_eq!(form.guards, vec![poly_expr(&[4, 2])]);
});
case!(rational_to_expr_numerator_only, {
    let form = RationalForm {
        numer: p(&[1, 2]),
        denom: UniPoly::one(),
        guards: Vec::new(),
    };
    assert_eq!(
        rational_to_expr(&form, &x()),
        add(vec![e(1), mul(vec![e(2), s("x")])])
    );
});
case!(rational_to_expr_with_denominator, {
    let form = RationalForm {
        numer: p(&[1, 1]),
        denom: p(&[1, 2, 1]),
        guards: Vec::new(),
    };
    assert_eq!(
        rational_to_expr(&form, &x()),
        mul(vec![
            add(vec![e(1), s("x")]),
            pow(add(vec![e(1), mul(vec![e(2), s("x")]), pow(s("x"), 2)]), -1)
        ])
    );
});
case!(rational_roundtrip, {
    let expr = add(vec![pow(s("x"), -1), pow(add(vec![s("x"), e(1)]), -1)]);
    let form = extract(&expr);
    let rendered = rational_to_expr(&form, &x());
    let again = extract(&rendered);
    assert_eq!(again.numer, form.numer);
    assert_eq!(again.denom, form.denom);
});
case!(rational_to_expr_denominator_guard_stays, {
    let expr = mul(vec![poly_expr(&[-1, 0, 1]), pow(poly_expr(&[-1, 1]), -1)]);
    let form = extract(&expr);
    assert_eq!(form.denom, UniPoly::one());
    assert_eq!(form.guards.len(), 1);
    assert_eq!(form.numer, p(&[1, 1]));
});
