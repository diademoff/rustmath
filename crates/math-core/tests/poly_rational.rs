#![allow(dead_code, unused_imports)]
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

case!(extract_large_constant_power_is_fast, {
    let expr = pow(e(1), 1_000_000_000);
    let form = extract(&expr);
    assert_eq!(form.numer, UniPoly::one());
    assert_eq!(form.denom, UniPoly::one());
});
case!(extract_zero_pow_zero_rejected, {
    let expr = pow(e(0), 0);
    assert!(matches!(
        extract_rational(&expr, &x()),
        Err(Unsupported::OutOfScope("indeterminate_zero_pow_zero"))
    ));
});

case!(complex_fraction_with_rational_denominator_verifies, {
    let node = math_core::parse_protocol("{frac({1+frac({1},{x})},{1-frac({1},{x^2})})}").unwrap();
    let expr = math_core::to_expr(&node).unwrap();
    let sol = math_core::solve(&expr, &math_core::ast::Opts::new()).unwrap();
    assert!(math_core::verify(&sol).passed());
});
