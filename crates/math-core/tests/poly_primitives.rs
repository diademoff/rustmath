//! Exact polynomial primitives, surd comparison and interval ordering.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use core::cmp::Ordering;

use math_core::ast::{
    Bound, Condition, Endpoint, Expr, FuncKind, Guard, Interval, RelOp, SymbolId,
};
use math_core::canon::interval::{canonical_guard, cmp_endpoint, coalesce_intervals};
use math_core::canon::surd::QuadSurd;
use math_core::num::{Int, Rat};
use math_core::poly::{MultiPoly, UniPoly};

macro_rules! case {
    ($name:ident, $body:block) => {
        #[test]
        fn $name() $body
    };
}
fn r(v: i64) -> Rat {
    Rat::from_i64(v)
}
fn f(num: i64, den: i64) -> Rat {
    Rat::new(Int::from_i64(num), Int::from_i64(den)).unwrap()
}
fn n(v: i64) -> Int {
    Int::from_i64(v)
}
fn e(v: i64) -> Expr {
    Expr::int(v)
}
fn s(name: &str) -> Expr {
    Expr::sym(name)
}
fn x() -> SymbolId {
    SymbolId::new("x")
}
fn a(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
fn m(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
fn p(coeffs: &[i64]) -> UniPoly {
    UniPoly::from_coeffs(coeffs.iter().map(|v| r(*v)).collect()).unwrap()
}
fn mp(value: Expr) -> MultiPoly {
    MultiPoly::from_expr(&value).unwrap().unwrap()
}
fn sd(a: &Rat, b: &Rat, d: i64) -> QuadSurd {
    QuadSurd::new(a.clone(), b.clone(), n(d)).unwrap()
}
fn ep(value: Expr) -> Endpoint {
    Endpoint::Finite(value)
}
fn iv(lower: Bound, upper: Bound) -> Interval {
    Interval::new(lower, upper).unwrap()
}
fn c() -> Condition {
    Condition::empty()
}
fn cmp(left: &Endpoint, right: &Endpoint) -> Option<Ordering> {
    cmp_endpoint(left, right, &c())
}
fn pgcd(left: &UniPoly, right: &UniPoly) -> UniPoly {
    left.checked_gcd(right).unwrap()
}
fn rt(degree: i64, value: i64) -> Expr {
    Expr::root(e(degree), e(value))
}
fn lg(arg: Expr, base: Expr) -> Expr {
    Expr::log(arg, base)
}

case!(unipoly_zero_shape, {
    let zero = UniPoly::zero();
    assert!(zero.is_zero() && zero.coeffs().is_empty() && zero.degree().is_none());
});
case!(unipoly_coeffs_trim_and_budget, {
    let trimmed = UniPoly::from_coeffs(vec![r(1), r(0)]).unwrap();
    assert_eq!(trimmed, UniPoly::one());
    assert!(UniPoly::from_coeffs(vec![r(1); 10]).is_err());
});
case!(unipoly_coeff_access, {
    let value = p(&[1, 2, 3]);
    assert_eq!((value.coeff(0), value.coeff(5)), (r(1), r(0)));
    assert_eq!(value.coeffs(), &[r(1), r(2), r(3)]);
});
case!(unipoly_arithmetic, {
    let (left, right) = (p(&[1, 2]), p(&[3, 0, 1]));
    let scaled = left.checked_scale(&f(1, 2)).unwrap();
    assert_eq!(left.checked_add(&right).unwrap(), p(&[4, 2, 1]));
    assert_eq!(right.checked_sub(&left).unwrap(), p(&[2, -2, 1]));
    assert_eq!(left.checked_neg().unwrap(), p(&[-1, -2]));
    assert_eq!(scaled.coeffs(), &[f(1, 2), r(1)]);
});
case!(unipoly_mul_and_budget, {
    let wide = p(&[0, 0, 0, 0, 0, 1]);
    assert_eq!(p(&[1, 1]).checked_mul(&p(&[1, 1])).unwrap(), p(&[1, 2, 1]));
    assert!(wide.checked_mul(&wide).is_err());
});
case!(unipoly_division_invariant, {
    let (dividend, divisor) = (p(&[-1, 0, 0, 1]), p(&[-1, 1]));
    let (quotient, remainder) = dividend.checked_div_rem(&divisor).unwrap();
    let rebuilt = quotient.checked_mul(&divisor).unwrap();
    assert_eq!(rebuilt.checked_add(&remainder).unwrap(), dividend);
    assert!(remainder.degree().is_none_or(|degree| degree < 1));
});
case!(unipoly_gcd, {
    let (left, right) = (p(&[2, -3, 1]), p(&[6, -5, 1]));
    let gcd = left.checked_gcd(&right).unwrap();
    assert_eq!(gcd, p(&[-2, 1]));
    assert!(left.checked_div_rem(&gcd).unwrap().1.is_zero());
});
case!(unipoly_gcd_corners, {
    let value = p(&[2, -3, 1]);
    assert_eq!(pgcd(&value, &UniPoly::zero()), value.monic().unwrap());
    assert!(pgcd(&UniPoly::zero(), &UniPoly::zero()).is_zero());
});
case!(unipoly_derivative_and_monic, {
    assert_eq!(p(&[1, 2, 3]).derivative().unwrap(), p(&[2, 6]));
    assert_eq!(p(&[2, 4]).monic().unwrap().coeffs(), &[f(1, 2), r(1)]);
});
case!(unipoly_evals, {
    let value = p(&[-2, 0, 1]);
    assert_eq!(value.eval_rat(&r(3)).unwrap(), r(7));
    let root = QuadSurd::from_sqrt_int(&n(2)).unwrap();
    assert!(value.eval_surd(&root).unwrap().is_zero());
});
case!(unipoly_primitive_int_coeffs, {
    let half = UniPoly::from_coeffs(vec![r(-1), f(1, 2)]).unwrap();
    let reversed = UniPoly::from_coeffs(vec![r(4), r(-2)]).unwrap();
    let (content, ints) = half.primitive_int_coeffs().unwrap();
    assert_eq!((content, ints), (f(1, 2), vec![n(-2), n(1)]));
    assert_eq!(reversed.primitive_int_coeffs().unwrap().0, r(-2));
});
case!(unipoly_expr_roundtrip, {
    let value = UniPoly::from_coeffs(vec![f(1, 2), r(-2), r(3)]).unwrap();
    let roundtrip = UniPoly::from_expr(&value.to_expr(&x()), &x()).unwrap();
    assert_eq!(roundtrip, Some(value));
});
case!(unipoly_from_expr_rejects, {
    let both = a(vec![s("x"), s("y")]);
    let power = Expr::pow(s("x"), e(9));
    let root = Expr::func(FuncKind::Sqrt, vec![s("x")]);
    assert_eq!(UniPoly::from_expr(&both, &x()).unwrap(), None);
    assert_eq!(UniPoly::from_expr(&power, &x()).unwrap(), None);
    assert_eq!(UniPoly::from_expr(&root, &x()).unwrap(), None);
});
case!(unipoly_node_budget, {
    assert!(UniPoly::from_expr(&a(vec![s("x"); 5_000]), &x()).is_err());
});
case!(multipoly_basic_shape, {
    assert!(MultiPoly::zero().is_zero() && MultiPoly::zero().as_constant().is_none());
    assert_eq!(MultiPoly::constant(r(7)).as_constant(), Some(&r(7)));
    assert_eq!(MultiPoly::var(x()).degree_in(&x()), 1);
});
case!(multipoly_add_sub_neg, {
    let xp = MultiPoly::var(x());
    assert_eq!(xp.checked_add(&xp).unwrap(), mp(m(vec![e(2), s("x")])));
    assert!(xp.checked_sub(&xp).unwrap().is_zero());
    let neg = xp.checked_neg().unwrap();
    assert!(neg.checked_add(&xp).unwrap().is_zero());
});
case!(multipoly_mul_and_pow, {
    let sum = mp(a(vec![s("x"), s("y")]));
    let square = sum.checked_mul(&sum).unwrap();
    assert_eq!(square, sum.checked_pow(2).unwrap());
    assert_eq!(square.terms().len(), 3);
});
case!(multipoly_eval_and_substitute, {
    let value = mp(m(vec![Expr::pow(s("x"), e(2)), s("y")]));
    let values = std::collections::BTreeMap::from([(x(), r(2)), (SymbolId::new("y"), r(3))]);
    assert_eq!(value.eval(&values).unwrap(), r(12));
    let replacement = mp(a(vec![s("y"), e(1)]));
    let expected = mp(m(vec![Expr::pow(a(vec![s("y"), e(1)]), e(2)), s("y")]));
    assert_eq!(value.substitute_var(&x(), &replacement).unwrap(), expected);
});
case!(multipoly_coeffs_in, {
    let value = mp(a(vec![
        Expr::pow(s("x"), e(2)),
        m(vec![e(3), s("x")]),
        e(1),
    ]));
    let groups = value.coeffs_in(&x());
    assert_eq!((groups.len(), value.degree_in(&x())), (3, 2));
});
case!(multipoly_primitive_canonical, {
    let value = mp(a(vec![m(vec![Expr::rat(1, 2), s("x")]), Expr::rat(1, 3)]));
    let (content, primitive) = value.primitive_canonical().unwrap();
    let expected = mp(a(vec![m(vec![e(3), s("x")]), e(2)]));
    assert_eq!((content, primitive), (f(1, 6), expected));
});
case!(multipoly_exact_division_quadratic, {
    let disc = mp(a(vec![
        Expr::pow(s("b"), e(2)),
        m(vec![e(-4), s("a"), s("c")]),
    ]));
    let negated = disc.checked_neg().unwrap();
    let quotient = negated.exact_div_by(&disc).unwrap().unwrap();
    assert_eq!(quotient.as_constant(), Some(&r(-1)));
});
case!(multipoly_exact_division_edges, {
    let value = mp(a(vec![Expr::pow(s("x"), e(2)), e(1)]));
    assert_eq!(value.exact_div_by(&MultiPoly::var(x())).unwrap(), None);
    assert!(value.exact_div_by(&MultiPoly::zero()).is_err());
});
case!(multipoly_expr_roundtrip, {
    let value = mp(m(vec![a(vec![s("x"), s("y")]), a(vec![s("x"), e(-1)])]));
    assert_eq!(MultiPoly::from_expr(&value.to_expr()).unwrap(), Some(value));
});
case!(multipoly_from_expr_rejects, {
    let root = Expr::func(FuncKind::Sqrt, vec![s("x")]);
    assert_eq!(MultiPoly::from_expr(&root).unwrap(), None);
    let fractional = Expr::pow(s("x"), Expr::rat(1, 2));
    assert_eq!(MultiPoly::from_expr(&fractional).unwrap(), None);
});
case!(multipoly_node_budget, {
    assert!(MultiPoly::from_expr(&a(vec![s("x"); 5_000])).is_err());
});
case!(surd_cmp_distinct_radicands, {
    let five = QuadSurd::from_sqrt_int(&n(5)).unwrap();
    let ten_minus_one = QuadSurd::new(r(-1), r(1), n(10)).unwrap();
    let six = QuadSurd::from_sqrt_int(&n(6)).unwrap();
    let left = sd(&r(1), &r(1), 2);
    assert_eq!(left.cmp_real(&five).unwrap(), Ordering::Greater);
    assert_eq!(six.cmp_real(&ten_minus_one).unwrap(), Ordering::Greater);
});
case!(surd_cmp_two_radicals_cross_term, {
    let right = QuadSurd::new(r(-1), r(1), n(3)).unwrap();
    let left = QuadSurd::from_sqrt_int(&n(2)).unwrap();
    assert_eq!(left.cmp_real(&right).unwrap(), Ordering::Greater);
});
case!(surd_cmp_signs_and_equality, {
    let (neg2, neg3) = (sd(&r(0), &r(-1), 2), sd(&r(0), &r(-1), 3));
    let same = QuadSurd::new(r(1), r(1), n(2)).unwrap();
    assert_eq!(neg2.cmp_real(&neg3).unwrap(), Ordering::Greater);
    let root = sd(&r(1), &r(1), 2);
    assert_eq!(same.cmp_real(&root).unwrap(), Ordering::Equal);
});
case!(surd_cmp_same_radicand_and_signs, {
    let left = sd(&r(1), &r(2), 3);
    let right = sd(&r(1), &r(1), 3);
    assert_eq!(left.cmp_real(&right).unwrap(), Ordering::Greater);
    assert_eq!(left.sign_real().unwrap(), Ordering::Greater);
    assert_eq!(sd(&r(0), &r(-1), 2).sign_real().unwrap(), Ordering::Less);
});
case!(surd_cmp_matches_f64_oracle, {
    for value in 1_i64..=30 {
        let left = QuadSurd::new(r(1), r(1), n(value)).unwrap();
        let right = QuadSurd::from_sqrt_int(&n(2 * value)).unwrap();
        let approx = value as f64;
        let expected = (1.0 + approx.sqrt())
            .partial_cmp(&(2.0 * approx).sqrt())
            .unwrap();
        assert_eq!(left.cmp_real(&right).unwrap(), expected, "pair {value}");
    }
});
case!(endpoint_orders_by_value_not_shape, {
    let ordering = cmp(&ep(e(2)), &ep(Expr::rat(1, 2)));
    assert_eq!(ordering, Some(Ordering::Greater));
    assert_eq!(cmp(&ep(e(-1)), &ep(e(0))), Some(Ordering::Less));
});
case!(endpoint_infinities_and_equal_expr, {
    assert_eq!(cmp(&Endpoint::NegInf, &ep(e(0))), Some(Ordering::Less));
    assert_eq!(cmp(&ep(e(0)), &Endpoint::PosInf), Some(Ordering::Less));
    assert_eq!(cmp(&ep(s("x")), &ep(s("x"))), Some(Ordering::Equal));
});
case!(endpoint_surd_order, {
    let root_two = Expr::func(FuncKind::Sqrt, vec![e(2)]);
    assert_eq!(cmp(&ep(root_two.clone()), &ep(e(2))), Some(Ordering::Less));
    assert_eq!(cmp(&ep(e(1)), &ep(root_two)), Some(Ordering::Less));
});
case!(endpoint_odd_roots, {
    assert_eq!(cmp(&ep(rt(3, 2)), &ep(rt(3, 3))), Some(Ordering::Less));
    let scaled = m(vec![e(2), rt(3, 2)]);
    assert_eq!(cmp(&ep(scaled), &ep(rt(3, 1))), Some(Ordering::Greater));
});
case!(endpoint_logs_order_and_reverse, {
    let (eight, four) = (lg(e(8), e(2)), lg(e(4), e(2)));
    let (half_four, half_two) = (lg(e(4), Expr::rat(1, 2)), lg(e(2), Expr::rat(1, 2)));
    assert_eq!(cmp(&ep(eight), &ep(four)), Some(Ordering::Greater));
    assert_eq!(cmp(&ep(half_four), &ep(half_two)), Some(Ordering::Less));
});
case!(endpoint_parametric_sqrt_under_guard, {
    let cond = Condition::from_guards([Guard::positive(s("a"))]);
    let root = Expr::func(FuncKind::Sqrt, vec![s("a")]);
    let negative = m(vec![e(-1), root.clone()]);
    let less = Some(Ordering::Less);
    assert_eq!(cmp_endpoint(&ep(negative), &ep(e(0)), &cond), less);
    assert_eq!(cmp_endpoint(&ep(e(0)), &ep(root), &cond), less);
});
case!(endpoint_natural_and_base_ten_logs, {
    let (ln_three, ln_two) = (ep(Expr::ln(e(3))), ep(Expr::ln(e(2))));
    assert_eq!(cmp(&ln_three, &ln_two), Some(Ordering::Greater));
    let (hundred, ten) = (ep(Expr::log10(e(100))), ep(Expr::log10(e(10))));
    assert_eq!(cmp(&hundred, &ten), Some(Ordering::Greater));
});
case!(endpoint_symbols_are_unorderable, {
    assert_eq!(cmp(&ep(s("x")), &ep(s("y"))), None);
});
case!(coalesce_keeps_punctured_hole, {
    let left = iv(Bound::neg_inf(), Bound::open(e(0)));
    let right = iv(Bound::open(e(0)), Bound::pos_inf());
    let merged = coalesce_intervals(vec![right, left], &c()).unwrap();
    assert_eq!(merged.len(), 2);
});
case!(coalesce_merges_closed_touch, {
    let left = iv(Bound::neg_inf(), Bound::closed(e(0)));
    let right = iv(Bound::closed(e(0)), Bound::pos_inf());
    let merged = coalesce_intervals(vec![left, right], &c()).unwrap();
    assert_eq!(merged, vec![Interval::all_reals()]);
});
case!(coalesce_sorts_and_keeps_gaps, {
    let left = iv(Bound::closed(e(0)), Bound::closed(e(1)));
    let touching = iv(Bound::closed(e(1)), Bound::closed(e(3)));
    let gap = iv(Bound::closed(e(2)), Bound::closed(e(3)));
    let joined = coalesce_intervals(vec![touching, left.clone()], &c()).unwrap();
    assert_eq!(joined.len(), 1);
    assert_eq!(coalesce_intervals(vec![gap, left], &c()).unwrap().len(), 2);
});
case!(coalesce_rejects_unorderable, {
    let first = iv(Bound::closed(s("x")), Bound::pos_inf());
    let second = iv(Bound::closed(s("y")), Bound::pos_inf());
    assert!(coalesce_intervals(vec![first, second], &c()).is_err());
});
case!(canonical_guard_identical_scaled_forms, {
    let half = a(vec![m(vec![Expr::rat(1, 2), s("a")]), e(-1)]);
    let two = a(vec![m(vec![e(2), s("a")]), e(-4)]);
    let reversed = a(vec![e(4), m(vec![e(-2), s("a")])]);
    let first = canonical_guard(RelOp::Neq, half, e(0)).unwrap();
    assert_eq!(canonical_guard(RelOp::Neq, two, e(0)).unwrap(), first);
    assert_eq!(canonical_guard(RelOp::Neq, reversed, e(0)).unwrap(), first);
});
case!(canonical_guard_flips_negative_leading, {
    let expected = canonical_guard(RelOp::Lt, a(vec![s("a"), e(-2)]), e(0)).unwrap();
    let reversed = a(vec![e(4), m(vec![e(-2), s("a")])]);
    let flipped = canonical_guard(RelOp::Gt, reversed, e(0)).unwrap();
    assert_eq!((flipped, expected.op()), (expected, RelOp::Lt));
});
case!(canonical_guard_rejects_non_polynomial, {
    let root = Expr::func(FuncKind::Sqrt, vec![s("x")]);
    assert!(canonical_guard(RelOp::Eq, root, e(0)).is_err());
});
