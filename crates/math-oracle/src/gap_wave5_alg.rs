//! Wave 5 differential generator extensions for Tiers 1–2 (number theory, systems of inequalities, skew-palindromic & mixed exam algebra).

use crate::gap_gen::{GapRng, fmt_linear, fmt_quad, frac};

/// Tier 1 Wave 5 arithmetic & number-theory patterns (`slot` 15..=17).
pub(crate) fn t1_arith(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    match slot {
        15 => {
            let g = rng.range_i64(2, 12);
            let a = g * rng.range_i64(2, 9);
            let b = g * rng.range_i64(2, 9);
            if rng.coin() {
                (
                    "m1.nt.gcd_euclid",
                    "nt_gcd",
                    format!("gcd({{{a}}},{{{b}}})"),
                )
            } else {
                ("m1.nt.lcm", "nt_lcm", format!("lcm({{{a}}},{{{b}}})"))
            }
        }
        16 => {
            if rng.coin() {
                let b = rng.range_i64(3, 19);
                let a = rng.range_i64(20, 250);
                ("m1.nt.modulo", "nt_mod", format!("mod({{{a}}},{{{b}}})"))
            } else {
                let p1 = *rng.pick(&[2, 3, 5]).unwrap_or(&2);
                let p2 = *rng.pick(&[3, 5, 7, 11]).unwrap_or(&3);
                let n = p1 * p1 * p2 * rng.range_i64(1, 5);
                (
                    "m1.nt.prime_factorization",
                    "nt_prime_factor",
                    format!("prime_factor({{{n}}})"),
                )
            }
        }
        _ => {
            let base = rng.range_i64(2, 20) * 10;
            let pct = rng.range_i64(1, 15) * 5;
            if rng.coin() {
                (
                    "m1.arith.percentages",
                    "arith_percent_markup",
                    format!("{base}*(1+percent({{{pct}}}))"),
                )
            } else {
                (
                    "m1.arith.percentages",
                    "arith_percent_of",
                    format!("percent({{{pct}}})*{base}"),
                )
            }
        }
    }
}

/// Tier 1 Wave 5 linear equation patterns (`slot` 15..=16).
pub(crate) fn t1_linear(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    let (a, b) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-6, 6));
    let (c, d) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-6, 6));
    match slot {
        15 => {
            let pct = *rng.pick(&[10, 20, 25, 40, 50, 75]).unwrap_or(&25);
            (
                "m1.linear.fractional",
                "linear_percent_coeff",
                format!("percent({{{pct}}})*x+({a})={b}"),
            )
        }
        _ => {
            let (p, q, r) = (
                rng.range_i64(2, 5),
                rng.range_i64(2, 5),
                rng.range_i64(2, 5),
            );
            (
                "m1.linear.fractional",
                "linear_three_fracs_mix",
                format!(
                    "{}-{}+{}={}",
                    frac(&fmt_linear(a, b, "x"), &p.to_string()),
                    frac(&fmt_linear(c, d, "x"), &q.to_string()),
                    frac("x", &r.to_string()),
                    rng.range_i64(-4, 4)
                ),
            )
        }
    }
}

/// Tier 1 Wave 5 quadratic patterns (`slot` 13..=14).
pub(crate) fn t1_quadratic(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    let (a, b) = (rng.range_i64(2, 5), rng.nonzero_i64(-5, 5));
    match slot {
        13 => (
            "m1.quad.double_root",
            "quad_double_root_expanded",
            format!("{}=0", fmt_quad(a * a, 2 * a * b, b * b, "x")),
        ),
        _ => {
            let (p, q) = (rng.range_i64(2, 5), rng.range_i64(2, 5));
            let c = rng.nonzero_i64(-6, 6);
            (
                "m1.quad.rational",
                "quad_nested_frac_eq",
                format!(
                    "{}-{}={}",
                    frac(&fmt_quad(1, b, 0, "x"), &p.to_string()),
                    frac(&fmt_linear(1, c, "x"), &q.to_string()),
                    rng.range_i64(-3, 4)
                ),
            )
        }
    }
}

/// Tier 1 Wave 5 polynomial & rational expression patterns (`slot` 12..=14).
pub(crate) fn t1_poly_expr(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    let (a, b) = (rng.range_i64(1, 4), rng.nonzero_i64(-4, 4));
    let c = rng.nonzero_i64(-4, 4);
    match slot {
        12 => {
            let r = rng.nonzero_i64(-3, 3);
            (
                "m2.poly.long_division_remainder",
                "poly_long_div_remainder",
                format!(
                    "polydiv({{x^3+({a})*x^2+({b})*x+({c})}},{{{}}})",
                    fmt_linear(1, -r, "x")
                ),
            )
        }
        13 => (
            "m2.expr.rational_combine",
            "rational_linear_and_factor_denom",
            format!(
                "{}-{}",
                frac(&b.to_string(), &format!("x+{a}")),
                frac(&c.to_string(), &format!("x^2+{a}*x"))
            ),
        ),
        _ => (
            "m2.expr.poly_expand",
            "poly_triple_product_minus_cube",
            format!(
                "({})*({})*({})-x^3",
                fmt_linear(1, a, "x"),
                fmt_linear(1, b, "x"),
                fmt_linear(1, c, "x")
            ),
        ),
    }
}

/// Tier 2 Wave 5 algebraic equation patterns (`slot` 18..=20).
pub(crate) fn t2_alg_eq(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    match slot {
        18 => {
            // u = x - 1/x with integer roots (u1, u2): x^4 - (u1+u2)x^3 + (u1*u2 - 2)x^2 + (u1+u2)x + 1 = 0.
            let (u1, u2) = (rng.nonzero_i64(-3, 3), rng.nonzero_i64(-3, 3));
            let p = -(u1 + u2);
            let q = u1 * u2 - 2;
            let neg_p = -p;
            (
                "m2.eq.skew_palindromic",
                "eq_skew_palindromic",
                format!("x^4+({p})*x^3+({q})*x^2+({neg_p})*x+1=0"),
            )
        }
        19 => {
            let (a, b) = (rng.nonzero_i64(-5, 5), rng.range_i64(1, 8));
            let c = rng.nonzero_i64(-4, 4);
            (
                "m2.eq.radical",
                "eq_sqrt_quad_eq_linear",
                format!(
                    "root2({{{}}})={}",
                    fmt_quad(1, a, b, "x"),
                    fmt_linear(1, c, "x")
                ),
            )
        }
        _ => {
            let a = rng.range_i64(-3, 2);
            let gap = rng.range_i64(3, 7);
            let b = a + gap;
            let rhs = rng.range_i64(1, gap - 1);
            (
                "m2.eq.abs",
                "eq_abs_diff_const",
                format!(
                    "abs({{{}}})-abs({{{}}})={rhs}",
                    fmt_linear(1, a, "x"),
                    fmt_linear(1, b, "x")
                ),
            )
        }
    }
}

/// Tier 2 Wave 5 exp/log equation patterns (`slot` 17..=19).
pub(crate) fn t2_exp_log(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    let (a, b, c) = (
        rng.range_i64(2, 4),
        rng.range_i64(1, 5),
        rng.range_i64(1, 4),
    );
    match slot {
        17 => (
            "m2.eq.log_ext",
            "eq_ln_quad_const",
            format!("ln({{{}}})={c}", fmt_quad(1, a, -b, "x")),
        ),
        18 => (
            "m2.eq.exp_ext",
            "eq_exp_three_shifted",
            format!("{a}^(x+2)+{a}^(x+1)+{a}^(x)={}", (a * a + a + 1) * c),
        ),
        _ => (
            "m2.eq.log_ext",
            "eq_log10_sum_const",
            format!(
                "log10({{{}}})+log10({{{}}})={}",
                fmt_linear(1, a, "x"),
                fmt_linear(1, b + 2, "x"),
                rng.range_i64(1, 2)
            ),
        ),
    }
}

/// Tier 2 Wave 5 inequality patterns (`slot` 17..=19).
pub(crate) fn t2_ineq(
    rng: &mut GapRng,
    slot: usize,
    op: &str,
) -> (&'static str, &'static str, String) {
    let (a, b) = (rng.range_i64(1, 4), rng.range_i64(1, 6));
    let (c, d) = (rng.nonzero_i64(-4, 4), rng.nonzero_i64(-4, 4));
    match slot {
        17 => (
            "m2.ineq.radical_log",
            "ineq_sqrt_neg_linear",
            format!(
                "root2({{{}}}){op}{}",
                fmt_linear(a, b, "x"),
                fmt_linear(-1, rng.range_i64(1, 5), "x")
            ),
        ),
        18 => {
            let e = if d == c { d + 1 } else { d };
            (
                "m2.ineq.rational",
                "ineq_rational_two_sides",
                format!(
                    "{}{op}{}",
                    frac(&fmt_linear(a, b, "x"), &fmt_linear(1, c, "x")),
                    frac(&rng.nonzero_i64(-4, 4).to_string(), &fmt_linear(1, e, "x"))
                ),
            )
        }
        _ => {
            if rng.coin() {
                (
                    "m2.ineq.abs_trans",
                    "ineq_exp_quad_exponent",
                    format!(
                        "2^({}){op}{}",
                        fmt_quad(1, -a, 0, "x"),
                        1i64 << rng.range_i64(1, 3)
                    ),
                )
            } else {
                (
                    "m2.ineq.radical_log",
                    "ineq_ln_quad_zero",
                    format!("ln({{x^2-{}}}){op}0", a * a),
                )
            }
        }
    }
}

/// Tier 2 Wave 5 inequality-system patterns (`slot` 12..=14).
pub(crate) fn t2_systems(
    rng: &mut GapRng,
    slot: usize,
) -> (&'static str, &'static str, String, Vec<&'static str>) {
    let (a, b) = (rng.range_i64(-4, 2), rng.range_i64(2, 6));
    let c = rng.range_i64(1, 4);
    match slot {
        12 => {
            if rng.coin() {
                (
                    "m2.ineq.system_bounded",
                    "sys_ineq_bounded",
                    format!(
                        "system({{{}>0}},{{{}<=0}})",
                        fmt_linear(2, -2 * a, "x"),
                        fmt_linear(1, -(a + b), "x")
                    ),
                    vec!["x"],
                )
            } else {
                (
                    "m2.ineq.system_unbounded",
                    "sys_ineq_unbounded",
                    format!("system({{x>{a}}},{{x>={}}})", a + c),
                    vec!["x"],
                )
            }
        }
        13 => (
            "m2.ineq.system_empty_and_quad",
            "sys_ineq_quad_linear",
            format!(
                "system({{{}<0}},{{{}>=0}})",
                fmt_quad(1, -c, -(c * 2), "x"),
                fmt_linear(1, -a, "x")
            ),
            vec!["x"],
        ),
        _ => (
            "m2.ineq.system_empty_and_quad",
            "sys_ineq_empty",
            format!("system({{x<{a}}},{{x>{}}})", a + c),
            vec!["x"],
        ),
    }
}
