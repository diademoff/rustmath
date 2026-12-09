//! Wave 4 differential generator extensions for Tiers 1–2 (advanced school & exam algebra).

use crate::gap_gen::{GapRng, fmt_linear, fmt_quad, frac};

/// Tier 1 Wave 4 arithmetic patterns (`slot` 12..=14).
pub(crate) fn t1_arith(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 15 {
        return crate::gap_wave5_alg::t1_arith(rng, slot);
    }
    let (w1, w2) = (rng.range_i64(1, 5), rng.range_i64(1, 5));
    let (d1, d2) = (rng.range_i64(2, 6), rng.range_i64(2, 6));
    let (n1, n2) = (rng.range_i64(1, d1 - 1), rng.range_i64(1, d2 - 1));
    match slot {
        12 => (
            "m1.arith.mixed_fractions",
            "mixed_frac_add_sub",
            format!(
                "mfrac({{{w1}}},{{{n1}}},{{{d1}}})+mfrac({{{w2}}},{{{n2}}},{{{d2}}})-{}",
                frac(&rng.range_i64(1, 5).to_string(), &d1.to_string())
            ),
        ),
        13 => (
            "m1.arith.mixed_division",
            "mixed_frac_div",
            frac(
                &format!("mfrac({{{w1}}},{{{n1}}},{{{d1}}})"),
                &format!("mfrac({{{w2}}},{{{n2}}},{{{d2}}})"),
            ),
        ),
        _ => {
            let p = *rng.pick(&[2, 3, 5, 7]).unwrap_or(&2);
            let q = *rng.pick(&[3, 5, 6, 7]).unwrap_or(&3);
            let (p, q) = if p == q { (p, q + 2) } else { (p, q) };
            (
                "m2.radicals.rationalize_binomial",
                "surd_conjugate_sum",
                format!(
                    "{}+{}",
                    frac("1", &format!("root2({{{p}}})-root2({{{q}}})")),
                    frac("1", &format!("root2({{{p}}})+root2({{{q}}})"))
                ),
            )
        }
    }
}

/// Tier 1 Wave 4 linear equation patterns (`slot` 12..=14).
pub(crate) fn t1_linear(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 15 {
        return crate::gap_wave5_alg::t1_linear(rng, slot);
    }
    let (a, b) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-6, 6));
    let (c, d) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-6, 6));
    match slot {
        12 => {
            let (w1, w2) = (rng.range_i64(1, 4), rng.range_i64(1, 5));
            let (d1, d2) = (rng.range_i64(2, 5), rng.range_i64(2, 5));
            (
                "m1.linear.fractional",
                "linear_mixed_coeff",
                format!(
                    "mfrac({{{w1}}},{{1}},{{{d1}}})*x+{}=mfrac({{{w2}}},{{1}},{{{d2}}})",
                    frac(&a.abs().to_string(), &d2.to_string())
                ),
            )
        }
        13 => {
            let p = rng.range_i64(2, 6);
            let c_eff = if c == a { c + 1 } else { c };
            (
                "m1.linear.distributive",
                "linear_nested_frac_parens",
                format!(
                    "{}={}",
                    frac(
                        &format!(
                            "{a}*({})-({c_eff})*({})",
                            fmt_linear(1, b, "x"),
                            fmt_linear(1, d, "x")
                        ),
                        &p.to_string()
                    ),
                    rng.range_i64(-5, 5)
                ),
            )
        }
        _ => (
            "m1.linear.both_sides",
            "linear_diff_squares_cancel",
            format!(
                "({})^2-({})^2={}",
                fmt_linear(1, a, "x"),
                fmt_linear(1, if b == a { b + 1 } else { b }, "x"),
                c
            ),
        ),
    }
}

/// Tier 1 Wave 4 quadratic patterns (`slot` 10..=12).
pub(crate) fn t1_quadratic(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 13 {
        return crate::gap_wave5_alg::t1_quadratic(rng, slot);
    }
    let (a, b) = (rng.nonzero_i64(-4, 4), rng.nonzero_i64(-5, 5));
    let (c, d) = (rng.nonzero_i64(-4, 4), rng.nonzero_i64(-5, 5));
    match slot {
        10 => {
            let c_eff = if c.abs() == a.abs() { c + 2 } else { c };
            (
                "m1.quad.unnormalized",
                "quad_square_eq_square",
                format!(
                    "({})^2=({})^2",
                    fmt_linear(a, b, "x"),
                    fmt_linear(c_eff, d, "x")
                ),
            )
        }
        11 => {
            let (p, q, r) = (
                rng.range_i64(2, 5),
                rng.range_i64(2, 5),
                rng.range_i64(2, 5),
            );
            (
                "m1.quad.rational",
                "quad_three_fracs_zero",
                format!(
                    "{}+{}+{}=0",
                    frac("x^2", &p.to_string()),
                    frac(&format!("{b}*x"), &q.to_string()),
                    frac(&d.to_string(), &r.to_string())
                ),
            )
        }
        _ => (
            "m1.quad.unnormalized",
            "quad_two_products_sum",
            format!(
                "({})*({})+({})*({})={}",
                fmt_linear(1, a, "x"),
                fmt_linear(1, b, "x"),
                fmt_linear(1, c, "x"),
                fmt_linear(1, d, "x"),
                rng.range_i64(-4, 4)
            ),
        ),
    }
}

/// Tier 1 Wave 4 polynomial/rational expression patterns (`slot` 9..=11).
pub(crate) fn t1_poly_expr(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 12 {
        return crate::gap_wave5_alg::t1_poly_expr(rng, slot);
    }
    let (a, b) = (rng.range_i64(1, 3), rng.range_i64(1, 4));
    match slot {
        9 => (
            "m2.expr.poly_expand",
            "poly_cube_diff_expand",
            format!("({a}*x+{b})^3-({a}*x-{b})^3"),
        ),
        10 => {
            let (r, p, q) = (
                rng.nonzero_i64(-4, 4),
                rng.range_i64(-3, 3),
                rng.nonzero_i64(-3, 3),
            );
            let (c2, c1, c0) = (p - r, q - p * r, -q * r);
            (
                "m2.poly.long_division_exact",
                "poly_long_div_cubic",
                format!(
                    "polydiv({{x^3+({c2})*x^2+({c1})*x+({c0})}},{{{}}})",
                    fmt_linear(1, -r, "x")
                ),
            )
        }
        _ => (
            "m2.expr.rational_simplify",
            "rational_complex_fraction",
            frac(
                &format!("1+{}", frac(&b.to_string(), "x")),
                &format!("1-{}", frac(&(b * b).to_string(), "x^2")),
            ),
        ),
    }
}

/// Tier 2 Wave 4 algebraic equation patterns (`slot` 15..=17).
pub(crate) fn t2_alg_eq(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 18 {
        return crate::gap_wave5_alg::t2_alg_eq(rng, slot);
    }
    let (a, b) = (rng.nonzero_i64(-4, 4), rng.range_i64(1, 5));
    match slot {
        15 => {
            // Rational substitution u = x + 1/x with roots (u1, u2) avoids nested degree-4 radicals.
            let (u1, u2) = (rng.nonzero_i64(-4, 4), rng.nonzero_i64(-4, 4));
            let p = -(u1 + u2);
            let q = u1 * u2 + 2;
            (
                "m2.eq.reciprocal_palindromic",
                "eq_palindromic_quartic",
                format!("x^4+({p})*x^3+({q})*x^2+({p})*x+1=0"),
            )
        }
        16 => {
            let r1 = rng.range_i64(1, 4);
            let r2 = rng.range_i64(-4, -1);
            let s = -(r1 + r2);
            let p = r1 * r2;
            (
                "m2.eq.rational",
                "eq_rational_quad_denom",
                format!(
                    "{}+{}={}",
                    frac(&a.to_string(), &fmt_quad(1, s, p, "x")),
                    frac(&b.to_string(), &fmt_linear(1, -r1, "x")),
                    frac(
                        &rng.nonzero_i64(-3, 3).to_string(),
                        &fmt_linear(1, -r2, "x")
                    )
                ),
            )
        }
        _ => (
            "m2.eq.abs",
            "eq_nested_abs",
            format!(
                "abs({{abs({{{}}})-{b}}})={}",
                fmt_linear(1, a, "x"),
                rng.range_i64(1, 4)
            ),
        ),
    }
}

/// Tier 2 Wave 4 exp/log equation patterns (`slot` 14..=16).
pub(crate) fn t2_exp_log(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 17 {
        return crate::gap_wave5_alg::t2_exp_log(rng, slot);
    }
    let (a, b, c) = (
        rng.range_i64(1, 4),
        rng.range_i64(1, 5),
        rng.range_i64(1, 5),
    );
    match slot {
        14 => {
            let (r1, r2, r3) = (1, rng.range_i64(2, 3), rng.range_i64(2, 4));
            let s1 = r1 + r2 + r3;
            let s2 = r1 * r2 + r2 * r3 + r1 * r3;
            let s3 = r1 * r2 * r3;
            (
                "m2.eq.exp_cubic_subst",
                "exp_cubic_base2",
                format!("8^x-{s1}*4^x+{s2}*2^x-{s3}=0"),
            )
        }
        15 => (
            "m2.eq.log_base_change",
            "log_base2_plus_base4",
            format!(
                "log({{{}}},{{2}})+log({{{}}},{{4}})={}",
                fmt_linear(a, b, "x"),
                fmt_linear(a, b, "x"),
                3 * rng.range_i64(1, 2)
            ),
        ),
        _ => (
            "m2.eq.log_ext",
            "ln_quad_eq_ln_linear",
            format!(
                "ln({{{}}})=ln({{{}}})",
                fmt_quad(1, a, -b, "x"),
                fmt_linear(a + 1, c, "x")
            ),
        ),
    }
}

/// Tier 2 Wave 4 inequality patterns (`slot` 14..=16).
pub(crate) fn t2_ineq(
    rng: &mut GapRng,
    slot: usize,
    op: &str,
) -> (&'static str, &'static str, String) {
    if slot >= 17 {
        return crate::gap_wave5_alg::t2_ineq(rng, slot, op);
    }
    let (a, b) = (rng.nonzero_i64(-3, 3), rng.range_i64(1, 5));
    let (c, d) = (rng.range_i64(1, 4), rng.range_i64(1, 5));
    match slot {
        14 => (
            "m2.ineq.nested_abs",
            "ineq_nested_abs",
            format!("abs({{abs({{{}}})-{b}}}){op}{c}", fmt_linear(1, a, "x")),
        ),
        15 => (
            "m2.ineq.log_exp_fractional_base",
            "ineq_exp_frac_power_bases",
            format!(
                "({})^({}){op}({})^({})",
                frac("1", "2"),
                fmt_linear(a, b, "x"),
                frac("1", "4"),
                fmt_linear(1, d - 3, "x")
            ),
        ),
        _ => (
            "m2.ineq.log_exp_fractional_base",
            "ineq_log_half_vs_log_half",
            format!(
                "log({{{}}},{{{}}}){op}log({{{}}},{{{}}})",
                fmt_linear(c + 1, b, "x"),
                frac("1", "2"),
                fmt_linear(1, d + 2, "x"),
                frac("1", "2")
            ),
        ),
    }
}

/// Tier 2 Wave 4 system patterns (`slot` 9..=11).
pub(crate) fn t2_systems(
    rng: &mut GapRng,
    slot: usize,
) -> (&'static str, &'static str, String, Vec<&'static str>) {
    if slot >= 12 {
        return crate::gap_wave5_alg::t2_systems(rng, slot);
    }
    let (r1, r2) = (rng.range_i64(1, 5), rng.range_i64(1, 5));
    let r2 = if r1 == r2 { r2 + 1 } else { r2 };
    match slot {
        9 => (
            "m2.sys.nonlinear_diff_squares",
            "sys_diff_squares",
            format!(
                "system({{=({{x^2-y^2}},{{{}}})}},{{=({{x+y}},{{{}}})}})",
                r1 * r1 - r2 * r2,
                r1 + r2
            ),
            vec!["x", "y"],
        ),
        10 => (
            "m2.sys.nonlinear_fractional",
            "sys_sum_and_recip_sum",
            format!(
                "system({{=({{x+y}},{{{}}})}},{{=({{{}+{}}},{{{}}})}})",
                r1 + r2,
                frac("1", "x"),
                frac("1", "y"),
                frac(&(r1 + r2).to_string(), &(r1 * r2).to_string())
            ),
            vec!["x", "y"],
        ),
        _ => {
            let r3 = rng.range_i64(1, 4);
            (
                "m2.sys.nonlinear_3x3_and_nosol",
                "sys_nonlinear_3x3",
                format!(
                    "system({{=({{x+y+z}},{{{}}})}},{{=({{x-y}},{{{}}})}},{{=({{x^2+y^2+z^2}},{{{}}})}})",
                    r1 + r2 + r3,
                    r1 - r2,
                    r1 * r1 + r2 * r2 + r3 * r3
                ),
                vec!["x", "y", "z"],
            )
        }
    }
}
