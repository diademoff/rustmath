//! Wave 3 differential generator extensions for Tiers 1–2 (algebra, exp/log, inequalities, systems).

use crate::gap_gen::{GapRng, fmt_linear, fmt_quad, frac};

/// Tier 1 Wave 3 arithmetic patterns (`slot` 10..=11).
pub(crate) fn t1_arith(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 12 {
        return crate::gap_wave4_alg::t1_arith(rng, slot);
    }
    match slot {
        10 => {
            let p = *rng.pick(&[3, 5, 6, 7]).unwrap_or(&5);
            let q = *rng.pick(&[2, 3, 5]).unwrap_or(&2);
            let (p, q) = if p == q { (p + 2, q) } else { (p, q) };
            let a = rng.nonzero_i64(-6, 6);
            (
                "m1.arith.powers_roots",
                "rationalize_two_sqrts",
                frac(&a.to_string(), &format!("root2({{{p}}})+root2({{{q}}})")),
            )
        }
        _ => {
            let p = *rng.pick(&[2, 3, 5]).unwrap_or(&2);
            let q = *rng.pick(&[3, 5, 7]).unwrap_or(&3);
            let (p, q) = if p == q { (p, q + 2) } else { (p, q) };
            (
                "m1.arith.powers_roots",
                "nested_sqrt_denest",
                format!("root2({{{}+2*root2({{{}}})}})", p + q, p * q),
            )
        }
    }
}

/// Tier 1 Wave 3 linear equation patterns (`slot` 10..=11).
pub(crate) fn t1_linear(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 12 {
        return crate::gap_wave4_alg::t1_linear(rng, slot);
    }
    let r = *rng.pick(&[2, 3, 5]).unwrap_or(&2);
    let (a, b) = (rng.nonzero_i64(-6, 6), rng.nonzero_i64(-6, 6));
    match slot {
        10 => (
            "m1.linear.both_sides",
            "linear_surd_coeff_x",
            format!("root2({{{r}}})*x+({a})={b}"),
        ),
        _ => {
            let p = rng.range_i64(2, 5);
            (
                "m1.linear.fractional",
                "linear_decimal_rad_mix",
                format!(
                    "0.5*({})-{}=({})^2",
                    fmt_linear(1, a, "x"),
                    frac(&fmt_linear(1, b, "x"), &p.to_string()),
                    frac(&rng.range_i64(2, 5).to_string(), &format!("root2({{{r}}})"))
                ),
            )
        }
    }
}

/// Tier 1 Wave 3 quadratic patterns (`slot` 8..=9).
pub(crate) fn t1_quadratic(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 10 {
        return crate::gap_wave4_alg::t1_quadratic(rng, slot);
    }
    let (a, b) = (rng.nonzero_i64(-5, 5), rng.range_i64(2, 7));
    let (p, q) = (rng.range_i64(2, 5), rng.range_i64(2, 5));
    match slot {
        8 => (
            "m1.quad.unnormalized",
            "quad_scaled_square_frac",
            format!(
                "{}={}",
                frac(&format!("({})^2", fmt_linear(1, a, "x")), &p.to_string()),
                frac(&b.to_string(), &q.to_string())
            ),
        ),
        _ => (
            "m1.quad.rational",
            "quad_diff_sq_frac_sum",
            format!(
                "{}+{}={}",
                frac(&format!("x^2-{}", a * a), &p.to_string()),
                frac(&fmt_linear(1, b, "x"), &q.to_string()),
                rng.range_i64(-3, 4)
            ),
        ),
    }
}

/// Tier 1 Wave 3 polynomial/rational expression patterns (`slot` 7..=8).
pub(crate) fn t1_poly_expr(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 9 {
        return crate::gap_wave4_alg::t1_poly_expr(rng, slot);
    }
    let a = rng.range_i64(1, 5);
    match slot {
        7 => (
            "m2.expr.rational_combine",
            "rational_three_terms_cancel",
            format!(
                "{}+{}-{}",
                frac("1", &format!("x-{a}")),
                frac("1", &format!("x+{a}")),
                frac(&format!("{}", 2 * a), &format!("x^2-{}", a * a))
            ),
        ),
        _ => (
            "m2.expr.rational_simplify",
            "rational_diff_of_squares_quotient",
            frac(&format!("(x+{a})^2-(x-{a})^2"), "x"),
        ),
    }
}

/// Tier 2 Wave 3 algebraic equation patterns (`slot` 11..=14).
pub(crate) fn t2_alg_eq(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 15 {
        return crate::gap_wave4_alg::t2_alg_eq(rng, slot);
    }
    let (a, b) = (rng.range_i64(1, 4), rng.nonzero_i64(-5, 5));
    let (c, d) = (rng.range_i64(1, 4), rng.nonzero_i64(-5, 5));
    match slot {
        11 => {
            let (r1, r2, r3, r4) = (
                rng.range_i64(-3, 3),
                rng.range_i64(-3, 3),
                rng.range_i64(-2, 2),
                rng.range_i64(-2, 2),
            );
            let (s1, p1) = (-(r1 + r2), r1 * r2);
            let (s2, p2) = (-(r3 + r4), r3 * r4);
            let (c3, c2, c1, c0) = (s1 + s2, p1 + p2 + s1 * s2, s1 * p2 + s2 * p1, p1 * p2);
            (
                "m2.eq.higher_poly",
                "quartic_rational_roots",
                format!("x^4+({c3})*x^3+({c2})*x^2+({c1})*x+({c0})=0"),
            )
        }
        12 => (
            "m2.eq.rational",
            "rational_three_terms_diff_sq",
            format!(
                "{}+{}={}",
                frac("1", &format!("x^2-{}", a * a)),
                frac("1", &format!("x-{a}")),
                frac(&c.to_string(), &format!("x+{a}"))
            ),
        ),
        13 => (
            "m2.eq.radical",
            "sqrt_eq_sqrt_linear",
            format!(
                "root2({{{}}})=root2({{{}}})",
                fmt_linear(a + 1, b.abs() + 1, "x"),
                fmt_linear(1, d.abs() + 2, "x")
            ),
        ),
        _ => (
            "m2.eq.abs",
            "abs_quadratic_eq",
            format!("abs({{{}}})={}", fmt_quad(1, b, d, "x"), c + 1),
        ),
    }
}

/// Tier 2 Wave 3 exponential/logarithmic patterns (`slot` 10..=13).
pub(crate) fn t2_exp_log(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 14 {
        return crate::gap_wave4_alg::t2_exp_log(rng, slot);
    }
    let (a, b, c) = (
        rng.range_i64(2, 4),
        rng.range_i64(1, 5),
        rng.range_i64(1, 6),
    );
    match slot {
        10 => (
            "m2.eq.exp_ext",
            "exp_shifted_diff_two",
            format!("{a}^(x+2)-{a}^(x)={}", (a * a - 1) * c),
        ),
        11 => (
            "m2.eq.exp_ext",
            "exp_neg_shift_sum",
            format!("{a}^(x+1)+{a}^(x-1)={}", (a * a + 1) * b),
        ),
        12 => (
            "m2.eq.log_ext",
            "log_coeff_two_eq_ln",
            format!(
                "2*ln({{{}}})=ln({{{}}})",
                fmt_linear(1, b, "x"),
                fmt_linear(a + 1, c + 4, "x")
            ),
        ),
        _ => (
            "m2.eq.log_ext",
            "log_base2_diff_const",
            format!(
                "log({{{}}},{{2}})-log({{{}}},{{2}})={}",
                fmt_linear(3, b + 4, "x"),
                fmt_linear(1, c, "x"),
                rng.range_i64(1, 2)
            ),
        ),
    }
}

/// Tier 2 Wave 3 inequality patterns (`slot` 10..=13).
pub(crate) fn t2_ineq(
    rng: &mut GapRng,
    slot: usize,
    op: &str,
) -> (&'static str, &'static str, String) {
    if slot >= 14 {
        return crate::gap_wave4_alg::t2_ineq(rng, slot, op);
    }
    let (a, b) = (rng.nonzero_i64(-4, 4), rng.nonzero_i64(-6, 6));
    let (c, d) = (rng.nonzero_i64(-4, 4), rng.nonzero_i64(-6, 6));
    match slot {
        10 => (
            "m2.ineq.abs_trans",
            "ineq_abs_vs_abs",
            format!(
                "abs({{{}}}){op}abs({{{}}})",
                fmt_linear(a, b, "x"),
                fmt_linear(if c.abs() == a.abs() { c + 1 } else { c }, d, "x")
            ),
        ),
        11 => (
            "m2.ineq.radical_log",
            "ineq_sqrt_vs_linear",
            format!(
                "root2({{{}}}){op}{}",
                fmt_linear(1, b.abs() + 2, "x"),
                fmt_linear(1, rng.range_i64(-3, 3), "x")
            ),
        ),
        12 => (
            "m2.ineq.radical_log",
            "ineq_ln_vs_ln",
            format!(
                "ln({{{}}}){op}ln({{{}}})",
                fmt_linear(a.abs() + 1, b.abs() + 1, "x"),
                fmt_linear(1, d.abs() + 2, "x")
            ),
        ),
        _ => (
            "m2.ineq.abs_trans",
            "ineq_exp_power_bases",
            format!(
                "2^({}){op}4^({})",
                fmt_linear(a, b, "x"),
                fmt_linear(1, d, "x")
            ),
        ),
    }
}

/// Tier 2 Wave 3 system patterns (`slot` 6..=8).
pub(crate) fn t2_systems(
    rng: &mut GapRng,
    slot: usize,
) -> (&'static str, &'static str, String, Vec<&'static str>) {
    if slot >= 9 {
        return crate::gap_wave4_alg::t2_systems(rng, slot);
    }
    let (a, b) = (rng.nonzero_i64(-4, 4), rng.range_i64(-5, 5));
    let (c, d) = (rng.nonzero_i64(-4, 4), rng.range_i64(-5, 5));
    match slot {
        6 => (
            "m2.sys.general",
            "sys_two_parabolas",
            format!(
                "system({{=({{y}},{{{}}})}},{{=({{y}},{{{}}})}})",
                fmt_quad(1, a, b, "x"),
                fmt_quad(-1, c, d + 4, "x")
            ),
            vec!["x", "y"],
        ),
        7 => {
            let (r1, r2) = (rng.range_i64(1, 4), rng.range_i64(2, 5));
            (
                "m2.sys.general",
                "sys_sum_squares_product",
                format!(
                    "system({{=({{x^2+y^2}},{{{}}})}},{{=({{x*y}},{{{}}})}})",
                    r1 * r1 + r2 * r2,
                    r1 * r2
                ),
                vec!["x", "y"],
            )
        }
        _ => (
            "m2.sys.2x2_unique",
            "sys_2x2_fractional",
            format!(
                "system({{=({{{}+{}}},{{{a}}})}},{{=({{{}-{}}},{{{c}}})}})",
                frac("x", "2"),
                frac("y", "3"),
                frac("x", "3"),
                frac("y", "2")
            ),
            vec!["x", "y"],
        ),
    }
}
