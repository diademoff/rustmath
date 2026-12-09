//! Tier 1 (Base) differential generators: arithmetic, linear, quadratic, expressions.

use crate::gap_gen::{
    GapRng, GapTopicSpec, GeneratedGapCase, fmt_linear, fmt_quad, frac, make_case, wrap,
};

/// Tier 1 topic registry.
pub const TOPICS: &[GapTopicSpec] = &[
    GapTopicSpec {
        tier: 1,
        topic: "arith",
        build: build_arith,
    },
    GapTopicSpec {
        tier: 1,
        topic: "linear",
        build: build_linear,
    },
    GapTopicSpec {
        tier: 1,
        topic: "quadratic",
        build: build_quadratic,
    },
    GapTopicSpec {
        tier: 1,
        topic: "poly_expr",
        build: build_poly_expr,
    },
];

fn build_arith(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let a = rng.nonzero_i64(-9, 9);
    let b = rng.range_i64(2, 9);
    let c = rng.nonzero_i64(-9, 9);
    let d = rng.range_i64(2, 9);
    let e = rng.range_i64(1, 6);
    let (sub, pat, body) = match idx % 15 {
        0 => (
            "m1.arith.fractions",
            "frac_add_mul",
            arith_frac_sum(a, b, c, d, e),
        ),
        1 => (
            "m1.arith.fractions",
            "mixed_fraction_addsub",
            arith_mixed(rng, b, d),
        ),
        2 => (
            "m1.arith.fractions",
            "nested_compound_frac",
            arith_compound(rng, a, b, c, d, e),
        ),
        3 => (
            "m1.arith.powers_roots",
            "neg_pow_surd_abs",
            format!(
                "({})^({})+root2({{{}}})-abs({{{a}}})",
                rng.range_i64(2, 5),
                rng.range_i64(-3, 3),
                e * e * 2
            ),
        ),
        4 => {
            let r = rng.range_i64(2, 5);
            (
                "m1.arith.powers_roots",
                "cube_and_square_root",
                format!("root({{3}},{{{}}})+root2({{{}}})", r * r * r, e * e * 3),
            )
        }
        5 => (
            "m1.arith.decimals",
            "decimal_fraction_mix",
            format!(
                "{}.5+{}*{}.25",
                rng.range_i64(1, 25),
                frac(&e.to_string(), &b.to_string()),
                rng.range_i64(1, 25)
            ),
        ),
        6 => {
            let k = rng.range_i64(2, 6);
            (
                "m1.arith.powers_roots",
                "conjugate_surd_sum",
                format!("frac({{1}},{{root2({{{k}}})+1}})+frac({{1}},{{root2({{{k}}})-1}})"),
            )
        }
        slot => arith_ext(rng, slot, b, c, d, e),
    };
    make_case(1, "arith", sub, pat, idx, wrap(&body))
}

fn arith_ext(
    rng: &mut GapRng,
    slot: usize,
    b: i64,
    c: i64,
    d: i64,
    e: i64,
) -> (&'static str, &'static str, String) {
    if slot >= 10 {
        return crate::gap_wave3_alg::t1_arith(rng, slot);
    }
    match slot {
        7 => {
            let r = *rng.pick(&[2, 3, 5, 7]).unwrap_or(&3);
            (
                "m1.arith.powers_roots",
                "squared_radical_frac_sum",
                format!(
                    "({})^2+{}",
                    frac(&e.to_string(), &format!("root2({{{r}}})")),
                    frac(&c.to_string(), &d.to_string())
                ),
            )
        }
        8 => {
            let r = *rng.pick(&[2, 3, 5]).unwrap_or(&2);
            (
                "m1.arith.powers_roots",
                "neg_pow_radical_frac",
                format!(
                    "({})^(-2)-{}",
                    frac(&format!("root2({{{r}}})"), &b.to_string()),
                    frac(&e.to_string(), &d.to_string())
                ),
            )
        }
        _ => (
            "m1.arith.fractions",
            "neg_frac_powers",
            format!(
                "(-{})^3+(-{})^2",
                frac(&e.to_string(), &b.to_string()),
                frac(&d.to_string(), &(b + 1).to_string())
            ),
        ),
    }
}

fn arith_frac_sum(a: i64, b: i64, c: i64, d: i64, e: i64) -> String {
    format!(
        "{}+{}*{}",
        frac(&a.to_string(), &b.to_string()),
        frac(&c.to_string(), &d.to_string()),
        frac(&e.to_string(), &(b + 1).to_string())
    )
}

fn arith_compound(rng: &mut GapRng, a: i64, b: i64, c: i64, d: i64, e: i64) -> String {
    frac(
        &format!("{}+{e}", frac(&a.to_string(), &b.to_string())),
        &format!(
            "{}-{}",
            frac(&c.to_string(), &d.to_string()),
            rng.range_i64(2, 6)
        ),
    )
}

fn arith_mixed(rng: &mut GapRng, b: i64, d: i64) -> String {
    let (w1, w2) = (rng.range_i64(1, 5), rng.range_i64(1, 5));
    let (n1, n2) = (rng.range_i64(1, b - 1), rng.range_i64(1, d - 1));
    let op = if rng.coin() { "+" } else { "-" };
    format!("mfrac({{{w1}}},{{{n1}}},{{{b}}}){op}mfrac({{{w2}}},{{{n2}}},{{{d}}})")
}

fn build_linear(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b) = (rng.nonzero_i64(-7, 7), rng.nonzero_i64(-9, 9));
    let (c, d) = (rng.nonzero_i64(-7, 7), rng.nonzero_i64(-9, 9));
    let (p, q) = (rng.range_i64(2, 7), rng.range_i64(2, 7));
    let (sub, pat, body) = match idx % 15 {
        0 => (
            "m1.linear.both_sides",
            "linear_both_sides",
            format!("{}={}", fmt_linear(a, b, "x"), fmt_linear(c, d, "x")),
        ),
        1 => (
            "m1.linear.distributive",
            "linear_nested_parens",
            linear_nested(rng, a, b, c, d),
        ),
        2 => (
            "m1.linear.fractional",
            "linear_two_fractions",
            linear_two_fracs(rng, a, b, c, d, p, q),
        ),
        3 => (
            "m1.linear.fractional",
            "linear_proportion",
            format!(
                "{}={}",
                frac(&fmt_linear(a, b, "x"), &p.to_string()),
                frac(&fmt_linear(c, d, "x"), &q.to_string())
            ),
        ),
        4 => (
            "m1.linear.both_sides",
            "linear_identity_or_contra",
            format!(
                "{}={}",
                fmt_linear(a, b, "x"),
                fmt_linear(
                    a,
                    if rng.coin() {
                        b
                    } else {
                        b + rng.nonzero_i64(-4, 4)
                    },
                    "x"
                )
            ),
        ),
        5 => (
            "m1.linear.distributive",
            "linear_decimal_coeffs",
            format!(
                "0.5*({})-0.25*({})={}.5",
                fmt_linear(a, b, "x"),
                fmt_linear(c, d, "x"),
                rng.range_i64(-4, 4)
            ),
        ),
        slot if slot >= 10 => crate::gap_wave3_alg::t1_linear(rng, slot),
        slot => linear_ext(rng, slot, a, b, c, d, p, q),
    };
    make_case(1, "linear", sub, pat, idx, wrap(&body))
}

#[allow(clippy::too_many_arguments)]
fn linear_ext(
    rng: &mut GapRng,
    slot: usize,
    a: i64,
    b: i64,
    c: i64,
    d: i64,
    p: i64,
    q: i64,
) -> (&'static str, &'static str, String) {
    match slot {
        6 => {
            let r = *rng.pick(&[2, 3, 5, 7]).unwrap_or(&3);
            let num = rng.range_i64(2, 7);
            (
                "m1.linear.fractional",
                "linear_frac_eq_sq_rad_frac",
                format!(
                    "{}=({})^2",
                    frac(&fmt_linear(1, b, "x"), &p.to_string()),
                    frac(&num.to_string(), &format!("root2({{{r}}})"))
                ),
            )
        }
        7 => (
            "m1.linear.fractional",
            "linear_mixed_frac_coeffs",
            format!(
                "mfrac({{1}},{{1}},{{{p}}})*x-{}=mfrac({{2}},{{1}},{{{p}}})",
                frac("1", &q.to_string())
            ),
        ),
        8 => {
            let r = *rng.pick(&[2, 3, 5]).unwrap_or(&2);
            (
                "m1.linear.both_sides",
                "linear_with_surd_consts",
                format!(
                    "{a}*x+root2({{{r}}})={}*x+{}*root2({{{r}}})",
                    if c == a { a + 1 } else { c },
                    rng.range_i64(2, 5)
                ),
            )
        }
        _ => (
            "m1.linear.fractional",
            "linear_nested_frac",
            format!(
                "{}={}",
                frac(
                    &format!("{}+({d})", frac(&fmt_linear(1, b, "x"), &p.to_string())),
                    &q.to_string()
                ),
                rng.nonzero_i64(-4, 4)
            ),
        ),
    }
}

fn linear_nested(rng: &mut GapRng, a: i64, b: i64, c: i64, d: i64) -> String {
    format!(
        "{}*({})+{}*({})={d}",
        rng.nonzero_i64(-5, 5),
        fmt_linear(a, b, "x"),
        rng.nonzero_i64(-5, 5),
        fmt_linear(c, -b, "x")
    )
}

fn linear_two_fracs(rng: &mut GapRng, a: i64, b: i64, c: i64, d: i64, p: i64, q: i64) -> String {
    format!(
        "{}+{}={}",
        frac(&fmt_linear(a, b, "x"), &p.to_string()),
        frac(&fmt_linear(c, d, "x"), &q.to_string()),
        rng.range_i64(-5, 5)
    )
}

fn build_quadratic(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b, c) = (
        rng.nonzero_i64(-5, 5),
        rng.range_i64(-8, 8),
        rng.range_i64(-8, 8),
    );
    let (d, e) = (rng.nonzero_i64(-5, 5), rng.range_i64(-7, 7));
    let (sub, pat, body) = match idx % 13 {
        0 => (
            "m1.quad.irrational",
            "quad_standard",
            format!("{}=0", fmt_quad(a, b, c, "x")),
        ),
        1 => (
            "m1.quad.unnormalized",
            "quad_product_unnorm",
            format!(
                "({})*({})={}",
                fmt_linear(a, b, "x"),
                fmt_linear(d, e, "x"),
                fmt_linear(c, e, "x")
            ),
        ),
        2 => (
            "m1.quad.unnormalized",
            "quad_squares_both_sides",
            format!(
                "({})^2=({})^2+{c}",
                fmt_linear(a, b, "x"),
                fmt_linear(d, e, "x")
            ),
        ),
        3 => (
            "m1.quad.rational",
            "quad_fractional_coeffs",
            format!(
                "{}*x^2+{}*x+({c})=0",
                frac(&a.to_string(), &rng.range_i64(2, 5).to_string()),
                frac(&b.to_string(), &rng.range_i64(2, 5).to_string())
            ),
        ),
        4 => {
            let k = rng.range_i64(2, 6);
            let u = fmt_linear(1, b, "x");
            (
                "m1.quad.unnormalized",
                "quad_shifted_u",
                format!("({u})^2-{k}*({u})+({c})=0"),
            )
        }
        5 => (
            "m1.quad.unnormalized",
            "quad_both_sides",
            format!("{}={}", fmt_quad(a, b, c, "x"), fmt_quad(d, e, -c, "x")),
        ),
        slot if slot >= 8 => crate::gap_wave3_alg::t1_quadratic(rng, slot),
        slot => quad_ext(rng, slot, b, c, d),
    };
    make_case(1, "quadratic", sub, pat, idx, wrap(&body))
}

fn quad_ext(
    rng: &mut GapRng,
    slot: usize,
    b: i64,
    c: i64,
    d: i64,
) -> (&'static str, &'static str, String) {
    if slot == 6 {
        let r = *rng.pick(&[2, 3, 5]).unwrap_or(&3);
        let num = rng.range_i64(2, 6);
        (
            "m1.quad.unnormalized",
            "quad_sq_eq_rad_frac_sq",
            format!(
                "({})^2=({})^2",
                fmt_linear(1, b, "x"),
                frac(&num.to_string(), &format!("root2({{{r}}})"))
            ),
        )
    } else {
        (
            "m1.quad.rational",
            "quad_frac_proportion",
            format!(
                "{}={}",
                frac(&fmt_quad(1, b, 0, "x"), &rng.range_i64(2, 5).to_string()),
                frac(&fmt_linear(d, c, "x"), &rng.range_i64(2, 5).to_string())
            ),
        )
    }
}

fn build_poly_expr(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-6, 6));
    let (c, d) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-6, 6));
    let (sub, pat, body) = match idx % 12 {
        0 => (
            "m2.expr.poly_expand",
            "poly_expand_sub_sq",
            format!(
                "({})*({})-({})^2",
                fmt_linear(a, b, "x"),
                fmt_linear(c, d, "x"),
                fmt_linear(1, b, "x")
            ),
        ),
        1 => (
            "m2.expr.rational_combine",
            "rational_add_two_linear",
            format!(
                "{}+{}",
                frac(&fmt_linear(a, b, "x"), &fmt_linear(1, c, "x")),
                frac(&fmt_linear(c, d, "x"), &fmt_linear(1, d, "x"))
            ),
        ),
        2 => {
            let (r1, r2) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-5, 5));
            (
                "m2.expr.rational_simplify",
                "rational_cancel_factor",
                frac(
                    &fmt_quad(1, -(r1 + r2), r1 * r2, "x"),
                    &fmt_quad(1, -2 * r1, r1 * r1, "x"),
                ),
            )
        }
        3 => (
            "m2.expr.rational_simplify",
            "sum_of_cubes_cancel",
            format!(
                "frac({{({})^3+({})^3}},{{({})}})",
                fmt_linear(1, a, "x"),
                b,
                fmt_linear(1, a + b, "x")
            ),
        ),
        4 => (
            "m2.expr.powers_logs",
            "log_combine_powers",
            format!(
                "ln({{x^{}}})+ln({{x^{}}})-ln({{x^2}})",
                rng.range_i64(2, 5),
                rng.range_i64(2, 4)
            ),
        ),
        slot if slot >= 7 => crate::gap_wave3_alg::t1_poly_expr(rng, slot),
        slot => poly_ext(rng, slot, a),
    };
    make_case(1, "poly_expr", sub, pat, idx, wrap(&body))
}

fn poly_ext(rng: &mut GapRng, slot: usize, a: i64) -> (&'static str, &'static str, String) {
    if slot == 5 {
        (
            "m2.expr.poly_expand",
            "poly_cube_diff",
            format!(
                "({})^3-({})^3",
                fmt_linear(1, a, "x"),
                fmt_linear(1, -a, "x")
            ),
        )
    } else {
        let k = rng.range_i64(1, 5);
        let m = rng.range_i64(1, 5);
        (
            "m2.expr.rational_simplify",
            "rational_compound_quotient",
            frac(
                &frac(&format!("x^2-{}", k * k), &format!("x+{m}")),
                &frac(&format!("x-{k}"), &format!("x^2-{}", m * m)),
            ),
        )
    }
}
