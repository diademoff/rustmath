//! Tier 2 (Intermediate Algebra) differential generators: equations, exp/log, inequalities, systems.

use crate::gap_gen::{
    GapRng, GapTopicSpec, GeneratedGapCase, fmt_linear, fmt_quad, frac, make_case, wrap,
};

/// Tier 2 topic registry.
pub const TOPICS: &[GapTopicSpec] = &[
    GapTopicSpec {
        tier: 2,
        topic: "alg_eq",
        build: build_alg_eq,
    },
    GapTopicSpec {
        tier: 2,
        topic: "exp_log_eq",
        build: build_exp_log_eq,
    },
    GapTopicSpec {
        tier: 2,
        topic: "ineq",
        build: build_ineq,
    },
    GapTopicSpec {
        tier: 2,
        topic: "systems",
        build: build_systems,
    },
];

fn build_alg_eq(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-6, 6));
    let (c, d) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-6, 6));
    let (sub, pat, body) = match idx % 21 {
        0 => alg_cubic(rng),
        1 => (
            "m2.eq.higher_poly",
            "biquadratic",
            format!("x^4+({a})*x^2+({b})=0"),
        ),
        2 => (
            "m2.eq.two_frac",
            "rational_two_poles",
            format!(
                "{}+{}={}",
                frac(&a.to_string(), &fmt_linear(1, b, "x")),
                frac(&c.to_string(), &fmt_linear(1, d, "x")),
                rng.nonzero_i64(-3, 3)
            ),
        ),
        3 => (
            "m2.eq.rational",
            "rational_shared_diff_sq",
            format!(
                "{}-{}={}",
                frac(&fmt_linear(1, a, "x"), &fmt_linear(1, -2, "x")),
                frac(&b.to_string(), &fmt_linear(1, 2, "x")),
                frac(&c.to_string(), "x^2-4")
            ),
        ),
        4 => (
            "m2.eq.radical",
            "single_sqrt_linear",
            format!(
                "root2({{{}}})={}",
                fmt_linear(a.abs(), b, "x"),
                fmt_linear(1, c, "x")
            ),
        ),
        5 => (
            "m2.eq.radical",
            "two_sqrts_sum",
            format!(
                "root2({{{}}})+root2({{{}}})={}",
                fmt_linear(1, b.abs(), "x"),
                fmt_linear(1, d.abs() + 2, "x"),
                rng.range_i64(2, 7)
            ),
        ),
        6 => ("m2.eq.abs", "abs_linear_or_sum", alg_abs(rng, a, b, c, d)),
        slot if slot >= 11 => crate::gap_wave3_alg::t2_alg_eq(rng, slot),
        slot => alg_eq_ext(rng, slot, a, b, c, d),
    };
    make_case(2, "alg_eq", sub, pat, idx, wrap(&body))
}

fn alg_eq_ext(
    rng: &mut GapRng,
    slot: usize,
    a: i64,
    b: i64,
    c: i64,
    d: i64,
) -> (&'static str, &'static str, String) {
    match slot {
        7 => (
            "m2.eq.radical",
            "cube_root_linear",
            format!(
                "root({{3}},{{{}}})={}",
                fmt_linear(a, b, "x"),
                rng.nonzero_i64(-4, 4)
            ),
        ),
        8 => (
            "m2.eq.abs",
            "abs_eq_abs",
            format!(
                "abs({{{}}})=abs({{{}}})",
                fmt_linear(a, b, "x"),
                fmt_linear(c, d, "x")
            ),
        ),
        9 => (
            "m2.eq.radical",
            "two_sqrts_diff",
            format!(
                "root2({{{}}})-root2({{{}}})={}",
                fmt_linear(2, b.abs(), "x"),
                fmt_linear(1, d.abs(), "x"),
                rng.range_i64(1, 4)
            ),
        ),
        _ => (
            "m2.eq.radical",
            "scaled_sqrt_plus_const",
            format!(
                "{}*root2({{{}}})+({})={}",
                rng.range_i64(2, 4),
                fmt_linear(1, b.abs(), "x"),
                c,
                fmt_linear(1, d, "x")
            ),
        ),
    }
}

fn alg_cubic(rng: &mut GapRng) -> (&'static str, &'static str, String) {
    let (r1, r2, r3) = (
        rng.range_i64(-4, 4),
        rng.range_i64(-4, 4),
        rng.range_i64(-4, 4),
    );
    let (c2, c1, c0) = (
        -(r1 + r2 + r3),
        r1 * r2 + r2 * r3 + r1 * r3,
        -(r1 * r2 * r3),
    );
    (
        "m2.eq.higher_poly",
        "cubic_rational_roots",
        format!("x^3+({c2})*x^2+({c1})*x+({c0})=0"),
    )
}

fn alg_abs(rng: &mut GapRng, a: i64, b: i64, c: i64, d: i64) -> String {
    if rng.coin() {
        format!(
            "abs({{{}}})={}",
            fmt_linear(a, b, "x"),
            fmt_linear(c, d, "x")
        )
    } else {
        format!(
            "abs({{{}}})+abs({{{}}})={}",
            fmt_linear(1, b, "x"),
            fmt_linear(1, d, "x"),
            rng.range_i64(3, 10)
        )
    }
}

fn build_exp_log_eq(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b) = (rng.range_i64(2, 5), rng.nonzero_i64(-5, 5));
    let (c, d) = (rng.range_i64(1, 9), rng.nonzero_i64(-4, 4));
    let (sub, pat, body) = match idx % 20 {
        0 => (
            "m2.eq.exp_log",
            "exp_single_linear",
            format!("\\e^({})={c}", fmt_linear(b, d, "x")),
        ),
        1 => {
            let base2 = if a == 2 { 3 } else { 2 };
            (
                "m2.eq.exp_ext",
                "exp_diff_bases",
                format!(
                    "{a}^({})={base2}^({})",
                    fmt_linear(1, b, "x"),
                    fmt_linear(2, d, "x")
                ),
            )
        }
        2 => {
            let (r1, r2) = (rng.range_i64(1, 4), rng.range_i64(1, 4));
            (
                "m2.eq.exp_ext",
                "exp_quadratic_in_ex",
                format!("\\e^(2*x)-{}*\\e^(x)+{}=0", r1 + r2, r1 * r2),
            )
        }
        3 => (
            "m2.eq.log_ext",
            "ln_sum_equals_ln",
            format!(
                "ln({{{}}})+ln({{{}}})=ln({{{}}})",
                fmt_linear(1, b.abs(), "x"),
                fmt_linear(1, c, "x"),
                c + 4
            ),
        ),
        4 => (
            "m2.eq.log_ext",
            "log_mixed_bases_2_4",
            format!(
                "log({{x+1}},{{2}})+log({{x+1}},{{4}})={}",
                rng.range_i64(1, 5)
            ),
        ),
        5 => (
            "m2.eq.log_ext",
            "ln_quad_domain_filter",
            format!("ln({{x^2-{}}})=ln({{{}}})", a * a, fmt_linear(1, a, "x")),
        ),
        slot if slot >= 10 => crate::gap_wave3_alg::t2_exp_log(rng, slot),
        slot => exp_log_ext(rng, slot, a, b, c),
    };
    make_case(2, "exp_log_eq", sub, pat, idx, wrap(&body))
}

fn exp_log_ext(
    rng: &mut GapRng,
    slot: usize,
    a: i64,
    b: i64,
    c: i64,
) -> (&'static str, &'static str, String) {
    match slot {
        6 => (
            "m2.eq.exp_ext",
            "exp_base_a_quadratic",
            format!("{a}^(2*x)-{}*{a}^(x)+{c}=0", c + 1),
        ),
        7 => (
            "m2.eq.exp_ext",
            "exp_shifted_sum",
            format!("{a}^(x+1)+{a}^(x)={}", (a + 1) * c),
        ),
        8 => (
            "m2.eq.log_ext",
            "ln_diff_const",
            format!(
                "ln({{{}}})-ln({{{}}})={}",
                fmt_linear(2, b.abs(), "x"),
                fmt_linear(1, c, "x"),
                rng.range_i64(1, 3)
            ),
        ),
        _ => {
            let (r1, r2) = (rng.range_i64(-2, 3), rng.range_i64(-2, 3));
            (
                "m2.eq.log_ext",
                "ln_quadratic",
                format!("ln({{x}})^2+({})*ln({{x}})+({})=0", -(r1 + r2), r1 * r2),
            )
        }
    }
}

fn build_ineq(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let op = *rng.pick(&["<", "<=", ">", ">="]).unwrap_or(&"<");
    let (a, b) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-7, 7));
    let (c, d) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-7, 7));
    let (sub, pat, body) = match idx % 20 {
        0 => (
            "m2.ineq.linear",
            "ineq_linear",
            format!("{}{op}{}", fmt_linear(a, b, "x"), fmt_linear(c, d, "x")),
        ),
        1 => (
            "m2.ineq.poly",
            "ineq_quadratic",
            format!("{}{op}0", fmt_quad(a, b, c, "x")),
        ),
        2 => (
            "m2.ineq.poly_signed",
            "ineq_factored_cubic",
            ineq_cubic(rng, op),
        ),
        3 => (
            "m2.ineq.rational",
            "ineq_rational_nonzero_rhs",
            format!(
                "{}{op}{}",
                frac(&fmt_linear(a, b, "x"), &fmt_linear(1, c, "x")),
                rng.range_i64(-3, 3)
            ),
        ),
        4 => (
            "m2.ineq.abs_trans",
            "ineq_abs_const",
            format!(
                "abs({{{}}}){op}{}",
                fmt_linear(a, b, "x"),
                rng.range_i64(1, 8)
            ),
        ),
        5 => (
            "m2.ineq.radical_log",
            "ineq_sqrt_const",
            format!(
                "root2({{{}}}){op}{}",
                fmt_linear(1, b.abs(), "x"),
                rng.range_i64(1, 5)
            ),
        ),
        slot if slot >= 10 => crate::gap_wave3_alg::t2_ineq(rng, slot, op),
        slot => ineq_ext(rng, slot, op, a, b, d),
    };
    make_case(2, "ineq", sub, pat, idx, wrap(&body))
}

fn ineq_ext(
    rng: &mut GapRng,
    slot: usize,
    op: &str,
    a: i64,
    b: i64,
    d: i64,
) -> (&'static str, &'static str, String) {
    match slot {
        6 => (
            "m2.ineq.radical_log",
            "ineq_ln_linear",
            format!(
                "ln({{{}}}){op}{}",
                fmt_linear(a.abs(), b, "x"),
                rng.range_i64(-2, 3)
            ),
        ),
        7 => (
            "m2.ineq.abs_trans",
            "ineq_exp_linear",
            format!(
                "2^({}){op}{}",
                fmt_linear(a, b, "x"),
                1i64 << rng.range_i64(1, 4)
            ),
        ),
        8 => (
            "m2.ineq.rational",
            "ineq_rational_quad_den",
            format!(
                "{}{op}0",
                frac(
                    &fmt_linear(1, b, "x"),
                    &format!("x^2-{}", rng.range_i64(1, 4).pow(2))
                )
            ),
        ),
        _ => (
            "m2.ineq.abs_trans",
            "ineq_abs_linear_rhs",
            format!(
                "abs({{{}}}){op}{}",
                fmt_linear(a, b, "x"),
                fmt_linear(1, d, "x")
            ),
        ),
    }
}

fn ineq_cubic(rng: &mut GapRng, op: &str) -> String {
    format!(
        "({})*({})*({}){op}0",
        fmt_linear(1, -rng.range_i64(-4, 4), "x"),
        fmt_linear(1, -rng.range_i64(-4, 4), "x"),
        fmt_linear(1, -rng.range_i64(-4, 4), "x")
    )
}

fn build_systems(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-5, 5));
    let (c, d) = (rng.nonzero_i64(-5, 5), rng.nonzero_i64(-5, 5));
    let (e, f) = (rng.range_i64(-8, 8), rng.range_i64(-8, 8));
    let (sub, pat, body, vars) = match idx % 15 {
        0 => (
            "m2.sys.2x2_unique",
            "sys_2x2_linear",
            format!("system({{=({{{a}*x+({b})*y}},{{{e}}})}},{{=({{{c}*x+({d})*y}},{{{f}}})}})"),
            vec!["x", "y"],
        ),
        1 => (
            "m2.sys.3x3_unique",
            "sys_3x3_linear",
            format!(
                "system({{=({{x+y+z}},{{{e}}})}},{{=({{{a}*x-y+2*z}},{{{f}}})}},{{=({{2*x+({b})*y-z}},{{{c}}})}})"
            ),
            vec!["x", "y", "z"],
        ),
        2 => {
            let r = rng.range_i64(2, 6);
            (
                "m2.sys.general",
                "sys_circle_line",
                format!(
                    "system({{=({{x^2+y^2}},{{{}}})}},{{=({{x+y}},{{{r}}})}})",
                    r * r
                ),
                vec!["x", "y"],
            )
        }
        3 => (
            "m2.sys.general",
            "sys_product_sum",
            format!(
                "system({{=({{x*y}},{{{}}})}},{{=({{x+y}},{{{}}})}})",
                a.abs() * 2,
                a.abs() + 2
            ),
            vec!["x", "y"],
        ),
        slot if slot >= 6 => crate::gap_wave3_alg::t2_systems(rng, slot),
        slot => sys_ext(slot, a, b, c, d),
    };
    let mut item = make_case(2, "systems", sub, pat, idx, wrap(&body));
    item.system_vars = Some(vars.into_iter().map(str::to_owned).collect());
    item
}

fn sys_ext(
    slot: usize,
    a: i64,
    b: i64,
    c: i64,
    d: i64,
) -> (&'static str, &'static str, String, Vec<&'static str>) {
    if slot == 4 {
        (
            "m2.sys.general",
            "sys_parabola_line",
            format!(
                "system({{=({{y}},{{{}}})}},{{=({{y}},{{{}}})}})",
                fmt_quad(1, a, b, "x"),
                fmt_linear(c, d, "x")
            ),
            vec!["x", "y"],
        )
    } else {
        (
            "m2.sys.general",
            "sys_diff_squares_linear",
            format!(
                "system({{=({{x^2-y^2}},{{{}}})}},{{=({{x-y}},{{{}}})}})",
                a.abs() * (b.abs() + 2),
                a.abs()
            ),
            vec!["x", "y"],
        )
    }
}
