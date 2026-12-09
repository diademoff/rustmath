//! Tier 4 (Advanced M4) differential generators: ODEs, series, matrices, complex.

use crate::gap_gen::{GapRng, GapTopicSpec, GeneratedGapCase, frac, make_case, wrap};

/// Tier 4 topic registry.
pub const TOPICS: &[GapTopicSpec] = &[
    GapTopicSpec {
        tier: 4,
        topic: "ode",
        build: build_ode,
    },
    GapTopicSpec {
        tier: 4,
        topic: "series",
        build: build_series,
    },
    GapTopicSpec {
        tier: 4,
        topic: "matrices",
        build: build_matrices,
    },
    GapTopicSpec {
        tier: 4,
        topic: "complex",
        build: build_complex,
    },
];

fn build_ode(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b) = (rng.range_i64(1, 4), rng.range_i64(1, 4));
    let (sub, pat, body) = match idx % 22 {
        0 => (
            "m4.ode.first_classes",
            "ode_separated_integral_1_over_y",
            ode_sep_int(a, b),
        ),
        1 => (
            "m4.ode.first_classes",
            "ode_separated_integral_implicit",
            if rng.coin() {
                format!("integral({{y}},{{y}})=integral({{sin({{{a}*x}})}},{{x}})")
            } else {
                format!("integral({{cos({{y}})}},{{y}})=integral({{{a}*x}},{{x}})")
            },
        ),
        2 => (
            "m4.ode.first_classes",
            "ode_first_separable",
            ode_sep_diff(rng, a),
        ),
        3 => (
            "m4.ode.first_classes",
            "ode_first_linear",
            ode_lin(rng, a, b),
        ),
        4 => (
            "m4.ode.first_classes",
            "ode_first_bernoulli",
            format!("derivation_diff({{x}},{{y}})+{a}*y={b}*x*y^2"),
        ),
        5 => (
            "m4.ode.first_classes",
            "ode_first_ivp",
            format!(
                "system({{=({{derivation_diff({{x}},{{y}})+{a}*y}},{{{b}}})}},{{=({{function({{y}},{{0}})}},{{1}})}})"
            ),
        ),
        6 => ("m4.ode.second_homog", "ode_second_homog", ode_second(a, b)),
        slot if slot >= 11 => crate::gap_wave3_calc::t4_ode(rng, slot),
        slot => ode_ext(slot, a, b),
    };
    make_case(4, "ode", sub, pat, idx, wrap(&body))
}

fn ode_ext(slot: usize, a: i64, b: i64) -> (&'static str, &'static str, String) {
    match slot {
        7 => (
            "m4.ode.second_homog",
            "ode_second_forced",
            format!("nderivation_diff({{x}},{{2}},{{y}})-y=\\e^({a}*x)"),
        ),
        8 => (
            "m4.ode.first_classes",
            "ode_first_linear_trig",
            format!("derivation_diff({{x}},{{y}})+{a}*y=sin({{{b}*x}})"),
        ),
        9 => (
            "m4.ode.first_classes",
            "ode_first_exact",
            format!("(2*x*y+{a})+(x^2+{b}*y)*derivation_diff({{x}},{{y}})=0"),
        ),
        _ => (
            "m4.ode.second_homog",
            "ode_second_forced_trig",
            format!("nderivation_diff({{x}},{{2}},{{y}})+{}*y=cos({{x}})", a + 2),
        ),
    }
}

fn ode_sep_int(a: i64, b: i64) -> String {
    let rhs = match a % 3 {
        0 => format!("x^2+\\e^({b}*x)"),
        1 => format!("{b}*x+cos({{x}})"),
        _ => format!("x^{b}+\\e^(x)"),
    };
    format!(
        "integral({{{}}},{{y}})=integral({{{rhs}}},{{x}})",
        frac("1", "y")
    )
}

fn ode_sep_diff(rng: &mut GapRng, a: i64) -> String {
    if rng.coin() {
        format!("derivation_diff({{x}},{{y}})=({a}*x^2+\\e^(x))*y")
    } else {
        format!(
            "derivation_diff({{x}},{{y}})={}",
            frac(&format!("{a}*x"), "y")
        )
    }
}

fn ode_lin(rng: &mut GapRng, a: i64, b: i64) -> String {
    if rng.coin() {
        format!("derivation_diff({{x}},{{y}})+{a}*y={b}*\\e^(x)")
    } else {
        format!("derivation_diff({{x}},{{y}})+{}*y=x", frac("1", "x"))
    }
}

fn ode_second(a: i64, b: i64) -> String {
    match a % 3 {
        0 => format!("nderivation_diff({{x}},{{2}},{{y}})-{}*y=0", b * b),
        1 => format!(
            "nderivation_diff({{x}},{{2}},{{y}})+{}*derivation_diff({{x}},{{y}})+{}*y=0",
            2 * b,
            b * b
        ),
        _ => format!("nderivation_diff({{x}},{{2}},{{y}})+{}*y=0", b * b),
    }
}

fn build_series(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (n, a) = (rng.range_i64(4, 10), rng.range_i64(1, 5));
    let (sub, pat, body) = match idx % 15 {
        0 => (
            "m4.series.finite",
            "sum_finite_poly",
            format!("sigma_def({{k}},{{1}},{{{n}}},{{k^2+{a}*k}})"),
        ),
        1 => (
            "m4.series.finite",
            "sum_finite_geom",
            format!("sigma_def({{k}},{{0}},{{{n}}},{{2^k}})"),
        ),
        2 => (
            "m4.series.finite",
            "sum_finite_telescoping",
            format!(
                "sigma_def({{k}},{{1}},{{{n}}},{{{}}})",
                frac("1", "k*(k+1)")
            ),
        ),
        3 => (
            "m4.series.converge",
            "series_p_test",
            format!(
                "sigma_def({{k}},{{1}},{{\\infty}},{{{}}})",
                frac("1", &format!("k^{}", a + 1))
            ),
        ),
        4 => (
            "m4.series.converge",
            "series_inf_geom",
            format!(
                "sigma_def({{k}},{{0}},{{\\infty}},{{({})^k}})",
                frac("1", &(a + 1).to_string())
            ),
        ),
        5 => (
            "m4.series.converge",
            "series_inf_telescoping",
            format!(
                "sigma_def({{k}},{{1}},{{\\infty}},{{{}}})",
                frac("1", "k*(k+1)")
            ),
        ),
        slot => crate::gap_wave3_calc::t4_series(rng, slot),
    };
    let mut item = make_case(4, "series", sub, pat, idx, wrap(&body));
    if pat == "comb_binomial_expand" {
        item.method = Some("binomial_expansion".to_owned());
    }
    item
}

fn build_matrices(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b) = (rng.nonzero_i64(-5, 5), rng.range_i64(-5, 5));
    let (c, d) = (rng.range_i64(-5, 5), rng.nonzero_i64(-5, 5));
    let m = format!("mat({{mat_row({{{a}}},{{{b}}})}},{{mat_row({{{c}}},{{{d}}})}})");
    match idx % 15 {
        0 => make_case(
            4,
            "matrices",
            "m4.matrix.det",
            "matrix_det_2x2",
            idx,
            wrap(&format!("det({{{m}}})")),
        ),
        1 => {
            let m2 = format!("mat({{mat_row({{{d}}},{{{a}}})}},{{mat_row({{{b}}},{{{c}}})}})");
            make_case(
                4,
                "matrices",
                "m4.matrix.mul",
                "matrix_mul_2x2",
                idx,
                wrap(&format!("{m}*{m2}")),
            )
        }
        2 => {
            let mut item = make_case(
                4,
                "matrices",
                "m4.matrix.inv",
                "matrix_inv_2x2",
                idx,
                wrap(&m),
            );
            item.method = Some("matrix_inverse".to_owned());
            item
        }
        slot => {
            let (sub, pat, body, method) = crate::gap_wave3_calc::t4_matrices(rng, slot);
            let mut item = make_case(4, "matrices", sub, pat, idx, wrap(&body));
            item.method = method.map(str::to_owned);
            item
        }
    }
}

fn build_complex(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b) = (rng.nonzero_i64(-6, 6), rng.nonzero_i64(-6, 6));
    let (c, d) = (rng.nonzero_i64(-6, 6), rng.nonzero_i64(-6, 6));
    let (sub, pat, body) = match idx % 13 {
        0 => (
            "m4.complex.muldiv",
            "complex_mul",
            format!("({a}+({b})*\\i)*({c}+({d})*\\i)"),
        ),
        1 => (
            "m4.complex.muldiv",
            "complex_div",
            frac(&format!("{a}+({b})*\\i"), &format!("{c}+({d})*\\i")),
        ),
        2 => {
            let (p, q) = (rng.range_i64(1, 5), rng.range_i64(1, 5));
            (
                "m4.complex.roots_quad",
                "complex_quad_roots",
                format!("x^2+{}*x+{}=0", 2 * p, p * p + q * q),
            )
        }
        3 => (
            "m4.complex.muldiv",
            "complex_pow",
            format!("({a}+({b})*\\i)^{}", rng.range_i64(2, 4)),
        ),
        4 => (
            "m4.complex.muldiv",
            "complex_abs",
            format!("abs({{{a}+({b})*\\i}})"),
        ),
        slot => crate::gap_wave3_calc::t4_complex(rng, slot),
    };
    let mut item = make_case(4, "complex", sub, pat, idx, wrap(&body));
    item.allow_complex = true;
    if pat == "complex_polar_form" {
        item.method = Some("complex_polar".to_owned());
    }
    item
}
