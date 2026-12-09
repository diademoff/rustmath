//! Wave 3 differential generator extensions for Tiers 3–4 (trig, calculus, ODEs, series, matrices, complex).

use crate::gap_gen::{GapRng, fmt_linear, frac};

/// Tier 3 Wave 3 trig equation patterns (`slot` 9..=12).
pub(crate) fn t3_trig(rng: &mut GapRng, slot: usize) -> (&'static str, String) {
    if slot >= 13 {
        return crate::gap_wave4_calc::t3_trig(rng, slot);
    }
    let a = rng.range_i64(2, 4);
    match slot {
        9 => ("trig_cos_eq_neg_cos", format!("cos({{{a}*x}})=-cos({{x}})")),
        10 => (
            "trig_shifted_sin_eq_cos",
            format!("sin({{{a}*x+frac({{\\pi}},{{6}})}})=cos({{x}})"),
        ),
        11 => ("trig_tan_quadratic", "tan({x})^2-2*tan({x})+1=0".to_owned()),
        _ => (
            "trig_auxiliary_angle",
            if rng.coin() {
                "sin({x})+cos({x})=1".to_owned()
            } else {
                "root2({3})*sin({x})+cos({x})=1".to_owned()
            },
        ),
    }
}

/// Tier 3 Wave 3 limit patterns (`slot` 10..=13).
pub(crate) fn t3_limits(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 14 {
        return crate::gap_wave4_calc::t3_limits(rng, slot);
    }
    let (a, b, c) = (
        rng.range_i64(1, 4),
        rng.range_i64(1, 5),
        rng.range_i64(1, 4),
    );
    match slot {
        10 => (
            "m3.lim.infinity",
            "lim_inf_sqrt_ratio",
            format!(
                "lim({{x}},{{\\infty}},{{{}}})",
                frac(
                    &format!("root2({{{}*x^2+{b}*x+1}})", a * a),
                    &format!("{c}*x+1")
                )
            ),
        ),
        11 => (
            "m3.lim.lhopital",
            "lim_one_to_inf_shifted_ratio",
            format!(
                "lim({{x}},{{\\infty}},{{({})^({c}*x)}})",
                frac(&format!("x+{a}"), &format!("x+{b}"))
            ),
        ),
        12 => (
            "m3.lim.algebraic",
            "lim_0_over_0_two_sqrts",
            format!(
                "lim({{x}},{{0}},{{{}}})",
                frac(
                    &format!("root2({{{}+x}})-{a}", a * a),
                    &format!("root2({{{}+x}})-{b}", b * b)
                )
            ),
        ),
        _ => (
            "m3.lim.lhopital",
            "lim_tan_minus_sin_over_x3",
            format!(
                "lim({{x}},{{0}},{{{}}})",
                frac(&format!("tan({{{a}*x}})-sin({{{a}*x}})"), "x^3")
            ),
        ),
    }
}

/// Tier 3 Wave 3 derivative patterns (`slot` 10..=13).
pub(crate) fn t3_deriv(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 14 {
        return crate::gap_wave4_calc::t3_deriv(rng, slot);
    }
    let (a, b) = (rng.range_i64(1, 4), rng.range_i64(2, 5));
    match slot {
        10 => (
            "m3.deriv.product_quotient",
            "deriv_trig_quotient",
            format!(
                "derivation_diff({{x}},{{{}}})",
                frac(&format!("sin({{{a}*x}})"), &format!("1+cos({{{a}*x}})"))
            ),
        ),
        11 => (
            "m3.deriv.chain",
            "deriv_nested_sqrt",
            format!("derivation_diff({{x}},{{root2({{1+root2({{x^2+{a}}})}})}})"),
        ),
        12 => (
            "m3.deriv.higher",
            "deriv_third_order_exp_cos",
            format!("nderivation_diff({{x}},{{3}},{{\\e^({a}*x)*cos({{{b}*x}})}})"),
        ),
        _ => (
            "m3.deriv.chain",
            "deriv_log_general_base",
            format!("derivation_diff({{x}},{{log({{x^2+{a}}},{{{b}}})}})"),
        ),
    }
}

/// Tier 3 Wave 3 integral patterns (`slot` 13..=17).
pub(crate) fn t3_integrals(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 18 {
        return crate::gap_wave4_calc::t3_integrals(rng, slot);
    }
    let (a, b) = (rng.range_i64(1, 4), rng.range_i64(1, 4));
    match slot {
        13 => (
            "m3.int.definite",
            "int_def_usub_sqrt",
            format!("integral_def({{0}},{{{a}}},{{x*root2({{x^2+{b}}})}},{{x}})"),
        ),
        14 => (
            "m3.int.improper",
            "int_improper_exp_decay",
            format!("integral_def({{0}},{{\\infty}},{{\\e^(-{a}*x)}},{{x}})"),
        ),
        15 => (
            "m3.int.improper",
            "int_improper_p_power",
            format!(
                "integral_def({{1}},{{\\infty}},{{{}}},{{x}})",
                frac("1", &format!("x^{}", a + 1))
            ),
        ),
        16 => (
            "m3.int.partial_frac",
            "int_partial_frac_repeated",
            format!(
                "integral({{{}}},{{x}})",
                frac(&fmt_linear(a, b, "x"), &format!("(x-{a})^2"))
            ),
        ),
        _ => (
            "m3.int.parts",
            "int_parts_x2_sin",
            format!("integral({{x^2*sin({{{a}*x}})}},{{x}})"),
        ),
    }
}

/// Tier 4 Wave 3 ODE patterns (`slot` 11..=14).
pub(crate) fn t4_ode(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 15 {
        return crate::gap_wave4_calc::t4_ode(rng, slot);
    }
    let (a, b) = (rng.range_i64(1, 3), rng.nonzero_i64(-3, 3));
    match slot {
        11 => (
            "m4.ode.second_homog",
            "ode_second_ivp_real",
            format!(
                "system({{=({{nderivation_diff({{x}},{{2}},{{y}})-{}*y}},{{0}})}},{{=({{function({{y}},{{0}})}},{{1}})}},{{=({{eval_expr({{y}},{{1}},{{0}})}},{{{b}}})}})",
                a * a
            ),
        ),
        12 => (
            "m4.ode.second_homog",
            "ode_second_ivp_osc",
            format!(
                "system({{=({{nderivation_diff({{x}},{{2}},{{y}})+{}*y}},{{0}})}},{{=({{function({{y}},{{0}})}},{{1}})}},{{=({{eval_expr({{y}},{{1}},{{0}})}},{{{b}}})}})",
                a * a
            ),
        ),
        13 => (
            "m4.ode.second_homog",
            "ode_second_forced_poly",
            format!(
                "nderivation_diff({{x}},{{2}},{{y}})+{}*derivation_diff({{x}},{{y}})+{}*y=x^2+({b})",
                a + 1,
                a
            ),
        ),
        _ => (
            "m4.ode.second_homog",
            "ode_second_resonant_cos",
            format!(
                "nderivation_diff({{x}},{{2}},{{y}})+{}*y=cos({{{a}*x}})",
                a * a
            ),
        ),
    }
}

/// Tier 4 Wave 3 series patterns (`slot` 6..=8).
pub(crate) fn t4_series(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 9 {
        return crate::gap_wave4_calc::t4_series(rng, slot);
    }
    let (n, a) = (rng.range_i64(4, 8), rng.range_i64(1, 4));
    match slot {
        6 => (
            "m4.series.converge",
            "series_alternating_geom",
            format!(
                "sigma_def({{k}},{{0}},{{\\infty}},{{(-{})^k}})",
                frac("1", &(a + 1).to_string())
            ),
        ),
        7 => (
            "m4.series.finite",
            "sum_finite_cubes",
            format!("sigma_def({{k}},{{1}},{{{n}}},{{k^3+{a}*k}})"),
        ),
        _ => (
            "m4.series.converge",
            "series_shifted_telescoping",
            format!(
                "sigma_def({{k}},{{1}},{{\\infty}},{{{}}})",
                frac("1", &format!("(k+{a})*(k+{})", a + 1))
            ),
        ),
    }
}

/// Tier 4 Wave 3 matrix patterns (`slot` 3..=5).
pub(crate) fn t4_matrices(
    rng: &mut GapRng,
    slot: usize,
) -> (&'static str, &'static str, String, Option<&'static str>) {
    if slot >= 6 {
        return crate::gap_wave4_calc::t4_matrices(rng, slot);
    }
    let (a, b, c) = (
        rng.nonzero_i64(-3, 3),
        rng.range_i64(-3, 3),
        rng.nonzero_i64(-3, 3),
    );
    let (d, e, f) = (
        rng.range_i64(-3, 3),
        rng.nonzero_i64(-3, 3),
        rng.range_i64(-3, 3),
    );
    match slot {
        3 => {
            let m = format!(
                "mat({{mat_row({{{a}}},{{{b}}},{{{c}}})}},{{mat_row({{{d}}},{{{e}}},{{{f}}})}},{{mat_row({{{c}}},{{{a}}},{{{e}}})}})"
            );
            (
                "m4.matrix.det",
                "matrix_det_3x3",
                format!("det({{{m}}})"),
                None,
            )
        }
        4 => {
            let m = format!(
                "mat({{mat_row({{1}},{{{b}}},{{{c}}})}},{{mat_row({{0}},{{1}},{{{d}}})}},{{mat_row({{0}},{{0}},{{{e}}})}})"
            );
            ("m4.matrix.inv", "matrix_inv_3x3", m, Some("matrix_inverse"))
        }
        _ => {
            let m1 = format!("mat({{mat_row({{{a}}},{{{b}}})}},{{mat_row({{{c}}},{{{e}}})}})");
            let m2 = format!("mat({{mat_row({{{d}}},{{{f}}})}},{{mat_row({{{b}}},{{{a}}})}})");
            (
                "m4.matrix.mul",
                "matrix_linear_comb_2x2",
                format!("{a}*{m1}+({c})*{m2}"),
                None,
            )
        }
    }
}

/// Tier 4 Wave 3 complex patterns (`slot` 5..=6).
pub(crate) fn t4_complex(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 7 {
        return crate::gap_wave4_calc::t4_complex(rng, slot);
    }
    let (a, b) = (rng.range_i64(1, 3), rng.range_i64(1, 3));
    match slot {
        5 => (
            "m4.complex.roots_quad",
            "complex_cubic_diff_cubes",
            format!("x^3-{}=0", a * a * a),
        ),
        _ => (
            "m4.complex.roots_quad",
            "complex_biquad_pos",
            format!("x^4+{}*x^2+{}=0", a * a + b * b, a * a * b * b),
        ),
    }
}
