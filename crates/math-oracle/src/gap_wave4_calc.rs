//! Wave 4 differential generator extensions for Tiers 3–4 (trig, calculus, ODEs, series, linalg, complex).

use crate::gap_gen::{GapRng, frac};

/// Tier 3 Wave 4 trig patterns (`slot` 13..=15).
pub(crate) fn t3_trig(rng: &mut GapRng, slot: usize) -> (&'static str, String) {
    if slot >= 16 {
        return crate::gap_wave5_calc::t3_trig(rng, slot);
    }
    let k = rng.range_i64(1, 3);
    let op = *rng.pick(&[">", ">=", "<", "<="]).unwrap_or(&">");
    match slot {
        13 => (
            "trig_ineq_basic",
            if rng.coin() {
                format!("sin({{{k}*x}}){op}frac({{1}},{{2}})")
            } else {
                format!("cos({{{k}*x}}){op}frac({{1}},{{2}})")
            },
        ),
        14 => (
            "trig_double_cos_quad",
            if rng.coin() {
                "cos({2*x})+sin({x})=0".to_owned()
            } else {
                "cos({2*x})-cos({x})=0".to_owned()
            },
        ),
        _ => (
            "trig_tan_eq_tan",
            format!("tan({{{}*x}})=tan({{x}})", rng.range_i64(2, 4)),
        ),
    }
}

/// Tier 3 Wave 4 limit patterns (`slot` 14..=16).
pub(crate) fn t3_limits(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 17 {
        return crate::gap_wave5_calc::t3_limits(rng, slot);
    }
    let (a, b) = (rng.range_i64(2, 5), rng.range_i64(1, 4));
    match slot {
        14 => (
            "m3.lim.lhopital",
            "lim_zero_ax_minus_1",
            format!(
                "lim({{x}},{{0}},{{{}}})",
                frac(&format!("{a}^x-1"), &format!("{b}*x"))
            ),
        ),
        15 => (
            "m3.lim.taylor",
            "lim_zero_sin_minus_x_over_x3",
            format!(
                "lim({{x}},{{0}},{{{}}})",
                frac(&format!("sin({{{b}*x}})-{b}*x"), "x^3")
            ),
        ),
        _ => (
            "m3.lim.infinity",
            "lim_inf_x_sqrt_diff",
            format!("lim({{x}},{{\\infty}},{{x*(root2({{x^2+{a}}})-x)}})"),
        ),
    }
}

/// Tier 3 Wave 4 derivative patterns (`slot` 14..=16).
pub(crate) fn t3_deriv(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 17 {
        return crate::gap_wave5_calc::t3_deriv(rng, slot);
    }
    let (a, b) = (rng.range_i64(1, 4), rng.range_i64(2, 5));
    match slot {
        14 => (
            "m3.deriv.logarithmic_power",
            "deriv_shifted_x_pow_x",
            format!("derivation_diff({{x}},{{(x+{a})^({b}*x)}})"),
        ),
        15 => (
            "m3.deriv.implicit_conic",
            "deriv_implicit_ellipse",
            format!("derivation_diff({{x}},{{{a}*x^2+{b}*y^2={}}})", a * b + 1),
        ),
        _ => (
            "m3.deriv.inv_hyp",
            "deriv_base_a_times_asinh",
            format!("derivation_diff({{x}},{{{b}^x*asinh({{{a}*x}})}})"),
        ),
    }
}

/// Tier 3 Wave 4 integral patterns (`slot` 18..=20).
pub(crate) fn t3_integrals(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 21 {
        return crate::gap_wave5_calc::t3_integrals(rng, slot);
    }
    let (a, b) = (rng.range_i64(1, 4), rng.range_i64(1, 4));
    match slot {
        18 => (
            "m3.int.trig_sub_sin",
            "int_trig_sub_sqrt_a2_x2",
            if rng.coin() {
                format!("integral({{root2({{{}-x^2}})}},{{x}})", a * a)
            } else {
                format!("integral({{root2({{x^2+{}}})}},{{x}})", a * a)
            },
        ),
        19 => (
            "m3.int.weierstrass_half_angle",
            "int_weierstrass_or_rootsub",
            if rng.coin() {
                format!(
                    "integral({{{}}},{{x}})",
                    frac("1", &format!("{}+cos({{x}})", a + 1))
                )
            } else {
                format!(
                    "integral({{{}}},{{x}})",
                    frac("1", &format!("{a}+root2({{x}})"))
                )
            },
        ),
        _ => (
            "m3.int.improper_half_line",
            "int_improper_shifted_atan",
            format!(
                "integral_def({{0}},{{\\infty}},{{{}}},{{x}})",
                frac("1", &format!("x^2+{}*x+{}", 2 * a, a * a + b * b))
            ),
        ),
    }
}

/// Tier 4 Wave 4 ODE and Laplace patterns (`slot` 15..=17).
pub(crate) fn t4_ode(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 18 {
        return crate::gap_wave5_m4::t4_ode(rng, slot);
    }
    let (a, b) = (rng.range_i64(1, 4), rng.range_i64(1, 4));
    match slot {
        15 => {
            let (r1, r2) = (a, a + b);
            (
                "m4.ode.cauchy_euler_real",
                "ode_cauchy_euler_real",
                format!(
                    "x^2*nderivation_diff({{x}},{{2}},{{y}})+({})*x*derivation_diff({{x}},{{y}})+({})*y=0",
                    1 - r1 - r2,
                    r1 * r2
                ),
            )
        }
        16 => {
            let (r1, r2, r3) = (1, rng.range_i64(2, 3), rng.range_i64(3, 4));
            let s1 = -(r1 + r2 + r3);
            let s2 = r1 * r2 + r2 * r3 + r1 * r3;
            let s3 = -(r1 * r2 * r3);
            (
                "m4.ode.higher_order_3rd",
                "ode_third_order_const",
                format!(
                    "nderivation_diff({{x}},{{3}},{{y}})+({s1})*nderivation_diff({{x}},{{2}},{{y}})+({s2})*derivation_diff({{x}},{{y}})+({s3})*y=0"
                ),
            )
        }
        _ => {
            let c = a + b;
            if rng.coin() {
                (
                    "m4.laplace.direct_shift_rules",
                    "laplace_exp_sin",
                    format!("laplace({{\\e^({a}*t)*sin({{{b}*t}})}},{{t}},{{s}})"),
                )
            } else {
                (
                    "m4.laplace.inverse_partial_frac",
                    "ilaplace_partial_frac",
                    format!(
                        "ilaplace({{{}}},{{s}},{{t}})",
                        frac(&format!("s+{c}"), &format!("(s+{a})*(s+{})", a + b))
                    ),
                )
            }
        }
    }
}

/// Tier 4 Wave 4 series patterns (`slot` 9..=11).
pub(crate) fn t4_series(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 12 {
        return crate::gap_wave5_m4::t4_series(rng, slot);
    }
    let (a, b) = (rng.range_i64(1, 4), rng.range_i64(2, 5));
    match slot {
        9 => (
            "m4.series.converge",
            "series_alternating_p",
            format!(
                "sigma_def({{k}},{{1}},{{\\infty}},{{{}}})",
                frac("(-1)^k", &format!("k^{a}"))
            ),
        ),
        10 => (
            "m4.series.converge",
            "series_ratio_factorial",
            format!(
                "sigma_def({{k}},{{1}},{{\\infty}},{{{}}})",
                frac(&format!("{a}^k"), "factorial({k})")
            ),
        ),
        _ => (
            "m4.series.radius",
            "series_power_radius",
            format!(
                "sigma_def({{n}},{{0}},{{\\infty}},{{{}}})",
                frac(&format!("(x-{a})^n"), &format!("{b}^n"))
            ),
        ),
    }
}

/// Tier 4 Wave 4 matrix patterns (`slot` 6..=8).
pub(crate) fn t4_matrices(
    rng: &mut GapRng,
    slot: usize,
) -> (&'static str, &'static str, String, Option<&'static str>) {
    if slot >= 9 {
        return crate::gap_wave5_m4::t4_matrices(rng, slot);
    }
    let (a, b) = (rng.nonzero_i64(-4, 4), rng.nonzero_i64(-4, 4));
    let c = rng.nonzero_i64(-3, 3);
    match slot {
        6 => {
            // Upper-triangular 2x2 has exact integer eigenvalues `a` and `b`.
            let m = format!("mat({{mat_row({{{a}}},{{{c}}})}},{{mat_row({{0}},{{{b}}})}})");
            (
                "m4.matrix.eigen",
                "matrix_eigen_2x2",
                m,
                Some("matrix_eigen"),
            )
        }
        7 => {
            let d = rng.range_i64(-3, 3);
            let m = format!(
                "mat({{mat_row({{{a}}},{{{c}}})}},{{mat_row({{{d}}},{{{}}})}})",
                if a * b == c * d { b + 1 } else { b }
            );
            (
                "m4.linalg.lu_2x2",
                "matrix_lu_2x2",
                format!("lu({{{m}}})"),
                None,
            )
        }
        _ => {
            let m = format!("mat({{mat_row({{{a}}},{{0}})}},{{mat_row({{{c}}},{{{b}}})}})");
            (
                "m4.linalg.qr_2x2",
                "matrix_qr_2x2",
                format!("qr({{{m}}})"),
                None,
            )
        }
    }
}

/// Tier 4 Wave 4 complex patterns (`slot` 7..=9).
pub(crate) fn t4_complex(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    if slot >= 10 {
        return crate::gap_wave5_m4::t4_complex(rng, slot);
    }
    let (a, b) = (rng.nonzero_i64(-4, 4), rng.nonzero_i64(-4, 4));
    let (c, d) = (rng.nonzero_i64(-3, 3), rng.nonzero_i64(-3, 3));
    match slot {
        7 => (
            "m4.complex.muldiv",
            "complex_pow_five",
            format!("({a}+({b})*\\i)^5"),
        ),
        8 => (
            "m4.complex.muldiv",
            "complex_prod_over_complex",
            frac(
                &format!("({a}+({b})*\\i)*({c}+({d})*\\i)"),
                &format!("{}+({})*\\i", a.abs() + 1, c),
            ),
        ),
        _ => {
            let p = rng.range_i64(1, 3);
            (
                "m4.complex.roots_quad",
                "complex_cubic_sum_cubes",
                format!("x^3+{}=0", p * p * p),
            )
        }
    }
}
