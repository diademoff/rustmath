//! Wave 5 differential generator extensions for Tier 4 (ODE systems, higher-order ODEs, combinatorics, subspaces, vectors, conics, complex polar).

use crate::gap_gen::{GapRng, frac};

/// Tier 4 Wave 5 ODE patterns (`slot` 18..=21).
pub(crate) fn t4_ode(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    let (a, b) = (rng.range_i64(1, 3), rng.range_i64(1, 3));
    match slot {
        18 => ode_cauchy_euler(rng, a, b),
        19 => ode_fourth_order(rng),
        20 => (
            "m4.ode.variation_of_parameters",
            "ode_variation_of_params",
            if rng.coin() {
                format!(
                    "nderivation_diff({{x}},{{2}},{{y}})+{}*y=sec({{{a}*x}})",
                    a * a
                )
            } else {
                "nderivation_diff({x},{2},{y})+y=tan({x})".to_owned()
            },
        ),
        _ => ode_system_2x2(rng, a, b),
    }
}

fn ode_cauchy_euler(rng: &mut GapRng, a: i64, b: i64) -> (&'static str, &'static str, String) {
    if rng.coin() {
        (
            "m4.ode.cauchy_euler_repeated",
            "ode_cauchy_euler_repeated",
            format!(
                "x^2*nderivation_diff({{x}},{{2}},{{y}})+({})*x*derivation_diff({{x}},{{y}})+({})*y=0",
                1 - 2 * a,
                a * a
            ),
        )
    } else {
        (
            "m4.ode.cauchy_euler_complex",
            "ode_cauchy_euler_complex",
            format!(
                "x^2*nderivation_diff({{x}},{{2}},{{y}})+({})*x*derivation_diff({{x}},{{y}})+({})*y=0",
                1 - 2 * a,
                a * a + b * b
            ),
        )
    }
}

fn ode_fourth_order(rng: &mut GapRng) -> (&'static str, &'static str, String) {
    let (r1, r2, r3, r4) = (1, 2, rng.range_i64(3, 4), -rng.range_i64(1, 2));
    let s1 = -(r1 + r2 + r3 + r4);
    let s2 = r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4;
    let s3 = -(r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4);
    let s4 = r1 * r2 * r3 * r4;
    (
        "m4.ode.higher_order_4th",
        "ode_fourth_order_const",
        format!(
            "nderivation_diff({{x}},{{4}},{{y}})+({s1})*nderivation_diff({{x}},{{3}},{{y}})+({s2})*nderivation_diff({{x}},{{2}},{{y}})+({s3})*derivation_diff({{x}},{{y}})+({s4})*y=0"
        ),
    )
}

fn ode_system_2x2(rng: &mut GapRng, a: i64, b: i64) -> (&'static str, &'static str, String) {
    let c = a + b;
    match rng.range_i64(0, 2) {
        0 => (
            "m4.ode.system_2x2_real",
            "ode_system_2x2_real",
            format!(
                "system({{=({{derivation_diff({{t}},{{x}})}},{{{a}*x+y}})}},{{=({{derivation_diff({{t}},{{y}})}},{{{c}*y}})}})"
            ),
        ),
        1 => (
            "m4.ode.system_2x2_complex_repeated",
            "ode_system_2x2_osc",
            format!(
                "system({{=({{derivation_diff({{t}},{{x}})}},{{{a}*y}})}},{{=({{derivation_diff({{t}},{{y}})}},{{-{a}*x}})}})"
            ),
        ),
        _ => (
            "m4.ode.system_2x2_ivp",
            "ode_system_2x2_ivp",
            format!(
                "system({{=({{derivation_diff({{t}},{{x}})}},{{{a}*x+y}})}},{{=({{derivation_diff({{t}},{{y}})}},{{{c}*y}})}},{{=({{function({{x}},{{0}})}},{{1}})}},{{=({{function({{y}},{{0}})}},{{{b}}})}})"
            ),
        ),
    }
}

/// Tier 4 Wave 5 combinatorics & comparison/root series patterns (`slot` 12..=14).
pub(crate) fn t4_series(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    let (n, k, a) = (
        rng.range_i64(5, 10),
        rng.range_i64(2, 4),
        rng.range_i64(1, 4),
    );
    match slot {
        12 => match rng.range_i64(0, 2) {
            0 => (
                "m4.comb.choose_perm",
                "comb_choose",
                format!("choose({{{n}}},{{{k}}})"),
            ),
            1 => (
                "m4.comb.choose_perm",
                "comb_perm",
                format!("permutation({{{n}}},{{{k}}})"),
            ),
            _ => (
                "m4.comb.factorial",
                "comb_factorial",
                format!("factorial({{{}}})", rng.range_i64(3, 8)),
            ),
        },
        13 => (
            "m4.comb.binomial",
            "comb_binomial_expand",
            format!(
                "({a}*x+({}))^{}",
                rng.nonzero_i64(-3, 3),
                rng.range_i64(3, 5)
            ),
        ),
        _ => {
            if rng.coin() {
                (
                    "m4.series.converge",
                    "series_limit_comparison",
                    format!(
                        "sigma_def({{k}},{{1}},{{\\infty}},{{{}}})",
                        frac(&format!("k^2+{a}"), &format!("k^4+{}", a + 1))
                    ),
                )
            } else {
                (
                    "m4.series.converge",
                    "series_root_test",
                    format!(
                        "sigma_def({{k}},{{1}},{{\\infty}},{{({})^k}})",
                        frac("k", &format!("{}*k+1", a + 1))
                    ),
                )
            }
        }
    }
}

/// Tier 4 Wave 5 matrix, subspace, vector, and conic patterns (`slot` 9..=14).
pub(crate) fn t4_matrices(
    rng: &mut GapRng,
    slot: usize,
) -> (&'static str, &'static str, String, Option<&'static str>) {
    let (a, b, c) = (
        rng.nonzero_i64(-3, 3),
        rng.nonzero_i64(-3, 3),
        rng.nonzero_i64(-3, 3),
    );
    match slot {
        9 => mat_rank(rng, a, b, c),
        10 => {
            let m = format!(
                "mat({{mat_row({{1}},{{{a}}},{{{b}}})}},{{mat_row({{{c}}},{{{}}},{{{}}})}},{{mat_row({{0}},{{1}},{{{}}})}})",
                a * c + 1,
                b * c + 2,
                a.abs() + 2
            );
            (
                "m4.linalg.lu_3x3_pivot",
                "matrix_lu_3x3",
                format!("lu({{{m}}})"),
                None,
            )
        }
        11 => {
            let m = format!(
                "mat({{mat_row({{{a}}},{{0}},{{{b}}})}},{{mat_row({{0}},{{{c}}},{{1}})}},{{mat_row({{0}},{{0}},{{{a}}})}})"
            );
            (
                "m4.linalg.qr_3x3",
                "matrix_qr_3x3",
                format!("qr({{{m}}})"),
                None,
            )
        }
        12 => mat_subspace(rng, a, b),
        13 => vec_ops(rng, a, b, c),
        _ => conic_case(rng, a),
    }
}

fn mat_rank(
    rng: &mut GapRng,
    a: i64,
    b: i64,
    c: i64,
) -> (&'static str, &'static str, String, Option<&'static str>) {
    let m = if rng.coin() {
        format!(
            "mat({{mat_row({{{a}}},{{{b}}})}},{{mat_row({{{}}},{{{}}})}})",
            2 * a,
            2 * b
        )
    } else {
        format!(
            "mat({{mat_row({{{a}}},{{{b}}},{{1}})}},{{mat_row({{0}},{{{c}}},{{2}})}},{{mat_row({{0}},{{0}},{{{a}}})}})"
        )
    };
    (
        "m4.matrix.rank",
        "matrix_rank_2x2_3x3",
        m,
        Some("matrix_rank"),
    )
}

fn mat_subspace(
    rng: &mut GapRng,
    a: i64,
    b: i64,
) -> (&'static str, &'static str, String, Option<&'static str>) {
    let m = format!(
        "mat({{mat_row({{{a}}},{{{b}}},{{{}}})}},{{mat_row({{{}}},{{{}}},{{{}}})}})",
        a + b,
        2 * a,
        2 * b,
        2 * (a + b)
    );
    if rng.coin() {
        (
            "m4.linalg.nullspace_deficient",
            "matrix_nullspace",
            format!("nullspace({{{m}}})"),
            None,
        )
    } else {
        (
            "m4.linalg.colspace_basis",
            "matrix_colspace",
            format!("colspace({{{m}}})"),
            None,
        )
    }
}

fn vec_ops(
    rng: &mut GapRng,
    a: i64,
    b: i64,
    c: i64,
) -> (&'static str, &'static str, String, Option<&'static str>) {
    let (d, e, f) = (
        rng.nonzero_i64(-4, 4),
        rng.nonzero_i64(-4, 4),
        rng.nonzero_i64(-4, 4),
    );
    match rng.range_i64(0, 2) {
        0 => (
            "m4.vector.dot",
            "vector_dot_2d",
            format!("mat({{mat_row({{{a}}},{{{b}}})}})*mat({{mat_row({{{d}}},{{{e}}})}})"),
            Some("vector_ops"),
        ),
        1 => (
            "m4.vector.cross_norm",
            "vector_cross_3d",
            format!(
                "mat({{mat_row({{{a}}},{{{b}}},{{{c}}})}})*mat({{mat_row({{{d}}},{{{e}}},{{{f}}})}})"
            ),
            Some("vector_ops"),
        ),
        _ => (
            "m4.vector.cross_norm",
            "vector_norm_3d",
            format!("abs({{mat({{mat_row({{{a}}},{{{b}}},{{{c}}})}})}})"),
            Some("vector_ops"),
        ),
    }
}

fn conic_case(
    rng: &mut GapRng,
    a: i64,
) -> (&'static str, &'static str, String, Option<&'static str>) {
    let (h, k, r) = (
        rng.range_i64(-3, 3),
        rng.range_i64(-3, 3),
        rng.range_i64(2, 5),
    );
    match rng.range_i64(0, 2) {
        0 => (
            "m4.conic.central",
            "conic_circle_shifted",
            format!(
                "x^2+y^2+({})*x+({})*y+({})=0",
                -2 * h,
                -2 * k,
                h * h + k * k - r * r
            ),
            Some("conic_classify"),
        ),
        1 => (
            "m4.conic.central",
            "conic_ellipse_axis",
            format!(
                "{}*x^2+{}*y^2-{}=0",
                a.abs(),
                a.abs() + 1,
                a.abs() * (a.abs() + 1)
            ),
            Some("conic_classify"),
        ),
        _ => (
            "m4.conic.parhyp",
            "conic_parabola",
            format!("y^2-{}*x=0", 4 * r),
            Some("conic_classify"),
        ),
    }
}

/// Tier 4 Wave 5 complex patterns (`slot` 10..=12).
pub(crate) fn t4_complex(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    let (a, b) = (rng.range_i64(1, 5), rng.nonzero_i64(-5, 5));
    let (c, d) = (rng.nonzero_i64(-4, 4), rng.nonzero_i64(-4, 4));
    match slot {
        10 => {
            let body = match rng.range_i64(0, 2) {
                0 => format!("{a}+{a}*\\i"),
                1 => format!("-{a}+{a}*\\i"),
                _ => format!("{a}+{a}*root2({{3}})*\\i"),
            };
            ("m4.complex.polar", "complex_polar_form", body)
        }
        11 => {
            let prod = format!("({a}+({b})*\\i)*({c}+({d})*\\i)");
            match rng.range_i64(0, 2) {
                0 => (
                    "m4.complex.addsub",
                    "complex_re",
                    format!("real({{{prod}}})"),
                ),
                1 => (
                    "m4.complex.addsub",
                    "complex_im",
                    format!("imag({{{prod}}})"),
                ),
                _ => (
                    "m4.complex.addsub",
                    "complex_conj",
                    format!("conj({{{prod}}})"),
                ),
            }
        }
        _ => (
            "m4.complex.roots_quad",
            "complex_cubic_factor_x",
            format!("x^3+{}*x^2+{}*x=0", 2 * a, a * a + c.abs() * c.abs()),
        ),
    }
}
