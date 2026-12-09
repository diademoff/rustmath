//! Wave 5 differential generator extensions for Tier 3 (trig inequalities, one-sided limits, gradients, Taylor, areas, iterated integrals, trig-sub).

use crate::gap_gen::{GapRng, frac};

/// Tier 3 Wave 5 trig patterns (`slot` 16..=18).
pub(crate) fn t3_trig(rng: &mut GapRng, slot: usize) -> (&'static str, String) {
    let k = rng.range_i64(1, 3);
    let op = *rng.pick(&[">", ">=", "<", "<="]).unwrap_or(&">");
    match slot {
        16 => (
            "trig_ineq_shifted",
            if rng.coin() {
                format!("sin({{{k}*x+frac({{\\pi}},{{6}})}}){op}frac({{1}},{{2}})")
            } else {
                format!("cos({{{k}*x-frac({{\\pi}},{{4}})}}){op}0")
            },
        ),
        17 => (
            "trig_ineq_tan",
            if rng.coin() {
                format!("tan({{{k}*x}}){op}1")
            } else {
                format!("tan({{x}}){op}0")
            },
        ),
        _ => (
            "trig_cot_eq_cot",
            if rng.coin() {
                format!("cot({{{}*x}})=cot({{x}})", rng.range_i64(2, 4))
            } else {
                "2*sin({x})*cos({x})=frac({1},{2})".to_owned()
            },
        ),
    }
}

/// Tier 3 Wave 5 limit patterns (`slot` 17..=19).
pub(crate) fn t3_limits(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    let (a, b) = (rng.range_i64(1, 4), rng.range_i64(1, 4));
    match slot {
        17 => {
            let dir = if rng.coin() { "lim_left" } else { "lim_right" };
            let sign = if rng.coin() { b } else { -b };
            (
                "m3.limit.inf_pole",
                "lim_one_sided_pole",
                format!(
                    "{dir}({{x}},{{{a}}},{{{}}})",
                    frac(&sign.to_string(), &format!("x-{a}"))
                ),
            )
        }
        18 => {
            if rng.coin() {
                (
                    "m3.limit.inf_pole",
                    "lim_right_shifted_ln",
                    format!("lim_right({{x}},{{{a}}},{{ln({{x-{a}}})}})"),
                )
            } else {
                (
                    "m3.limit.inf_pole",
                    "lim_one_sided_sq_pole",
                    format!(
                        "lim_left({{x}},{{{a}}},{{{}}})",
                        frac(&(-b).to_string(), &format!("(x-{a})^2"))
                    ),
                )
            }
        }
        _ => {
            let b_eff = if b == a { b + 1 } else { b };
            (
                "m3.limit.taylor_adv",
                "lim_zero_cos_minus_cos",
                format!(
                    "lim({{x}},{{0}},{{{}}})",
                    frac(&format!("cos({{{a}*x}})-cos({{{b_eff}*x}})"), "x^2")
                ),
            )
        }
    }
}

/// Tier 3 Wave 5 derivative, gradient, and Taylor patterns (`slot` 17..=19).
pub(crate) fn t3_deriv(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    let (a, b, c) = (
        rng.range_i64(1, 4),
        rng.nonzero_i64(-4, 4),
        rng.range_i64(1, 4),
    );
    match slot {
        17 => {
            if rng.coin() {
                (
                    "m3.deriv.gradient_2d",
                    "deriv_gradient_2d",
                    format!("grad({{{a}*x^2+({b})*x*y+{c}*y^2}},{{x}},{{y}})"),
                )
            } else {
                (
                    "m3.deriv.gradient_3d",
                    "deriv_gradient_3d",
                    format!("grad({{{a}*x*y*z+{c}*x^2-y*z}},{{x}},{{y}},{{z}})"),
                )
            }
        }
        18 => match rng.range_i64(0, 2) {
            0 => (
                "m3.taylor.maclaurin_exp_trig",
                "maclaurin_sin_scaled",
                format!("maclaurin({{sin({{{a}*x}})}},{{x}},{{5}})"),
            ),
            1 => (
                "m3.taylor.maclaurin_log_invtrig",
                "maclaurin_ln_shifted",
                format!("maclaurin({{ln({{1+{a}*x}})}},{{x}},{{4}})"),
            ),
            _ => (
                "m3.taylor.compositions_and_products",
                "maclaurin_exp_cos_prod",
                format!("maclaurin({{\\e^({a}*x)*cos({{x}})}},{{x}},{{3}})"),
            ),
        },
        _ => {
            if rng.coin() {
                (
                    "m3.taylor.shifted_finite_point",
                    "taylor_cos_at_1",
                    format!("taylor({{cos({{{a}*x}})}},{{x}},{{1}},{{2}})"),
                )
            } else {
                (
                    "m3.taylor.shifted_finite_point",
                    "taylor_exp_at_1",
                    format!("taylor({{\\e^({a}*x)}},{{x}},{{1}},{{3}})"),
                )
            }
        }
    }
}

/// Tier 3 Wave 5 area, iterated, and advanced trig-sub integral patterns (`slot` 21..=25).
pub(crate) fn t3_integrals(rng: &mut GapRng, slot: usize) -> (&'static str, &'static str, String) {
    let (a, b, c) = (
        rng.range_i64(1, 3),
        rng.range_i64(1, 3),
        rng.range_i64(1, 3),
    );
    match slot {
        21 => t3_int_area(rng, a),
        22 => (
            "m3.int.double",
            "int_double_iterated",
            format!(
                "integral_def({{0}},{{{a}}},{{integral_def({{0}},{{{b}}},{{x^2+{c}*x*y+y}},{{y}})}},{{x}})"
            ),
        ),
        23 => (
            "m3.int.iterated_triple",
            "int_triple_iterated",
            format!(
                "integral_def({{0}},{{{a}}},{{integral_def({{0}},{{{b}}},{{integral_def({{0}},{{{c}}},{{x*y*z+1}},{{x}})}},{{y}})}},{{z}})"
            ),
        ),
        24 => t3_int_trig_sub(rng, a, b),
        _ => (
            "m3.int.trig_sub_sec",
            "int_trig_sub_sec",
            format!("integral({{root2({{x^2-{}}})}},{{x}})", (a + 1) * (a + 1)),
        ),
    }
}

fn t3_int_area(rng: &mut GapRng, a: i64) -> (&'static str, &'static str, String) {
    if rng.coin() {
        (
            "m3.area.poly",
            "int_area_poly_or_trig",
            format!(
                "integral_def({{-{}}},{{{}}},{{x^2-{}}},{{x}})",
                a + 1,
                a + 1,
                a * a
            ),
        )
    } else {
        (
            "m3.area.trig",
            "int_area_poly_or_trig",
            format!("integral_def({{0}},{{2*\\pi}},{{sin({{{a}*x}})}},{{x}})"),
        )
    }
}

fn t3_int_trig_sub(rng: &mut GapRng, a: i64, b: i64) -> (&'static str, &'static str, String) {
    let r2 = (a + 1) * (a + 1);
    if rng.coin() {
        (
            "m3.int.trig_sub_shifted",
            "int_trig_sub_shifted",
            format!("integral({{root2({{{r2}-(x-{b})^2}})}},{{x}})"),
        )
    } else {
        (
            "m3.int.trig_sub_three_halves",
            "int_trig_sub_three_halves",
            format!(
                "integral({{{}}},{{x}})",
                frac("1", &format!("({r2}-x^2)^frac({{3}},{{2}})"))
            ),
        )
    }
}
