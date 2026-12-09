//! Tier 3 (Trigonometry & Calculus) differential generators: trig, limits, derivatives, integrals.

use crate::gap_gen::{
    GapRng, GapTopicSpec, GeneratedGapCase, fmt_linear, fmt_quad, frac, make_case, wrap,
};

/// Tier 3 topic registry.
pub const TOPICS: &[GapTopicSpec] = &[
    GapTopicSpec {
        tier: 3,
        topic: "trig",
        build: build_trig,
    },
    GapTopicSpec {
        tier: 3,
        topic: "limits",
        build: build_limits,
    },
    GapTopicSpec {
        tier: 3,
        topic: "deriv",
        build: build_deriv,
    },
    GapTopicSpec {
        tier: 3,
        topic: "integrals",
        build: build_integrals,
    },
];

fn build_trig(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let k = rng.range_i64(1, 4);
    let rhs = *rng
        .pick(&["0", "frac({1},{2})", "-frac({1},{2})", "1", "-1"])
        .unwrap_or(&"0");
    let (pat, body) = match idx % 19 {
        0 => ("trig_sin_basic", format!("sin({{{k}*x}})={rhs}")),
        1 => (
            "trig_cos_shifted",
            format!("cos({{{k}*x+frac({{\\pi}},{{6}})}})={rhs}"),
        ),
        2 => (
            "trig_quad_in_sin",
            if k % 2 == 0 {
                "2*cos({x})^2+cos({x})-1=0".to_owned()
            } else {
                "2*sin({x})^2-sin({x})-1=0".to_owned()
            },
        ),
        3 => (
            "trig_homogeneous_linear",
            format!(
                "{}*sin({{x}})+{}*cos({{x}})=0",
                rng.range_i64(1, 3),
                rng.range_i64(1, 3)
            ),
        ),
        4 => (
            "trig_double_angle_eq",
            if rng.coin() {
                "cos({2*x})=sin({x})".to_owned()
            } else {
                "sin({2*x})=cos({x})".to_owned()
            },
        ),
        5 => ("trig_tan_linear", format!("tan({{{k}*x}})=1")),
        6 => (
            "trig_homogeneous_deg2",
            "sin({x})^2-3*sin({x})*cos({x})+2*cos({x})^2=0".to_owned(),
        ),
        7 => (
            "trig_equal_funcs",
            format!("sin({{{}*x}})=sin({{x}})", rng.range_i64(2, 4)),
        ),
        8 => ("trig_sin_eq_cos", format!("sin({{{k}*x}})=cos({{x}})")),
        slot => crate::gap_wave3_calc::t3_trig(rng, slot),
    };
    make_case(3, "trig", "m3.trig.equations", pat, idx, wrap(&body))
}

fn build_limits(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b, c) = (
        rng.range_i64(1, 5),
        rng.range_i64(1, 5),
        rng.nonzero_i64(-5, 5),
    );
    let (sub, pat, body) = match idx % 20 {
        0 => (
            "m3.lim.algebraic",
            "lim_0_over_0_poly",
            format!(
                "lim({{x}},{{{a}}},{{{}}})",
                frac(&format!("x^2-{}", a * a), &format!("x-{a}"))
            ),
        ),
        1 => {
            let pt = a * a;
            (
                "m3.lim.algebraic",
                "lim_0_over_0_sqrt",
                format!(
                    "lim({{x}},{{{pt}}},{{{}}})",
                    frac(&format!("root2({{x}})-{a}"), &format!("x-{pt}"))
                ),
            )
        }
        2 => ("m3.lim.trig", "lim_trig_0_over_0", lim_trig(rng, a, b)),
        3 => (
            "m3.lim.infinity",
            "lim_inf_rational",
            format!(
                "lim({{x}},{{\\infty}},{{{}}})",
                frac(&fmt_quad(a, b, c, "x"), &fmt_quad(b, -a, 1, "x"))
            ),
        ),
        4 => (
            "m3.lim.lhopital",
            "lim_one_to_inf_euler",
            format!(
                "lim({{x}},{{\\infty}},{{(1+{})^({b}*x)}})",
                frac(&a.to_string(), "x")
            ),
        ),
        5 => (
            "m3.lim.lhopital",
            "lim_exp_log_0_over_0",
            lim_exp_log(rng, a, b),
        ),
        slot if slot >= 10 => crate::gap_wave3_calc::t3_limits(rng, slot),
        slot => limits_ext(slot, a, b),
    };
    make_case(3, "limits", sub, pat, idx, wrap(&body))
}

fn limits_ext(slot: usize, a: i64, b: i64) -> (&'static str, &'static str, String) {
    match slot {
        6 => (
            "m3.lim.infinity",
            "lim_inf_minus_inf_sqrt",
            format!("lim({{x}},{{\\infty}},{{root2({{x^2+{a}*x}})-x}})"),
        ),
        7 => (
            "m3.lim.infinity",
            "lim_neg_inf_sqrt_plus_x",
            format!("lim({{x}},{{-\\infty}},{{root2({{x^2+{a}*x}})+x}})"),
        ),
        8 => (
            "m3.lim.infinity",
            "lim_inf_two_sqrts",
            format!("lim({{x}},{{\\infty}},{{root2({{x^2+{a}*x}})-root2({{x^2+{b}*x}})}})"),
        ),
        _ => (
            "m3.lim.trig",
            "lim_tan_over_x",
            format!(
                "lim({{x}},{{0}},{{{}}})",
                frac(&format!("tan({{{a}*x}})"), &format!("{b}*x"))
            ),
        ),
    }
}

fn lim_trig(rng: &mut GapRng, a: i64, b: i64) -> String {
    if rng.coin() {
        format!(
            "lim({{x}},{{0}},{{{}}})",
            frac(&format!("sin({{{a}*x}})"), &format!("sin({{{b}*x}})"))
        )
    } else {
        format!(
            "lim({{x}},{{0}},{{{}}})",
            frac(&format!("1-cos({{{a}*x}})"), "x^2")
        )
    }
}

fn lim_exp_log(rng: &mut GapRng, a: i64, b: i64) -> String {
    if rng.coin() {
        format!(
            "lim({{x}},{{0}},{{{}}})",
            frac(&format!("\\e^({a}*x)-1"), &format!("{b}*x"))
        )
    } else {
        format!(
            "lim({{x}},{{0}},{{{}}})",
            frac(&format!("ln({{1+{a}*x}})"), &format!("{b}*x"))
        )
    }
}

fn build_deriv(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b, n) = (
        rng.range_i64(1, 5),
        rng.nonzero_i64(-5, 5),
        rng.range_i64(2, 4),
    );
    let (sub, pat, body) = match idx % 20 {
        0 => (
            "m3.deriv.product_quotient",
            "deriv_poly_times_exp",
            format!("derivation_diff({{x}},{{x^{n}*\\e^({a}*x)}})"),
        ),
        1 => (
            "m3.deriv.product_quotient",
            "deriv_rational_quotient",
            format!(
                "derivation_diff({{x}},{{{}}})",
                frac(&fmt_linear(a, b, "x"), &fmt_quad(1, 0, a, "x"))
            ),
        ),
        2 => (
            "m3.deriv.chain",
            "deriv_nested_ln_trig",
            format!("derivation_diff({{x}},{{ln({{sin({{{a}*x}})^2+1}})}})"),
        ),
        3 => (
            "m3.deriv.inv_hyp",
            "deriv_atan_chain",
            format!("derivation_diff({{x}},{{atan({{{a}*x+{b}}})}})"),
        ),
        4 => (
            "m3.deriv.chain",
            "deriv_x_to_x",
            "derivation_diff({x},{x^x})".to_owned(),
        ),
        5 => (
            "m3.deriv.higher",
            "deriv_second_order_prod",
            format!("nderivation_diff({{x}},{{2}},{{x*sin({{{a}*x}})}})"),
        ),
        6 => (
            "m3.deriv.chain",
            "deriv_sqrt_times_ln",
            format!("derivation_diff({{x}},{{root2({{x^2+{a}}})*ln({{x}})}})"),
        ),
        slot if slot >= 10 => crate::gap_wave3_calc::t3_deriv(rng, slot),
        slot => deriv_ext(slot, a),
    };
    make_case(3, "deriv", sub, pat, idx, wrap(&body))
}

fn deriv_ext(slot: usize, a: i64) -> (&'static str, &'static str, String) {
    match slot {
        7 => (
            "m3.deriv.inv_hyp",
            "deriv_asin_chain",
            format!("derivation_diff({{x}},{{asin({{{a}*x}})}})"),
        ),
        8 => (
            "m3.deriv.inv_hyp",
            "deriv_cosh_quad",
            format!("derivation_diff({{x}},{{cosh({{{a}*x^2+1}})}})"),
        ),
        _ => (
            "m3.deriv.chain",
            "deriv_poly_to_x",
            format!("derivation_diff({{x}},{{(x^2+{a})^x}})"),
        ),
    }
}

fn build_integrals(rng: &mut GapRng, idx: usize) -> GeneratedGapCase {
    let (a, b) = (rng.range_i64(1, 5), rng.range_i64(1, 5));
    let (sub, pat, body) = match idx % 26 {
        0 => (
            "m3.int.basic",
            "int_sum_poly_exp_trig",
            format!("integral({{x^2+\\e^({a}*x)+sin({{{b}*x}})}},{{x}})"),
        ),
        1 => ("m3.int.usub", "int_usub_quad", int_usub(rng, a)),
        2 => ("m3.int.parts", "int_parts_linear_trans", int_parts(rng, a)),
        3 => (
            "m3.int.partial_frac",
            "int_partial_frac_diff_sq",
            format!(
                "integral({{{}}},{{x}})",
                frac(&fmt_linear(1, b, "x"), &format!("x^2-{}", a * a))
            ),
        ),
        4 => ("m3.int.trig_sub", "int_trig_power", int_trig_pow(a)),
        5 => ("m3.int.trig_sub", "int_inv_trig_form", int_inv_trig(rng, a)),
        6 => ("m3.int.parts", "int_parts_ln_atan", int_ln_atan(a)),
        7 => (
            "m3.int.parts",
            "int_parts_exp_sin_cyclic",
            format!("integral({{\\e^({a}*x)*sin({{{b}*x}})}},{{x}})"),
        ),
        8 => (
            "m3.int.definite",
            "int_def_poly",
            format!("integral_def({{0}},{{{b}}},{{x^2+{a}*x+1}},{{x}})"),
        ),
        9 => (
            "m3.int.usub",
            "int_usub_trig_sin_cos",
            "integral({sin({x})^2*cos({x})},{x})".to_owned(),
        ),
        10 => (
            "m3.int.parts",
            "int_parts_x2_exp",
            format!("integral({{x^2*\\e^({a}*x)}},{{x}})"),
        ),
        11 => (
            "m3.int.usub",
            "int_usub_x_sqrt",
            format!("integral({{x*root2({{x^2+{a}}})}},{{x}})"),
        ),
        12 => (
            "m3.int.definite",
            "int_def_trig_pi",
            format!("integral_def({{0}},{{frac({{\\pi}},{{2}})}},{{sin({{{a}*x}})}},{{x}})"),
        ),
        slot => crate::gap_wave3_calc::t3_integrals(rng, slot),
    };
    let mut item = make_case(3, "integrals", sub, pat, idx, wrap(&body));
    item.area_mode = pat == "int_area_poly_or_trig";
    item
}

fn int_usub(rng: &mut GapRng, a: i64) -> String {
    if rng.coin() {
        format!("integral({{x*\\e^({a}*x^2)}},{{x}})")
    } else {
        format!("integral({{{}}},{{x}})", frac("x", &format!("x^2+{a}")))
    }
}

fn int_parts(rng: &mut GapRng, a: i64) -> String {
    if rng.coin() {
        format!("integral({{x*\\e^({a}*x)}},{{x}})")
    } else {
        format!("integral({{x*cos({{{a}*x}})}},{{x}})")
    }
}

fn int_trig_pow(a: i64) -> String {
    match a % 3 {
        0 => "integral({sin({x})^2},{x})".to_owned(),
        1 => "integral({sin({x})^3},{x})".to_owned(),
        _ => "integral({cos({x})^2},{x})".to_owned(),
    }
}

fn int_inv_trig(rng: &mut GapRng, a: i64) -> String {
    if rng.coin() {
        format!(
            "integral({{{}}},{{x}})",
            frac("1", &format!("x^2+{}", a * a))
        )
    } else {
        format!(
            "integral({{{}}},{{x}})",
            frac("1", &format!("root2({{{}-x^2}})", a * a))
        )
    }
}

fn int_ln_atan(a: i64) -> String {
    match a % 3 {
        0 => "integral({ln({x})},{x})".to_owned(),
        1 => "integral({x*ln({x})},{x})".to_owned(),
        _ => "integral({atan({x})},{x})".to_owned(),
    }
}
