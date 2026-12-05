//! M3 `T5` (`1_000_000..=9_999_999`) generators: trig, derivatives, and limits.

use crate::fmt_expr::{frac, linear, poly_desc, quadratic, wrap};
use crate::rng::{Rng, scaled_bound};
use crate::{GeneratedProblem, ProblemOpts, Tier, Topic, difficulty_score};

const SALT_T5: u64 = 0x3003_ca1c_0006_0006;

const EXACT_ANGLES: &[&str] = &[
    "0",
    "frac({pi},{6})",
    "frac({pi},{4})",
    "frac({pi},{3})",
    "frac({pi},{2})",
    "frac({2*pi},{3})",
    "frac({3*pi},{4})",
    "frac({5*pi},{6})",
    "pi",
    "frac({7*pi},{6})",
    "frac({5*pi},{4})",
    "frac({4*pi},{3})",
    "frac({3*pi},{2})",
    "frac({5*pi},{3})",
    "frac({7*pi},{4})",
    "frac({11*pi},{6})",
];

const TAN_SAFE_ANGLES: &[&str] = &[
    "0",
    "frac({pi},{6})",
    "frac({pi},{4})",
    "frac({pi},{3})",
    "frac({2*pi},{3})",
    "frac({3*pi},{4})",
    "frac({5*pi},{6})",
    "pi",
];

/// Generates `T5` (`1_000_000..=9_999_999`): trig, derivatives, and limits.
#[must_use]
pub fn generate_t5(seed: u64, progress: f64) -> GeneratedProblem {
    if progress < 0.22 {
        generate_trig(seed, progress / 0.22)
    } else if progress < 0.64 {
        generate_derivatives(seed, (progress - 0.22) / 0.42)
    } else {
        generate_limits(seed, (progress - 0.64) / 0.36)
    }
}

/// Generates focused M3 exact trig, inverse-trig, and hyperbolic problems.
#[must_use]
pub fn generate_trig(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T5);
    let angle = *rng.pick(EXACT_ANGLES).unwrap_or(&"frac({pi},{6})");
    let tan_angle = *rng.pick(TAN_SAFE_ANGLES).unwrap_or(&"frac({pi},{4})");
    let (subfamily, body) = if progress < 0.45 {
        match rng.range_usize(0, 2) {
            0 => ("trig_exact_sin", format!("sin({{{angle}}})")),
            1 => ("trig_exact_cos", format!("cos({{{angle}}})")),
            _ => ("trig_exact_tan", format!("tan({{{tan_angle}}})")),
        }
    } else if progress < 0.75 {
        let sin_cos_vals = ["0", "frac({1},{2})", "frac({-1},{2})", "1", "-1"];
        let atan_vals = ["0", "1", "-1", "root2({3})", "-root2({3})"];
        match rng.range_usize(0, 2) {
            0 => {
                let v = *rng.pick(&sin_cos_vals).unwrap_or(&"frac({1},{2})");
                ("trig_inverse_asin", format!("asin({{{v}}})"))
            }
            1 => {
                let v = *rng.pick(&sin_cos_vals).unwrap_or(&"frac({1},{2})");
                ("trig_inverse_acos", format!("acos({{{v}}})"))
            }
            _ => {
                let v = *rng.pick(&atan_vals).unwrap_or(&"1");
                ("trig_inverse_atan", format!("atan({{{v}}})"))
            }
        }
    } else {
        let a2 = *rng.pick(EXACT_ANGLES).unwrap_or(&"frac({pi},{3})");
        if rng.chance(35) {
            let hyp = [
                "cosh({0})",
                "sinh({0})",
                "tanh({0})",
                "asinh({0})",
                "atanh({0})",
                "cosh({0})+sinh({0})",
            ];
            let expr = *rng.pick(&hyp).unwrap_or(&"cosh({0})");
            ("hyperbolic_exact", expr.to_owned())
        } else {
            ("trig_exact_sum", format!("sin({{{angle}}})+cos({{{a2}}})"))
        }
    };
    make_t5(
        seed,
        Topic::Trigonometry,
        subfamily,
        wrap(&body),
        ProblemOpts::default(),
        None,
    )
}

/// Generates focused M3 first-order and higher-order derivatives.
#[must_use]
pub fn generate_derivatives(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T5 ^ 0x1111_2222);
    let max_c = scaled_bound(progress, 2, 6);
    if progress >= 0.72 {
        return t5_higher_deriv(seed, &mut rng, max_c);
    }
    let a = rng.range_i64(2, max_c.max(3));
    let b = rng.nonzero_i64(-max_c, max_c);
    let c = rng.range_i64(1, max_c);
    let (subfamily, expr) = if progress < 0.25 {
        (
            "deriv_poly",
            poly_desc(&[a, b, -c, rng.range_i64(-5, 5)], "x"),
        )
    } else if progress < 0.50 {
        match rng.range_usize(0, 2) {
            0 => (
                "deriv_chain_trig",
                format!("sin({{{}}})", linear(a, b, "x")),
            ),
            1 => ("deriv_chain_exp", format!("\\e^({})", linear(a, b, "x"))),
            _ => (
                "deriv_chain_ln",
                format!("ln({{{}}})", quadratic(1, 0, c, "x")),
            ),
        }
    } else {
        match rng.range_usize(0, 2) {
            0 => (
                "deriv_product",
                format!("{}*\\e^({c}*x)", linear(a, b, "x")),
            ),
            1 => (
                "deriv_product_trig",
                format!("x^{}*cos({{{a}*x}})", rng.range_i64(2, 3)),
            ),
            _ => (
                "deriv_quotient",
                frac(&linear(a, b, "x"), &quadratic(1, 0, c, "x")),
            ),
        }
    };
    let body = format!("derivation_diff({{x}},{{{expr}}})");
    make_t5(
        seed,
        Topic::Derivatives,
        subfamily,
        wrap(&body),
        ProblemOpts::default(),
        None,
    )
}

fn t5_higher_deriv(seed: u64, rng: &mut Rng, max_c: i64) -> GeneratedProblem {
    let a = rng.range_i64(2, max_c.max(3));
    let b = rng.nonzero_i64(-max_c, max_c);
    let order = rng.range_i64(2, 6) as u8;
    let body = match rng.range_usize(0, 3) {
        0 => poly_desc(&[a, b, 1, -2, 3, 1], "x"),
        1 => format!("sin({{{a}*x}})"),
        2 => format!("\\e^({a}*x)"),
        _ => format!("cos({{{a}*x}})+ln({{x}})"),
    };
    let opts = ProblemOpts {
        deriv_order: Some(order),
        ..ProblemOpts::default()
    };
    make_t5(
        seed,
        Topic::Derivatives,
        "deriv_higher_order",
        wrap(&body),
        opts,
        None,
    )
}

/// Generates focused M3 limits (direct, 0/0, L'Hopital, Taylor, +-inf, poles).
#[must_use]
pub fn generate_limits(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T5 ^ 0x3333_4444);
    let max_c = scaled_bound(progress, 2, 6);
    let (subfamily, body, note) = if progress < 0.22 {
        t5_limit_direct(&mut rng, max_c)
    } else if progress < 0.48 {
        t5_limit_zero_over_zero(&mut rng, max_c)
    } else if progress < 0.74 {
        t5_limit_lhopital_taylor(&mut rng, max_c)
    } else {
        t5_limit_inf_or_pole(&mut rng, max_c)
    };
    make_t5(
        seed,
        Topic::Limits,
        subfamily,
        wrap(&body),
        ProblemOpts::default(),
        note,
    )
}

fn t5_limit_direct(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    let pt = rng.range_i64(-3, 4);
    let a = rng.range_i64(1, max_c);
    let b = rng.nonzero_i64(-max_c, max_c);
    let c = rng.range_i64(-max_c, max_c);
    let q = quadratic(a, b, c, "x");
    ("limit_direct_poly", format!("lim({{{pt}}},{{{q}}})"), None)
}

fn t5_limit_zero_over_zero(
    rng: &mut Rng,
    max_c: i64,
) -> (&'static str, String, Option<&'static str>) {
    let a = rng.range_i64(1, max_c.min(5));
    if rng.chance(35) {
        let num = format!("root2({{{}+x}})-{a}", a * a);
        (
            "limit_conjugate",
            format!("lim({{0}},{{{}}})", frac(&num, "x")),
            None,
        )
    } else {
        let num = quadratic(1, 0, -(a * a), "x");
        let den = linear(1, -a, "x");
        (
            "limit_factor_cancel",
            format!("lim({{{a}}},{{{}}})", frac(&num, &den)),
            None,
        )
    }
}

fn t5_limit_lhopital_taylor(
    rng: &mut Rng,
    max_c: i64,
) -> (&'static str, String, Option<&'static str>) {
    let a = rng.range_i64(1, max_c);
    let b = rng.range_i64(1, max_c);
    match rng.range_usize(0, 3) {
        0 => {
            let f = frac(&format!("sin({{{a}*x}})"), &linear(b, 0, "x"));
            ("limit_trig_sinc", format!("lim({{0}},{{{f}}})"), None)
        }
        1 => {
            let f = frac(&format!("\\e^({a}*x)-1"), &linear(b, 0, "x"));
            ("limit_exp_zero", format!("lim({{0}},{{{f}}})"), None)
        }
        2 => {
            let f = frac(&format!("1-cos({{{a}*x}})"), "x^2");
            ("limit_one_minus_cos", format!("lim({{0}},{{{f}}})"), None)
        }
        _ => {
            let f = frac("sin({x})-x", "x^3");
            ("limit_taylor_cubic", format!("lim({{0}},{{{f}}})"), None)
        }
    }
}

fn t5_limit_inf_or_pole(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    let a = rng.range_i64(1, max_c);
    let b = rng.nonzero_i64(-max_c, max_c);
    let c = rng.range_i64(1, max_c);
    match rng.range_usize(0, 4) {
        0 => {
            let f = frac(&quadratic(a, b, 1, "x"), &quadratic(c, -b, 2, "x"));
            ("limit_inf_rational", format!("lim({{inf}},{{{f}}})"), None)
        }
        1 => {
            let f = frac(&a.to_string(), "x");
            (
                "limit_inf_euler",
                format!("lim({{inf}},{{(1+{f})^x}})"),
                None,
            )
        }
        2 => {
            let f = frac(&a.to_string(), "x");
            (
                "limit_one_sided_pos",
                format!("lim_right({{0}},{{{f}}})"),
                Some("diverges"),
            )
        }
        3 => {
            let f = frac(&a.to_string(), "x");
            (
                "limit_one_sided_neg",
                format!("lim_left({{0}},{{{f}}})"),
                Some("diverges"),
            )
        }
        _ => (
            "limit_pole_dne",
            format!("lim({{0}},{{{}}})", frac("1", "x")),
            Some("diverges"),
        ),
    }
}

fn make_t5(
    seed: u64,
    topic: Topic,
    subfamily: &'static str,
    protocol: String,
    opts: ProblemOpts,
    notes: Option<&'static str>,
) -> GeneratedProblem {
    GeneratedProblem {
        seed,
        tier: Tier::T5,
        difficulty_score: difficulty_score(seed),
        topic,
        subfamily,
        protocol,
        opts,
        notes,
    }
}
