//! `T8` (`1_000_000_000..`) high-complexity multi-step stress compositions.

use crate::fmt_expr::{frac, lin3, linear, poly_desc, quadratic, wrap};
use crate::rng::{Rng, scaled_bound};
use crate::{GeneratedProblem, ProblemOpts, Tier, Topic, difficulty_score};

const SALT_T8: u64 = 0x8888_57e5_0008_0008;

/// Generates high-complexity stress compositions across M1-M3 capabilities.
#[must_use]
pub fn generate_t8(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T8);
    let scale = scaled_bound(progress, 3, 8);
    match rng.range_usize(0, 6) {
        0 => t8_multi_integrand(seed, &mut rng, scale),
        1 => t8_high_order_deriv(seed, &mut rng, scale),
        2 => t8_rational_limit(seed, &mut rng, scale),
        3 => t8_trig_area(seed, &mut rng, scale),
        4 => t8_double_integral(seed, &mut rng, scale),
        5 => t8_cubic_inequality(seed, &mut rng, scale),
        _ => t8_system_3x3(seed, &mut rng, scale),
    }
}

fn t8_multi_integrand(seed: u64, rng: &mut Rng, scale: i64) -> GeneratedProblem {
    let a = rng.range_i64(2, scale.max(3));
    let b = rng.nonzero_i64(-scale, scale);
    let c = rng.range_i64(2, 5);
    let k = rng.range_i64(2, 4);
    let body = format!(
        "integral({{{}+{}*\\e^({k}*x)+{c}*cos({{{a}*x}})}})",
        quadratic(a, b, c, "x"),
        rng.range_i64(2, 5)
    );
    make_t8(
        seed,
        "stress_multi_term_integral",
        wrap(&body),
        ProblemOpts::default(),
    )
}

fn t8_high_order_deriv(seed: u64, rng: &mut Rng, scale: i64) -> GeneratedProblem {
    let a = rng.range_i64(2, scale.max(3));
    let b = rng.nonzero_i64(-scale, scale);
    let order = rng.range_i64(4, 6) as u8;
    let body = match rng.range_usize(0, 2) {
        0 => format!("sin({{{a}*x}})+\\e^({b}*x)"),
        1 => format!("cos({{{a}*x}})+{}", poly_desc(&[a, b, 1, -2, 3, -1], "x")),
        _ => format!("\\e^({a}*x)+{}", frac("1", "x")),
    };
    let opts = ProblemOpts {
        deriv_order: Some(order),
        ..ProblemOpts::default()
    };
    make_t8(seed, "stress_higher_deriv", wrap(&body), opts)
}

fn t8_rational_limit(seed: u64, rng: &mut Rng, scale: i64) -> GeneratedProblem {
    let a = rng.range_i64(2, scale.max(3));
    let b = rng.nonzero_i64(-scale, scale);
    let c = rng.range_i64(2, scale.max(3));
    let d = rng.range_i64(1, scale.max(2));
    let body = if rng.chance(50) {
        format!(
            "lim({{inf}},{{{}}})",
            frac(
                &poly_desc(&[a, b, -d, c], "x"),
                &poly_desc(&[c, -a, d, 1], "x")
            )
        )
    } else {
        let ac = a * c;
        format!(
            "lim({{0}},{{{}}})",
            frac(&format!("{a}*sin({{{c}*x}})-{ac}*x"), "x^3")
        )
    };
    make_t8(seed, "stress_limit", wrap(&body), ProblemOpts::default())
}

fn t8_trig_area(seed: u64, rng: &mut Rng, scale: i64) -> GeneratedProblem {
    let amp = rng.range_i64(2, scale.max(3));
    let freq = rng.range_i64(1, 2);
    let periods = if freq == 2 { 1 } else { rng.range_i64(2, 3) };
    let hi = if periods == 1 {
        "pi".to_owned()
    } else {
        format!("{periods}*pi")
    };
    let inner = if rng.chance(50) {
        format!("{amp}*sin({{{}}})", linear(freq, 0, "x"))
    } else {
        format!("{amp}*cos({{{}}})", linear(freq, 0, "x"))
    };
    let body = format!("integral_def({{0}},{{{hi}}},{{{inner}}})");
    let opts = ProblemOpts {
        area_mode: true,
        ..ProblemOpts::default()
    };
    make_t8(seed, "stress_multi_lobe_area", wrap(&body), opts)
}

fn t8_double_integral(seed: u64, rng: &mut Rng, scale: i64) -> GeneratedProblem {
    let a = rng.range_i64(-2, 1);
    let b = a + rng.range_i64(2, 4);
    let c = rng.range_i64(-1, 1);
    let d = c + rng.range_i64(2, 4);
    let p = rng.range_i64(1, scale.max(2));
    let q = rng.range_i64(1, scale.max(2));
    let r = rng.nonzero_i64(-3, 3);
    let body = format!(
        "integral_def({{{a}}},{{{b}}},{{integral_def({{{c}}},{{{d}}},{{{p}*x^2+{q}*y+{r}*x*y}})}})"
    );
    make_t8(
        seed,
        "stress_iterated_double",
        wrap(&body),
        ProblemOpts::default(),
    )
}

fn t8_cubic_inequality(seed: u64, rng: &mut Rng, scale: i64) -> GeneratedProblem {
    let r1 = -rng.range_i64(1, scale.min(4));
    let r2 = rng.range_i64(0, 2);
    let r3 = r2 + rng.range_i64(2, scale.clamp(2, 5));
    let c2 = -(r1 + r2 + r3);
    let c1 = r1 * r2 + r1 * r3 + r2 * r3;
    let c0 = -(r1 * r2 * r3);
    let op = if rng.chance(50) { ">=" } else { "<" };
    let poly = poly_desc(&[1, c2, c1, c0], "x");
    make_t8(
        seed,
        "stress_cubic_inequality",
        wrap(&format!("{poly}{op}0")),
        ProblemOpts::default(),
    )
}

fn t8_system_3x3(seed: u64, rng: &mut Rng, scale: i64) -> GeneratedProblem {
    let x0 = rng.range_i64(-scale, scale);
    let y0 = rng.range_i64(-scale, scale);
    let z0 = rng.range_i64(-scale, scale);
    let k1 = rng.nonzero_i64(-3, 3);
    let k2 = rng.nonzero_i64(-3, 3);
    // Row-reduced diagonal is [1, 1, 1], keeping determinant strictly +1.
    let (a1, b1, c1) = (1, k1, 1);
    let (a2, b2, c2) = (k2, k1 * k2 + 1, k2);
    let (a3, b3, c3) = (1, k1 + 1, 2);
    let r1 = a1 * x0 + b1 * y0 + c1 * z0;
    let r2 = a2 * x0 + b2 * y0 + c2 * z0;
    let r3 = a3 * x0 + b3 * y0 + c3 * z0;
    let body = format!(
        "system({{=({{{}}},{{{r1}}})}},{{=({{{}}},{{{r2}}})}},{{=({{{}}},{{{r3}}})}})",
        lin3(a1, b1, c1),
        lin3(a2, b2, c2),
        lin3(a3, b3, c3)
    );
    let opts = ProblemOpts {
        system_vars: Some(vec!["x".to_owned(), "y".to_owned(), "z".to_owned()]),
        ..ProblemOpts::default()
    };
    make_t8(seed, "stress_system_3x3", wrap(&body), opts)
}

fn make_t8(
    seed: u64,
    subfamily: &'static str,
    protocol: String,
    opts: ProblemOpts,
) -> GeneratedProblem {
    GeneratedProblem {
        seed,
        tier: Tier::T8,
        difficulty_score: difficulty_score(seed),
        topic: Topic::Stress,
        subfamily,
        protocol,
        opts,
        notes: None,
    }
}
