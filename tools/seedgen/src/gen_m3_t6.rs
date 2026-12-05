//! M3 `T6` (`10_000_000..=99_999_999`) generators: integrals and area under curves.

use crate::fmt_expr::{frac, linear, quadratic, wrap};
use crate::rng::{Rng, scaled_bound};
use crate::{GeneratedProblem, ProblemOpts, Tier, Topic, difficulty_score};

const SALT_T6: u64 = 0x3003_107e_0007_0007;

/// Generates `T6` (`10_000_000..=99_999_999`): integrals and area under curves.
#[must_use]
pub fn generate_t6(seed: u64, progress: f64) -> GeneratedProblem {
    if progress < 0.86 {
        generate_integrals(seed, progress / 0.86)
    } else {
        generate_area(seed, (progress - 0.86) / 0.14)
    }
}

/// Generates focused M3 indefinite, definite, improper & double integrals.
#[must_use]
pub fn generate_integrals(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T6);
    let max_c = scaled_bound(progress, 2, 6);
    let (subfamily, body, note) = if progress < 0.42 {
        t6_indefinite(&mut rng, progress / 0.42, max_c)
    } else if progress < 0.70 {
        t6_definite_or_evalbar(&mut rng, max_c)
    } else if progress < 0.86 {
        t6_improper(&mut rng, max_c)
    } else {
        t6_double_integral(&mut rng, max_c)
    };
    make_t6(
        seed,
        Topic::Integrals,
        subfamily,
        wrap(&body),
        ProblemOpts::default(),
        note,
    )
}

fn t6_indefinite(
    rng: &mut Rng,
    p: f64,
    max_c: i64,
) -> (&'static str, String, Option<&'static str>) {
    let a = rng.range_i64(2, max_c.max(3));
    let b = rng.range_i64(1, max_c);
    if p < 0.28 {
        let poly = quadratic(a, rng.nonzero_i64(-max_c, max_c), b, "x");
        ("int_indef_poly", format!("integral({{{poly}}})"), None)
    } else if p < 0.56 {
        t6_indef_usub(rng, a, b)
    } else if p < 0.80 {
        t6_indef_parts(rng, a)
    } else {
        t6_indef_partial_frac(rng, a, b)
    }
}

fn t6_indef_usub(rng: &mut Rng, a: i64, b: i64) -> (&'static str, String, Option<&'static str>) {
    match rng.range_usize(0, 4) {
        0 => (
            "int_usub_linear_trig",
            format!("integral({{cos({{{}}})}})", linear(a, b, "x")),
            None,
        ),
        1 => (
            "int_usub_linear_exp",
            format!("integral({{\\e^({})}})", linear(a, b, "x")),
            None,
        ),
        2 => {
            let coef = 2 * a;
            (
                "int_usub_trig",
                format!("integral({{{coef}*x*cos({{{a}*x^2+{b}}})}})"),
                None,
            )
        }
        3 => (
            "int_usub_exp",
            format!("integral({{2*x*\\e^(x^2+{b})}})"),
            None,
        ),
        _ => {
            let f = frac("2*x", &quadratic(1, 0, b, "x"));
            ("int_usub_log", format!("integral({{{f}}})"), None)
        }
    }
}

fn t6_indef_parts(rng: &mut Rng, a: i64) -> (&'static str, String, Option<&'static str>) {
    match rng.range_usize(0, 3) {
        0 => (
            "int_parts_exp",
            format!("integral({{x*\\e^({a}*x)}})"),
            None,
        ),
        1 => (
            "int_parts_trig",
            format!("integral({{x*sin({{{a}*x}})}})"),
            None,
        ),
        2 => ("int_parts_ln", format!("integral({{ln({{{a}*x}})}})"), None),
        _ => {
            let b = (a % 3) + 1;
            (
                "int_parts_cyclic",
                format!("integral({{\\e^({a}*x)*sin({{{b}*x}})}})"),
                None,
            )
        }
    }
}

fn t6_indef_partial_frac(
    rng: &mut Rng,
    a: i64,
    b: i64,
) -> (&'static str, String, Option<&'static str>) {
    if rng.chance(15) {
        return (
            "int_non_elementary",
            "integral({\\e^(x^2)})".to_owned(),
            Some("non-elementary"),
        );
    }
    match rng.range_usize(0, 2) {
        0 => {
            let f = frac(&b.to_string(), &quadratic(1, 0, -(a * a), "x"));
            ("int_partial_frac_log", format!("integral({{{f}}})"), None)
        }
        1 => {
            let r1 = rng.range_i64(1, 3);
            let r2 = r1 + rng.range_i64(1, 3);
            let den = quadratic(1, -(r1 + r2), r1 * r2, "x");
            let num = linear(1, b, "x");
            (
                "int_partial_frac_distinct",
                format!("integral({{{}}})", frac(&num, &den)),
                None,
            )
        }
        _ => {
            let f = frac(&b.to_string(), &quadratic(1, 0, a * a, "x"));
            ("int_partial_frac_atan", format!("integral({{{f}}})"), None)
        }
    }
}

fn t6_definite_or_evalbar(
    rng: &mut Rng,
    max_c: i64,
) -> (&'static str, String, Option<&'static str>) {
    if rng.chance(8) {
        let f = frac("1", "x^2");
        return (
            "int_def_interior_pole",
            format!("integral_def({{-1}},{{1}},{{{f}}})"),
            Some("interior-pole"),
        );
    }
    let a = rng.range_i64(0, 2);
    let b = a + rng.range_i64(1, 3);
    let c = rng.range_i64(1, max_c);
    if rng.chance(30) {
        let body = quadratic(c, 1, 0, "x");
        return (
            "eval_bar_poly",
            format!("integralrightdash({{{body}}},{{{a}}},{{{b}}})"),
            None,
        );
    }
    match rng.range_usize(0, 2) {
        0 => {
            let q = quadratic(c, -1, 2, "x");
            (
                "int_def_poly",
                format!("integral_def({{{a}}},{{{b}}},{{{q}}})"),
                None,
            )
        }
        1 => (
            "int_def_trig",
            format!("integral_def({{0}},{{frac({{pi}},{{2}})}},{{{c}*sin({{x}})}})"),
            None,
        ),
        _ => (
            "int_def_exp",
            format!("integral_def({{0}},{{1}},{{{c}*\\e^x}})"),
            None,
        ),
    }
}

fn t6_improper(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    let a = rng.range_i64(1, max_c.min(4));
    match rng.range_usize(0, 3) {
        0 => {
            let f = frac(&a.to_string(), "x^2");
            (
                "int_improper_power",
                format!("integral_def({{1}},{{inf}},{{{f}}})"),
                None,
            )
        }
        1 => (
            "int_improper_exp",
            format!(
                "integral_def({{0}},{{inf}},{{\\e^({})}})",
                linear(-a, 0, "x")
            ),
            None,
        ),
        2 => {
            let f = frac("1", &quadratic(1, 0, a * a, "x"));
            (
                "int_improper_atan",
                format!("integral_def({{0}},{{inf}},{{{f}}})"),
                None,
            )
        }
        _ => {
            let f = frac("1", "x");
            (
                "int_improper_diverges",
                format!("integral_def({{1}},{{inf}},{{{f}}})"),
                Some("diverges"),
            )
        }
    }
}

fn t6_double_integral(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    let a = rng.range_i64(0, 1);
    let b = a + rng.range_i64(1, 3);
    let c = rng.range_i64(0, 1);
    let d = c + rng.range_i64(1, 3);
    let p = rng.range_i64(1, max_c.min(4));
    let q = rng.range_i64(1, max_c.min(4));
    let body =
        format!("integral_def({{{a}}},{{{b}}},{{integral_def({{{c}}},{{{d}}},{{{p}*x+{q}*y}})}})");
    ("int_iterated_double", body, None)
}

/// Generates focused M3 geometric area-under-curve problems (`area_mode = true`).
#[must_use]
pub fn generate_area(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T6 ^ 0x5555_6666);
    let max_c = scaled_bound(progress, 1, 3);
    let (subfamily, body) = match rng.range_usize(0, 2) {
        0 => {
            let r = rng.range_i64(1, max_c.max(2));
            let hi = r + 1;
            let q = quadratic(1, 0, -(r * r), "x");
            (
                "area_quad_cross",
                format!("integral_def({{-{hi}}},{{{hi}}},{{{q}}})"),
            )
        }
        1 => {
            let hi = rng.range_i64(1, 2);
            (
                "area_cubic_odd",
                format!("integral_def({{-{hi}}},{{{hi}}},{{x^3}})"),
            )
        }
        _ => {
            let k = rng.range_i64(1, max_c.max(2));
            let periods = rng.range_i64(1, 2);
            let hi = if periods == 1 {
                "pi".to_owned()
            } else {
                format!("{periods}*pi")
            };
            (
                "area_trig_sin",
                format!("integral_def({{0}},{{{hi}}},{{{k}*sin({{x}})}})"),
            )
        }
    };
    let opts = ProblemOpts {
        area_mode: true,
        ..ProblemOpts::default()
    };
    make_t6(seed, Topic::Area, subfamily, wrap(&body), opts, None)
}

fn make_t6(
    seed: u64,
    topic: Topic,
    subfamily: &'static str,
    protocol: String,
    opts: ProblemOpts,
    notes: Option<&'static str>,
) -> GeneratedProblem {
    GeneratedProblem {
        seed,
        tier: Tier::T6,
        difficulty_score: difficulty_score(seed),
        topic,
        subfamily,
        protocol,
        opts,
        notes,
    }
}
