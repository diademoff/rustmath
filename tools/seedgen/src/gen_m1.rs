//! M1 problem generators: `T0` (arithmetic), `T1` (linear), `T2` (quadratics).

use crate::fmt_expr::{frac, linear, quadratic, wrap};
use crate::rng::{Rng, scaled_bound};
use crate::{GeneratedProblem, ProblemOpts, Tier, Topic, difficulty_score};

const SALT_T0: u64 = 0x1001_a117_0001_0001;
const SALT_T1: u64 = 0x1001_11ea_0002_0002;
const SALT_T2: u64 = 0x1001_9aad_0003_0003;

/// Generates `T0` (`0..=99`): arithmetic expressions and fractions.
#[must_use]
pub fn generate_t0(seed: u64, progress: f64) -> GeneratedProblem {
    if seed == 0 {
        return make_m1(
            seed,
            Tier::T0,
            Topic::Arithmetic,
            "arith_add_basic",
            "{2+3}",
            None,
        );
    }
    let mut rng = Rng::new(seed, SALT_T0);
    let max_n = scaled_bound(progress, 5, 25);
    let (subfamily, body) = if progress < 0.25 {
        t0_basic(&mut rng, max_n)
    } else if progress < 0.50 {
        t0_multi_term(&mut rng, max_n)
    } else if progress < 0.75 {
        t0_fractions(&mut rng, scaled_bound(progress, 3, 12))
    } else {
        t0_nested_power_root(&mut rng, scaled_bound(progress, 3, 10))
    };
    make_m1(
        seed,
        Tier::T0,
        Topic::Arithmetic,
        subfamily,
        &wrap(&body),
        None,
    )
}

fn t0_basic(rng: &mut Rng, max_n: i64) -> (&'static str, String) {
    let a = rng.range_i64(1, max_n);
    let b = rng.range_i64(1, max_n);
    match rng.range_usize(0, 2) {
        0 => ("arith_add", format!("{a}+{b}")),
        1 => ("arith_sub", format!("{a}-{b}")),
        _ => ("arith_mul", format!("{a}*{b}")),
    }
}

fn t0_multi_term(rng: &mut Rng, max_n: i64) -> (&'static str, String) {
    let a = rng.nonzero_i64(-max_n, max_n);
    let b = rng.range_i64(2, (max_n / 2).max(3));
    let c = rng.range_i64(1, max_n);
    let d = rng.range_i64(1, max_n);
    if rng.chance(50) {
        ("arith_signed_sum", format!("{a}*{b}+{c}-{d}"))
    } else {
        ("arith_grouped_mul", format!("({a}+{c})*{b}-{d}"))
    }
}

fn t0_fractions(rng: &mut Rng, max_n: i64) -> (&'static str, String) {
    let a = rng.nonzero_i64(-max_n, max_n);
    let b = rng.range_i64(2, max_n.max(3));
    let c = rng.range_i64(1, max_n);
    let d = rng.range_i64(2, max_n.max(3));
    let f1 = frac(&a.to_string(), &b.to_string());
    let f2 = frac(&c.to_string(), &d.to_string());
    match rng.range_usize(0, 2) {
        0 => ("arith_frac_add", format!("{f1}+{f2}")),
        1 => ("arith_frac_sub", format!("{f1}-{f2}")),
        _ => ("arith_frac_mul", format!("{f1}*{f2}")),
    }
}

fn t0_nested_power_root(rng: &mut Rng, max_n: i64) -> (&'static str, String) {
    let a = rng.range_i64(1, max_n);
    let b = rng.range_i64(1, (max_n / 2).max(2));
    let k = rng.range_i64(2, 9);
    let num = rng.range_i64(1, max_n);
    let den = rng.range_i64(2, max_n.max(3));
    if rng.chance(50) {
        (
            "arith_power_root",
            format!(
                "({a}+{b})^2-root2({{{}}})+{}",
                k * k,
                frac(&num.to_string(), &den.to_string())
            ),
        )
    } else {
        let exp = rng.range_i64(2, 3);
        (
            "arith_nested_parens",
            format!(
                "{a}*(({b}+1)^{exp}-{k})+{}",
                frac(&num.to_string(), &den.to_string())
            ),
        )
    }
}

/// Generates `T1` (`100..=999`): linear equations in `x`.
#[must_use]
pub fn generate_t1(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T1);
    let max_n = scaled_bound(progress, 6, 18);
    let (subfamily, body, note) = if progress < 0.20 {
        t1_one_step(&mut rng, max_n)
    } else if progress < 0.45 {
        t1_two_step(&mut rng, max_n)
    } else if progress < 0.70 {
        t1_both_sides(&mut rng, max_n)
    } else if progress < 0.88 {
        t1_distributive(&mut rng, scaled_bound(progress, 3, 9))
    } else {
        t1_fractional_or_edge(&mut rng, scaled_bound(progress, 3, 12))
    };
    make_m1(seed, Tier::T1, Topic::Linear, subfamily, &wrap(&body), note)
}

fn t1_one_step(rng: &mut Rng, max_n: i64) -> (&'static str, String, Option<&'static str>) {
    let a = rng.nonzero_i64(-max_n, max_n);
    let b = rng.range_i64(-max_n, max_n);
    (
        "linear_one_step",
        format!("{}={b}", linear(1, a, "x")),
        None,
    )
}

fn t1_two_step(rng: &mut Rng, max_n: i64) -> (&'static str, String, Option<&'static str>) {
    let a = rng.range_i64(2, (max_n / 2).max(4));
    let b = rng.nonzero_i64(-max_n, max_n);
    let c = if rng.chance(40) {
        0
    } else {
        rng.range_i64(-max_n, max_n)
    };
    (
        "linear_two_step",
        format!("{}={c}", linear(a, b, "x")),
        None,
    )
}

fn t1_both_sides(rng: &mut Rng, max_n: i64) -> (&'static str, String, Option<&'static str>) {
    let a = rng.nonzero_i64(-max_n, max_n);
    let mut c = rng.nonzero_i64(-max_n, max_n);
    if c == a {
        c = if a > 0 { -a } else { a + 2 };
    }
    let b = rng.nonzero_i64(-max_n, max_n);
    let d = rng.range_i64(-max_n, max_n);
    (
        "linear_both_sides",
        format!("{}={}", linear(a, b, "x"), linear(c, d, "x")),
        None,
    )
}

fn t1_distributive(rng: &mut Rng, max_n: i64) -> (&'static str, String, Option<&'static str>) {
    let a = rng.range_i64(2, max_n.max(3));
    let b = rng.nonzero_i64(-4, 5);
    let c = rng.nonzero_i64(-max_n, max_n);
    let d = rng.range_i64(2, max_n.max(3));
    let mut e = rng.nonzero_i64(-4, 5);
    if a * b == d * e {
        e = -e;
    }
    let f = rng.nonzero_i64(-max_n, max_n);
    (
        "linear_distributive",
        format!("{a}*({})={d}*({})", linear(b, c, "x"), linear(e, f, "x")),
        None,
    )
}

fn t1_fractional_or_edge(
    rng: &mut Rng,
    max_n: i64,
) -> (&'static str, String, Option<&'static str>) {
    let roll = rng.range_usize(0, 9);
    let a = rng.range_i64(2, max_n.max(4));
    let b = rng.nonzero_i64(-max_n, max_n);
    if roll == 0 {
        let lhs = linear(a, b, "x");
        return ("linear_identity", format!("{lhs}={lhs}"), Some("identity"));
    }
    if roll == 1 {
        let shift = rng.range_i64(1, 7);
        let lhs = linear(a, b, "x");
        let rhs = linear(a, b + shift, "x");
        return (
            "linear_no_solution",
            format!("{lhs}={rhs}"),
            Some("no-solution"),
        );
    }
    let d = rng.range_i64(2, 7);
    let rhs = rng.nonzero_i64(-max_n, max_n);
    let lhs = frac(&linear(a, b, "x"), &d.to_string());
    ("linear_fractional", format!("{lhs}={rhs}"), None)
}

/// Generates `T2` (`1_000..=9_999`): quadratic equations in `x`.
#[must_use]
pub fn generate_t2(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T2);
    let max_r = scaled_bound(progress, 4, 12);
    let (subfamily, body, note) = if progress < 0.28 {
        t2_monic_int_roots(&mut rng, max_r)
    } else if progress < 0.52 {
        t2_rational_roots(&mut rng, scaled_bound(progress, 3, 7))
    } else if progress < 0.74 {
        t2_irrational_roots(&mut rng, scaled_bound(progress, 3, 8))
    } else if progress < 0.86 {
        t2_no_real_roots(&mut rng, scaled_bound(progress, 2, 7))
    } else {
        t2_unnormalized(&mut rng, scaled_bound(progress, 3, 9))
    };
    make_m1(
        seed,
        Tier::T2,
        Topic::Quadratic,
        subfamily,
        &wrap(&body),
        note,
    )
}

fn t2_monic_int_roots(rng: &mut Rng, max_r: i64) -> (&'static str, String, Option<&'static str>) {
    let r1 = rng.nonzero_i64(-max_r, max_r);
    let r2 = rng.nonzero_i64(-max_r, max_r);
    let b = -(r1 + r2);
    let c = r1 * r2;
    (
        "quad_monic_int",
        format!("{}=0", quadratic(1, b, c, "x")),
        None,
    )
}

fn t2_rational_roots(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    let p1 = rng.range_i64(2, 5);
    let q1 = rng.nonzero_i64(-max_c, max_c);
    let p2 = rng.range_i64(1, 4);
    let q2 = rng.nonzero_i64(-max_c, max_c);
    let a = p1 * p2;
    let b = -(p1 * q2 + p2 * q1);
    let c = q1 * q2;
    (
        "quad_rational_roots",
        format!("{}=0", quadratic(a, b, c, "x")),
        None,
    )
}

fn t2_irrational_roots(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    let a = rng.range_i64(1, 3);
    let b = rng.nonzero_i64(-max_c, max_c);
    // Pick negative c so discriminant b^2 - 4ac > 0 and usually non-square.
    let mut c = -rng.range_i64(1, max_c);
    let disc = b * b - 4 * a * c;
    let root = (disc as f64).sqrt().round() as i64;
    if root * root == disc {
        c -= 1;
    }
    (
        "quad_irrational_surd",
        format!("{}=0", quadratic(a, b, c, "x")),
        None,
    )
}

fn t2_no_real_roots(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    let a = rng.range_i64(1, 4);
    let b = rng.range_i64(-max_c, max_c);
    let min_c = (b * b) / (4 * a) + 1;
    let c = min_c + rng.range_i64(0, 4);
    (
        "quad_negative_disc",
        format!("{}=0", quadratic(a, b, c, "x")),
        Some("no-solution"),
    )
}

fn t2_unnormalized(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    let r1 = rng.nonzero_i64(-max_c, max_c);
    let r2 = rng.nonzero_i64(-max_c, max_c);
    let a = rng.range_i64(2, 4);
    let d = rng.nonzero_i64(-max_c, max_c);
    let e = rng.nonzero_i64(-max_c, max_c);
    let b = d - a * (r1 + r2);
    let c = e + a * r1 * r2;
    let rhs = linear(d, e, "x");
    (
        "quad_unnormalized",
        format!("{}={rhs}", quadratic(a, b, c, "x")),
        None,
    )
}

fn make_m1(
    seed: u64,
    tier: Tier,
    topic: Topic,
    subfamily: &'static str,
    protocol: &str,
    notes: Option<&'static str>,
) -> GeneratedProblem {
    GeneratedProblem {
        seed,
        tier,
        difficulty_score: difficulty_score(seed),
        topic,
        subfamily,
        protocol: protocol.to_owned(),
        opts: ProblemOpts::default(),
        notes,
    }
}
