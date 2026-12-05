//! M2 `T4` (`100_000..=999_999`) generators: inequalities, parametric, and linear systems.

use crate::fmt_expr::{frac, lin2, lin3, linear, poly_desc, quadratic, wrap};
use crate::rng::{Rng, scaled_bound};
use crate::{GeneratedProblem, ProblemOpts, Tier, Topic, difficulty_score};

const SALT_T4: u64 = 0x2002_5e57_0005_0005;
const INEQ_OPS: &[&str] = &["<", "<=", ">", ">="];

/// Generates `T4` (`100_000..=999_999`): M2 inequalities, parametric, and linear systems.
#[must_use]
pub fn generate_t4(seed: u64, progress: f64) -> GeneratedProblem {
    if progress < 0.64 {
        generate_inequalities(seed, progress / 0.64)
    } else if progress < 0.78 {
        generate_parametric(seed, (progress - 0.64) / 0.14)
    } else {
        generate_systems(seed, (progress - 0.78) / 0.22)
    }
}

/// Generates focused M2 linear, polynomial, rational, abs & transcendental inequalities.
#[must_use]
pub fn generate_inequalities(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T4);
    let max_c = scaled_bound(progress, 3, 7);
    let op = *rng.pick(INEQ_OPS).unwrap_or(&"<=");
    let (subfamily, body) = if progress < 0.25 {
        t4_linear_ineq(&mut rng, max_c, op)
    } else if progress < 0.55 {
        t4_poly_ineq(&mut rng, max_c, op)
    } else if progress < 0.78 {
        t4_rational_ineq(&mut rng, max_c, op)
    } else {
        t4_abs_trans_ineq(&mut rng, max_c, op)
    };
    make_t4(
        seed,
        Topic::Inequalities,
        subfamily,
        wrap(&body),
        ProblemOpts::default(),
        None,
    )
}

fn t4_linear_ineq(rng: &mut Rng, max_c: i64, op: &str) -> (&'static str, String) {
    let a = rng.nonzero_i64(-max_c, max_c);
    let mut c = rng.nonzero_i64(-max_c, max_c);
    if c == a {
        c = a + 2;
    }
    let b = rng.range_i64(-max_c, max_c);
    let d = rng.range_i64(-max_c, max_c);
    (
        "ineq_linear",
        format!("{}{op}{}", linear(a, b, "x"), linear(c, d, "x")),
    )
}

fn t4_poly_ineq(rng: &mut Rng, max_c: i64, op: &str) -> (&'static str, String) {
    let cap = max_c.min(5);
    let r1 = rng.range_i64(-cap, 0);
    let r2 = r1 + rng.range_i64(1, cap.max(2));
    if rng.chance(35) {
        let r3 = r2 + rng.range_i64(1, 3);
        let c2 = -(r1 + r2 + r3);
        let c1 = r1 * r2 + r1 * r3 + r2 * r3;
        let c0 = -(r1 * r2 * r3);
        let poly = poly_desc(&[1, c2, c1, c0], "x");
        ("ineq_cubic", format!("{poly}{op}0"))
    } else {
        let poly = quadratic(1, -(r1 + r2), r1 * r2, "x");
        ("ineq_quadratic", format!("{poly}{op}0"))
    }
}

fn t4_rational_ineq(rng: &mut Rng, max_c: i64, op: &str) -> (&'static str, String) {
    let r1 = rng.nonzero_i64(-max_c, max_c);
    let mut r2 = rng.nonzero_i64(-max_c, max_c);
    if r2 == r1 {
        r2 = -r1;
    }
    let num = linear(1, -r1, "x");
    let den = linear(1, -r2, "x");
    if rng.chance(40) {
        let k = rng.range_i64(1, 3);
        ("ineq_rational_rhs", format!("{}{op}{k}", frac(&num, &den)))
    } else {
        ("ineq_rational_zero", format!("{}{op}0", frac(&num, &den)))
    }
}

fn t4_abs_trans_ineq(rng: &mut Rng, max_c: i64, op: &str) -> (&'static str, String) {
    match rng.range_usize(0, 2) {
        0 => {
            let a = rng.range_i64(1, 3);
            let b = rng.nonzero_i64(-max_c, max_c);
            let c = rng.range_i64(1, max_c);
            ("ineq_abs", format!("abs({{{}}}){op}{c}", linear(a, b, "x")))
        }
        1 => {
            let bases = [2_i64, 3, 5];
            let base = *rng.pick(&bases).unwrap_or(&2);
            let rhs = base.pow(rng.range_i64(1, 3) as u32);
            ("ineq_exponential", format!("{base}^x{op}{rhs}"))
        }
        _ => {
            let bases = [2_i64, 3];
            let base = *rng.pick(&bases).unwrap_or(&2);
            let rhs = rng.range_i64(1, 3);
            ("ineq_log", format!("log({{x}},{{{base}}}){op}{rhs}"))
        }
    }
}

/// Generates focused M2 parametric equations and inequalities (`target_var = x`).
#[must_use]
pub fn generate_parametric(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T4 ^ 0x4242_0001);
    let bound = scaled_bound(progress, 2, 6);
    let c = rng.nonzero_i64(-bound, bound);
    let (subfamily, body) = match rng.range_usize(0, 3) {
        0 => (
            "param_linear_eq",
            format!("a*x+{}={}", c.abs(), rng.range_i64(-4, 4)),
        ),
        1 => (
            "param_quadratic_eq",
            format!("x^2+a*x+{}=0", rng.range_i64(1, 4)),
        ),
        2 => ("param_linear_ineq", format!("a*x>{c}")),
        _ => ("param_quad_ineq", "x^2>a".to_owned()),
    };
    let opts = ProblemOpts {
        target_var: Some("x".to_owned()),
        ..ProblemOpts::default()
    };
    make_t4(seed, Topic::Parametric, subfamily, wrap(&body), opts, None)
}

/// Generates focused M2 2x2 and 3x3 numeric & degenerate linear systems.
#[must_use]
pub fn generate_systems(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T4 ^ 0x9999_0002);
    let max_c = scaled_bound(progress, 3, 6);
    if progress < 0.55 {
        t4_system_2x2(seed, &mut rng, max_c)
    } else {
        t4_system_3x3(seed, &mut rng, max_c)
    }
}

fn t4_system_2x2(seed: u64, rng: &mut Rng, max_c: i64) -> GeneratedProblem {
    let a = rng.range_i64(1, 4);
    let b = rng.nonzero_i64(-4, 4);
    let opts = ProblemOpts {
        system_vars: Some(vec!["x".to_owned(), "y".to_owned()]),
        ..ProblemOpts::default()
    };
    if let Some(edge) = t4_system_2x2_edge(seed, rng, a, b, &opts) {
        return edge;
    }
    let x0 = rng.range_i64(-max_c, max_c);
    let y0 = rng.range_i64(-max_c, max_c);
    let k = rng.nonzero_i64(-3, 3);
    // [[1, k], [a, a*k + 1]] has determinant +1.
    let (a1, b1) = (1, k);
    let (a2, b2) = (a, a * k + 1);
    let r1 = a1 * x0 + b1 * y0;
    let r2 = a2 * x0 + b2 * y0;
    let body = format!(
        "system({{=({{{}}},{{{r1}}})}},{{=({{{}}},{{{r2}}})}})",
        lin2(a1, b1),
        lin2(a2, b2)
    );
    make_t4(
        seed,
        Topic::Systems,
        "sys_2x2_unique",
        wrap(&body),
        opts,
        None,
    )
}

fn t4_system_2x2_edge(
    seed: u64,
    rng: &mut Rng,
    a: i64,
    b: i64,
    opts: &ProblemOpts,
) -> Option<GeneratedProblem> {
    if rng.chance(14) {
        let r1 = rng.range_i64(1, 5);
        let r2 = rng.range_i64(1, 5);
        let body = format!("system({{=({{a*x+y}},{{{r1}}})}},{{=({{x+y}},{{{r2}}})}})");
        return Some(make_t4(
            seed,
            Topic::Systems,
            "sys_2x2_parametric",
            wrap(&body),
            opts.clone(),
            None,
        ));
    }
    if rng.chance(12) {
        let r1 = rng.range_i64(-5, 5);
        let r2 = r1 + rng.range_i64(1, 4);
        let eq = lin2(a, b);
        let body = format!("system({{=({{{eq}}},{{{r1}}})}},{{=({{{eq}}},{{{r2}}})}})");
        return Some(make_t4(
            seed,
            Topic::Systems,
            "sys_2x2_inconsistent",
            wrap(&body),
            opts.clone(),
            Some("no-solution"),
        ));
    }
    if rng.chance(12) {
        let r1 = rng.range_i64(-5, 5);
        let body = format!(
            "system({{=({{{}}},{{{r1}}})}},{{=({{{}}},{{{}}})}})",
            lin2(a, b),
            lin2(2 * a, 2 * b),
            2 * r1
        );
        return Some(make_t4(
            seed,
            Topic::Systems,
            "sys_2x2_underdetermined",
            wrap(&body),
            opts.clone(),
            Some("underdetermined"),
        ));
    }
    None
}

fn t4_system_3x3(seed: u64, rng: &mut Rng, max_c: i64) -> GeneratedProblem {
    let opts = ProblemOpts {
        system_vars: Some(vec!["x".to_owned(), "y".to_owned(), "z".to_owned()]),
        ..ProblemOpts::default()
    };
    if let Some(edge) = t4_system_3x3_edge(seed, rng, &opts) {
        return edge;
    }
    let x0 = rng.range_i64(-max_c, max_c);
    let y0 = rng.range_i64(-max_c, max_c);
    let z0 = rng.range_i64(-max_c, max_c);
    let k1 = rng.nonzero_i64(-2, 2);
    let k2 = rng.nonzero_i64(-2, 2);
    // Row-reduced diagonal [1, 1, 1] -> determinant +1.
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
    make_t4(
        seed,
        Topic::Systems,
        "sys_3x3_unique",
        wrap(&body),
        opts,
        None,
    )
}

fn t4_system_3x3_edge(seed: u64, rng: &mut Rng, opts: &ProblemOpts) -> Option<GeneratedProblem> {
    if rng.chance(10) {
        let r1 = rng.range_i64(1, 5);
        let body = format!(
            "system({{=({{x+y+z}},{{{r1}}})}},{{=({{x+y+z}},{{{}}})}},{{=({{x-y}},{{1}})}})",
            r1 + 1
        );
        return Some(make_t4(
            seed,
            Topic::Systems,
            "sys_3x3_inconsistent",
            wrap(&body),
            opts.clone(),
            Some("no-solution"),
        ));
    }
    if rng.chance(10) {
        let r1 = rng.range_i64(1, 5);
        let body = format!(
            "system({{=({{x+y+z}},{{{r1}}})}},{{=({{2*x+2*y+2*z}},{{{}}})}},{{=({{x-y}},{{1}})}})",
            2 * r1
        );
        return Some(make_t4(
            seed,
            Topic::Systems,
            "sys_3x3_underdetermined",
            wrap(&body),
            opts.clone(),
            Some("underdetermined"),
        ));
    }
    None
}

fn make_t4(
    seed: u64,
    topic: Topic,
    subfamily: &'static str,
    protocol: String,
    opts: ProblemOpts,
    notes: Option<&'static str>,
) -> GeneratedProblem {
    GeneratedProblem {
        seed,
        tier: Tier::T4,
        difficulty_score: difficulty_score(seed),
        topic,
        subfamily,
        protocol,
        opts,
        notes,
    }
}
