//! M2 `T3` (`10_000..=99_999`) generators: polynomials and algebra equations.

use crate::fmt_expr::{frac, linear, paren_linear, poly_desc, quadratic, wrap};
use crate::rng::{Rng, scaled_bound};
use crate::{GeneratedProblem, ProblemOpts, Tier, Topic, difficulty_score};

const SALT_T3: u64 = 0x2002_a16e_0004_0004;

/// Generates `T3` (`10_000..=99_999`): M2 polynomials and algebra equations.
#[must_use]
pub fn generate_t3(seed: u64, progress: f64) -> GeneratedProblem {
    if progress < 0.46 {
        generate_polynomials(seed, progress / 0.46)
    } else {
        generate_algebra_equations(seed, (progress - 0.46) / 0.54)
    }
}

/// Generates focused M2 polynomial and rational expression problems.
#[must_use]
pub fn generate_polynomials(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T3);
    let max_c = scaled_bound(progress, 3, 7);
    let (subfamily, body) = if progress < 0.35 {
        t3_poly_expand(&mut rng, max_c)
    } else if progress < 0.70 {
        t3_poly_factor(&mut rng, max_c)
    } else {
        t3_rational_simplify(&mut rng, max_c)
    };
    make_t3(seed, Topic::Polynomials, subfamily, wrap(&body), None)
}

/// Generates focused M2 higher-degree, rational, radical, abs, exp & log equations.
#[must_use]
pub fn generate_algebra_equations(seed: u64, progress: f64) -> GeneratedProblem {
    let mut rng = Rng::new(seed, SALT_T3 ^ 0x55aa_1234);
    let max_c = scaled_bound(progress, 3, 7);
    let (subfamily, body, note) = if progress < 0.25 {
        t3_higher_poly_eq(&mut rng, max_c)
    } else if progress < 0.46 {
        t3_rational_eq(&mut rng, max_c)
    } else if progress < 0.66 {
        t3_radical_eq(&mut rng, max_c)
    } else if progress < 0.83 {
        t3_abs_eq(&mut rng, max_c)
    } else {
        t3_exp_log_eq(&mut rng, max_c)
    };
    make_t3(seed, Topic::AlgebraEquations, subfamily, wrap(&body), note)
}

fn t3_poly_expand(rng: &mut Rng, max_c: i64) -> (&'static str, String) {
    let a = rng.range_i64(1, 3);
    let b = rng.nonzero_i64(-max_c, max_c);
    let c = rng.range_i64(1, 3);
    let d = rng.nonzero_i64(-max_c, max_c);
    if rng.chance(35) {
        ("poly_expand_square", format!("({})^2", linear(a, b, "x")))
    } else {
        let lhs = linear(a, b, "x");
        let rhs = linear(c, d, "x");
        ("poly_expand_product", format!("({lhs})*({rhs})"))
    }
}

fn t3_poly_factor(rng: &mut Rng, max_c: i64) -> (&'static str, String) {
    let r1 = rng.nonzero_i64(-max_c, max_c);
    let r2 = rng.nonzero_i64(-max_c, max_c);
    if rng.chance(30) {
        let k = rng.range_i64(2, max_c.max(3));
        ("poly_factor_diff_squares", quadratic(1, 0, -(k * k), "x"))
    } else {
        let a = rng.range_i64(1, 2);
        let b = -a * (r1 + r2);
        let c = a * r1 * r2;
        ("poly_factor_quadratic", quadratic(a, b, c, "x"))
    }
}

fn t3_rational_simplify(rng: &mut Rng, max_c: i64) -> (&'static str, String) {
    let r1 = rng.nonzero_i64(-max_c, max_c);
    let r2 = rng.nonzero_i64(-max_c, max_c);
    let mut r3 = rng.nonzero_i64(-max_c, max_c);
    if r3 == r2 {
        r3 = -r2;
    }
    let num = quadratic(1, -(r1 + r2), r1 * r2, "x");
    let den = quadratic(1, -(r1 + r3), r1 * r3, "x");
    ("rational_simplify", frac(&num, &den))
}

fn t3_higher_poly_eq(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    let cap = max_c.min(5);
    if rng.chance(45) {
        let r1 = rng.range_i64(1, cap.max(2));
        let r2 = rng.range_i64(1, cap.max(2));
        let b = -(r1 * r1 + r2 * r2);
        let c = r1 * r1 * r2 * r2;
        let poly = poly_desc(&[1, 0, b, 0, c], "x");
        ("eq_biquadratic", format!("{poly}=0"), None)
    } else {
        let r1 = rng.range_i64(-cap, cap);
        let r2 = rng.nonzero_i64(-cap, cap);
        let r3 = rng.nonzero_i64(-cap, cap);
        let c2 = -(r1 + r2 + r3);
        let c1 = r1 * r2 + r1 * r3 + r2 * r3;
        let c0 = -(r1 * r2 * r3);
        let poly = poly_desc(&[1, c2, c1, c0], "x");
        ("eq_cubic_factored", format!("{poly}=0"), None)
    }
}

fn t3_rational_eq(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    let pole = rng.nonzero_i64(-max_c, max_c);
    if rng.chance(15) {
        let lin = linear(1, -pole, "x");
        let body = format!("{}=0", frac(&lin, &lin));
        return ("eq_rational_pole_trap", body, Some("no-solution"));
    }
    let a = rng.range_i64(1, 4);
    let mut b = rng.nonzero_i64(-max_c, max_c);
    if a * pole + b == 0 {
        b += if b >= 0 { 1 } else { -1 };
    }
    let mut d = rng.nonzero_i64(-4, 4);
    if d == a {
        d = a + 1;
    }
    let lhs = frac(&linear(a, b, "x"), &linear(1, -pole, "x"));
    ("eq_rational", format!("{lhs}={d}"), None)
}

fn t3_radical_eq(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    if rng.chance(15) {
        let b = rng.range_i64(1, max_c);
        let neg = -rng.range_i64(1, 5);
        let body = format!("root2({{{}}})={neg}", linear(1, b, "x"));
        return ("eq_radical_neg_rhs", body, Some("no-solution"));
    }
    if rng.chance(45) {
        let k = rng.range_i64(1, max_c);
        let m = rng.range_i64(-3, 2);
        let body = format!("root2({{{}}})={}", linear(1, k, "x"), linear(1, m, "x"));
        return ("eq_radical_linear_rhs", body, Some("extraneous-root"));
    }
    let a = rng.range_i64(1, 3);
    let b = rng.range_i64(-max_c, max_c);
    let rhs = rng.range_i64(1, 6);
    let body = format!("root2({{{}}})={rhs}", linear(a, b, "x"));
    ("eq_radical_basic", body, None)
}

fn t3_abs_eq(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    let a = rng.range_i64(1, 3);
    let b = rng.nonzero_i64(-max_c, max_c);
    if rng.chance(15) {
        let neg = -rng.range_i64(1, 5);
        let body = format!("abs({{{}}})={neg}", linear(a, b, "x"));
        return ("eq_abs_neg_rhs", body, Some("no-solution"));
    }
    if rng.chance(45) {
        let c = rng.range_i64(1, 3);
        let d = rng.nonzero_i64(-max_c, max_c);
        let body = format!(
            "abs({{{}}})=abs({{{}}})",
            linear(a, b, "x"),
            linear(c, d, "x")
        );
        return ("eq_abs_two_sides", body, None);
    }
    let rhs = rng.range_i64(0, max_c);
    let body = format!("abs({{{}}})={rhs}", linear(a, b, "x"));
    ("eq_abs_basic", body, None)
}

fn t3_exp_log_eq(rng: &mut Rng, max_c: i64) -> (&'static str, String, Option<&'static str>) {
    match rng.range_usize(0, 2) {
        0 => {
            let bases = [2_i64, 3, 5];
            let base = *rng.pick(&bases).unwrap_or(&2);
            let exp = rng.range_i64(1, 3);
            let rhs = base.pow(exp as u32);
            let shift = rng.range_i64(-3, 3);
            let body = format!("{base}^{}={rhs}", paren_linear(1, shift, "x"));
            ("eq_exponential", body, None)
        }
        1 => {
            let a = rng.range_i64(1, 3);
            let b = rng.range_i64(-max_c, max_c);
            let rhs = rng.range_i64(0, 3);
            let body = format!("ln({{{}}})={rhs}", linear(a, b, "x"));
            ("eq_ln", body, None)
        }
        _ => {
            let bases = [2_i64, 3, 5];
            let base = *rng.pick(&bases).unwrap_or(&2);
            let b = rng.range_i64(-max_c, max_c);
            let rhs = rng.range_i64(1, 3);
            let body = format!("log({{{}}},{{{base}}})={rhs}", linear(1, b, "x"));
            ("eq_log_base", body, None)
        }
    }
}

fn make_t3(
    seed: u64,
    topic: Topic,
    subfamily: &'static str,
    protocol: String,
    notes: Option<&'static str>,
) -> GeneratedProblem {
    GeneratedProblem {
        seed,
        tier: Tier::T3,
        difficulty_score: difficulty_score(seed),
        topic,
        subfamily,
        protocol,
        opts: ProblemOpts::default(),
        notes,
    }
}
