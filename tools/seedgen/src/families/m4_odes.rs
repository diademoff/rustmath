//! `T7` M4 ordinary-differential-equation families with independent planted truth.
//!
//! Every probe, singular value, and excluded value below is derived from
//! integer generator parameters with plain `f64` arithmetic; nothing here
//! calls the solver, parser, or verifier.

use std::collections::BTreeMap;

use math_core::MethodId;
use math_core::ast::OdeForm;

use crate::families::helpers::VARS_NONE;
use crate::fmt_expr::{linear, wrap};
use crate::registry::{FamilySpec, GenCtx, Tag};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{ProblemOpts, Tier, Topic};

/// All `T7` ODE families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m4_ode_first_ivp",
        tier: Tier::T7,
        topic: Topic::Odes,
        difficulty_weight: 10,
        expected_methods: &[MethodId::OdeFirstOrder],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_first_ivp,
    },
    FamilySpec {
        id: "m4_ode_first_classes",
        tier: Tier::T7,
        topic: Topic::Odes,
        difficulty_weight: 20,
        expected_methods: &[MethodId::OdeFirstOrder],
        tags: &[Tag::BoundedSpace],
        allowed_vars: VARS_NONE,
        build: build_first_classes,
    },
    FamilySpec {
        id: "m4_ode_second_homog",
        tier: Tier::T7,
        topic: Topic::Odes,
        difficulty_weight: 30,
        expected_methods: &[MethodId::OdeSecondOrder],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_second_homog,
    },
    FamilySpec {
        id: "m4_ode_second_forced",
        tier: Tier::T7,
        topic: Topic::Odes,
        difficulty_weight: 40,
        expected_methods: &[MethodId::OdeSecondOrder],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_second_forced,
    },
    FamilySpec {
        id: "m4_ode_cauchy_euler",
        tier: Tier::T7,
        topic: Topic::Odes,
        difficulty_weight: 35,
        expected_methods: &[MethodId::OdeSecondOrder],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_cauchy_euler,
    },
    FamilySpec {
        id: "m4_ode_higher_order",
        tier: Tier::T7,
        topic: Topic::Odes,
        difficulty_weight: 45,
        expected_methods: &[MethodId::OdeSecondOrder],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_higher_order,
    },
    FamilySpec {
        id: "m4_ode_system_2x2",
        tier: Tier::T7,
        topic: Topic::Odes,
        difficulty_weight: 50,
        expected_methods: &[MethodId::OdeSystem],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_system,
    },
    FamilySpec {
        id: "m4_laplace_direct",
        tier: Tier::T7,
        topic: Topic::Odes,
        difficulty_weight: 30,
        expected_methods: &[MethodId::LaplaceTransform],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_laplace_direct,
    },
    FamilySpec {
        id: "m4_laplace_inverse",
        tier: Tier::T7,
        topic: Topic::Odes,
        difficulty_weight: 30,
        expected_methods: &[MethodId::InverseLaplace],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_laplace_inverse,
    },
];

/// Probe abscissae shared by every IVP family.
const PROBE_X: [f64; 3] = [0.5, 1.0, 1.5];

/// Boxed closed-form probe evaluator.
type PointFn = Box<dyn Fn(f64) -> f64>;

fn deriv1() -> String {
    "derivation_diff({x},{y})".to_owned()
}

fn deriv2() -> String {
    "nderivation_diff({x},{2},{y})".to_owned()
}

/// Formats an equation row `{=({left},{right})}` for `system(...)` protocols.
fn eq_row(left: &str, right: &str) -> String {
    format!("{{=({{{left}}},{{{right}}})}}")
}

/// Formats a one-equation IVP system protocol from an equation and IC rows.
fn ivp_system(left: &str, right: &str, rows: &[String]) -> String {
    let mut out = String::from("system(");
    out.push_str(&eq_row(left, right));
    for row in rows {
        out.push(',');
        out.push_str(row);
    }
    out.push(')');
    out
}

/// Formats an initial-value row `{=({function({y},{0})},{value})}`.
fn ic_row(value: String) -> String {
    format!("{{=({{function({{y}},{{0}})}},{{{value}}})}}")
}

/// Formats a slope initial-value row `{=({eval_expr({y},{1},{0})},{value})}`.
fn slope_row(value: String) -> String {
    format!("{{=({{eval_expr({{y}},{{1}},{{0}})}},{{{value}}})}}")
}

fn ode_case(
    protocol: String,
    form: OdeForm,
    point: impl Fn(f64) -> f64,
    singular: Vec<f64>,
    excluded: Vec<f64>,
) -> BuiltCase {
    BuiltCase {
        protocol,
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Ode),
        truth: PlantedTruth::OdeExpect {
            form,
            probes: PROBE_X.iter().map(|&x| (x, point(x))).collect(),
            singular,
            excluded,
        },
        var: None,
        notes: None,
    }
}

fn coeff_y(a: i64) -> String {
    match a {
        1 => "y".to_owned(),
        -1 => "-y".to_owned(),
        _ => format!("{a}*y"),
    }
}

/// Formats `base` followed by a signed `term` without doubling the sign.
fn sub(base: i64, term: &str) -> String {
    if term.starts_with('-') {
        format!("{base}{term}")
    } else {
        format!("{base}+{term}")
    }
}

fn build_first_ivp(ctx: &mut GenCtx) -> BuiltCase {
    let index = ctx.local_seed / 3;
    let (rhs, point, init, singular, excluded): (String, PointFn, i64, Vec<f64>, Vec<f64>) =
        match ctx.local_seed % 3 {
            0 => {
                let mag = 1 + (index % 4) as i64;
                let a = if index % 8 < 4 { mag } else { -mag };
                let bmag = 1 + (index / 8 % 3) as i64;
                let b = if (index / 24).is_multiple_of(2) {
                    bmag
                } else {
                    -bmag
                };
                let point = Box::new(move |x: f64| b as f64 * (a as f64 * x).exp());
                // Separated solutions report the divided-out root in both lists.
                (coeff_y(a), point, b, vec![0.0], vec![0.0])
            }
            1 => {
                let amag = 1 + (index % 3) as i64;
                let a = if index % 6 < 3 { amag } else { -amag };
                let b = (index / 6 % 5) as i64 - 2;
                let c = (index / 30 % 5) as i64 - 2;
                let point =
                    Box::new(move |x: f64| a as f64 * x * x / 2.0 + b as f64 * x + c as f64);
                (linear(a, b, "x"), point, c, Vec::new(), Vec::new())
            }
            _ => {
                let p = 1 + (index % 3) as i64;
                let k = (index / 3 % 5) as i64 - 2;
                let c = (index / 15 % 5) as i64 - 2;
                let point = Box::new(move |x: f64| {
                    k as f64 / p as f64 + (c as f64 - k as f64 / p as f64) * (-p as f64 * x).exp()
                });
                // A zero constant term degenerates to separable form with a singular root.
                let zero = if k == 0 { vec![0.0] } else { Vec::new() };
                (sub(k, &coeff_y(-p)), point, c, zero.clone(), zero)
            }
        };
    let protocol = ivp_system(&deriv1(), &rhs, &[ic_row(init.to_string())]);
    ode_case(protocol, OdeForm::Particular, point, singular, excluded)
}

fn build_first_classes(ctx: &mut GenCtx) -> BuiltCase {
    let index = ctx.local_seed / 3;
    let (equation, form, singular, excluded) = match ctx.local_seed % 3 {
        0 => {
            let p = 1 + (index % 6) as i64;
            let shift = index / 6 % 4;
            // Distribute the shift: no parentheses may directly follow `=`.
            let rhs = if shift == 0 {
                "x*y^2".to_owned()
            } else {
                format!("x*y^2+{shift}*y^2")
            };
            (
                format!("{}+{}={rhs}", deriv1(), coeff_y(p)),
                OdeForm::Explicit,
                vec![0.0],
                Vec::new(),
            )
        }
        1 => {
            let shape = match index % 3 {
                0 => "y/x+x/y".to_owned(),
                1 => "x/y+y/x".to_owned(),
                _ => "y/x+y^2/x^2".to_owned(),
            };
            (
                format!("{}={shape}", deriv1()),
                OdeForm::Implicit,
                Vec::new(),
                vec![0.0],
            )
        }
        _ => {
            let shape = match index % 6 {
                0 => "2*x*y+x^2*derivation_diff({x},{y})=0".to_owned(),
                1 => "y+x*derivation_diff({x},{y})=0".to_owned(),
                2 => "2*x+2*y*derivation_diff({x},{y})=0".to_owned(),
                3 => "y^2+2*x*y*derivation_diff({x},{y})=0".to_owned(),
                4 => "x+y*derivation_diff({x},{y})=0".to_owned(),
                _ => "2*x*y+(x^2+1)*derivation_diff({x},{y})=0".to_owned(),
            };
            (shape, OdeForm::Implicit, Vec::new(), Vec::new())
        }
    };
    BuiltCase {
        protocol: wrap(&equation),
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Ode),
        truth: PlantedTruth::OdeExpect {
            form,
            probes: Vec::new(),
            singular,
            excluded,
        },
        var: None,
        notes: None,
    }
}

fn build_second_homog(ctx: &mut GenCtx) -> BuiltCase {
    let index = ctx.local_seed;
    let catalog: [(i64, i64); 6] = [(0, -1), (0, 1), (-3, 2), (2, 1), (0, 4), (2, 5)];
    let (b, c) = catalog[(index % 6) as usize];
    // Second-order IVP constants must be literal non-negative integers.
    let p = (index / 6 % 5) as i64;
    let q = (index / 30 % 5) as i64;
    let mut lhs = deriv2();
    if b != 0 {
        lhs.push_str(if b > 0 { "+" } else { "-" });
        lhs.push_str(&format!("{}*{}", b.abs(), deriv1()));
    }
    lhs.push_str(if c > 0 { "+" } else { "-" });
    lhs.push_str(&format!("{}*y", c.abs()));
    let point = move |x: f64| second_homog_point(b, c, p, q, x);
    let protocol = ivp_system(
        &lhs,
        "0",
        &[ic_row(p.to_string()), slope_row(q.to_string())],
    );
    ode_case(protocol, OdeForm::Particular, point, Vec::new(), Vec::new())
}

fn second_homog_point(b: i64, c: i64, p: i64, q: i64, x: f64) -> f64 {
    let (p, q) = (p as f64, q as f64);
    match (b, c) {
        (0, -1) => {
            let (a, d) = ((p + q) / 2.0, (p - q) / 2.0);
            a * x.exp() + d * (-x).exp()
        }
        (0, 1) => p * x.cos() + q * x.sin(),
        (-3, 2) => {
            let (a, d) = (2.0 * p - q, q - p);
            a * x.exp() + d * (2.0 * x).exp()
        }
        (2, 1) => (p + (q + p) * x) * (-x).exp(),
        (0, 4) => p * (2.0 * x).cos() + q / 2.0 * (2.0 * x).sin(),
        _ => {
            let (a, d) = (p, (q + p) / 2.0);
            (-x).exp() * (a * (2.0 * x).cos() + d * (2.0 * x).sin())
        }
    }
}

fn build_second_forced(ctx: &mut GenCtx) -> BuiltCase {
    let index = ctx.local_seed / 2;
    if ctx.local_seed.is_multiple_of(2) {
        let m = 1 + (index % 3) as i64;
        let p = (index / 3 % 5) as i64;
        let q = (index / 15 % 5) as i64;
        let denom = ((m + 1) * (m + 2)) as f64;
        let point = move |x: f64| x.powi(m as i32 + 2) / denom + q as f64 * x + p as f64;
        let protocol = ivp_system(
            &deriv2(),
            &format!("x^{m}"),
            &[ic_row(p.to_string()), slope_row(q.to_string())],
        );
        ode_case(protocol, OdeForm::Particular, point, Vec::new(), Vec::new())
    } else {
        let slot = index % 100;
        let op = slot % 4;
        let p = (slot / 4 % 5) as i64;
        let q = (slot / 20 % 5) as i64;
        let (forcing, operator, point): (String, &str, PointFn) = match op {
            0 => {
                let yp = move |x: f64| {
                    (x.sin() - x * x.cos()) / 2.0 + p as f64 * x.cos() + q as f64 * x.sin()
                };
                ("sin({x})".to_owned(), "+", Box::new(yp))
            }
            1 => {
                let yp = move |x: f64| x - x.sin() + p as f64 * x.cos() + q as f64 * x.sin();
                ("x".to_owned(), "+", Box::new(yp))
            }
            2 => {
                let (a, d) = (
                    (p as f64 + 3.0 + q as f64) / 2.0,
                    (p as f64 + 3.0 - q as f64) / 2.0,
                );
                let yp = move |x: f64| -x * x - 3.0 + a * x.exp() + d * (-x).exp();
                ("x^2+1".to_owned(), "-", Box::new(yp))
            }
            _ => {
                let yp = move |x: f64| x * x.sin() / 2.0 + p as f64 * x.cos() + q as f64 * x.sin();
                ("cos({x})".to_owned(), "+", Box::new(yp))
            }
        };
        let lhs = format!("{}{operator}y", deriv2());
        let protocol = ivp_system(
            &lhs,
            &forcing,
            &[ic_row(p.to_string()), slope_row(q.to_string())],
        );
        ode_case(protocol, OdeForm::Particular, point, Vec::new(), Vec::new())
    }
}

fn build_cauchy_euler(ctx: &mut GenCtx) -> BuiltCase {
    let b = 1 + (ctx.local_seed % 10) as i64;
    let c = 1 + ((ctx.local_seed / 10) % 10) as i64;
    let equation = format!(
        "x^2*nderivation_diff({{x}},{{2}},{{y}})-{b}*x*derivation_diff({{x}},{{y}})+{c}*y=0"
    );
    BuiltCase {
        protocol: wrap(&equation),
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Ode),
        truth: PlantedTruth::OdeExpect {
            form: OdeForm::Explicit,
            probes: Vec::new(),
            singular: Vec::new(),
            excluded: Vec::new(),
        },
        var: None,
        notes: None,
    }
}

fn build_higher_order(ctx: &mut GenCtx) -> BuiltCase {
    let r1 = 1 + (ctx.local_seed % 50) as i64;
    let r2 = 100;
    let r3 = 101;
    let s1 = r1 + r2 + r3;
    let s2 = r1 * r2 + r1 * r3 + r2 * r3;
    let s3 = r1 * r2 * r3;
    let equation = format!(
        "nderivation_diff({{x}},{{3}},{{y}})-{s1}*nderivation_diff({{x}},{{2}},{{y}})+{s2}*derivation_diff({{x}},{{y}})-{s3}*y=0"
    );
    BuiltCase {
        protocol: wrap(&equation),
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Ode),
        truth: PlantedTruth::OdeExpect {
            form: OdeForm::Explicit,
            probes: Vec::new(),
            singular: Vec::new(),
            excluded: Vec::new(),
        },
        var: None,
        notes: None,
    }
}

fn build_system(ctx: &mut GenCtx) -> BuiltCase {
    let first = (ctx.local_seed % 11) as i64 - 5;
    let second = ((ctx.local_seed / 11) % 11) as i64 - 5;
    let protocol = format!(
        "system({{=({{derivation_diff({{t}},{{x}})}},{{0}})}},{{=({{derivation_diff({{t}},{{y}})}},{{0}})}},{{=({{function({{x}},{{0}})}},{{{first}}})}},{{=({{function({{y}},{{0}})}},{{{second}}})}})"
    );
    let mut values = BTreeMap::new();
    values.insert("x", first as f64);
    values.insert("y", second as f64);
    BuiltCase {
        protocol,
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::SystemSolution),
        truth: PlantedTruth::SystemValues(values),
        var: None,
        notes: None,
    }
}

fn build_laplace_direct(ctx: &mut GenCtx) -> BuiltCase {
    let rate = (ctx.local_seed % 10) as i64 - 5;
    let power = 1 + ((ctx.local_seed / 10) % 5) as i64;
    let protocol = format!("{{laplace({{\\e^({rate}*t)*t^{power}}},{{t}},{{s}})}}");
    let factorial = (1..=power).product::<i64>() as f64;
    let pole = rate as f64;
    let probes = [pole + 1.5, pole + 2.5]
        .iter()
        .map(|&s| (s, factorial / (s - pole).powi((power + 1) as i32)))
        .collect();
    BuiltCase {
        protocol,
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExprEquivProbes(probes),
        var: Some("s"),
        notes: None,
    }
}

fn build_laplace_inverse(ctx: &mut GenCtx) -> BuiltCase {
    let first = 1 + (ctx.local_seed % 8) as i64;
    let second = first + 1 + ((ctx.local_seed / 8) % 5) as i64;
    let numerator = 1 + ((ctx.local_seed / 40) % 4) as i64;
    let protocol =
        format!("{{ilaplace({{(s+{numerator})/((s+{first})*(s+{second}))}},{{s}},{{t}})}}");
    let left = (numerator - first) as f64 / (second - first) as f64;
    let right = (numerator - second) as f64 / (first - second) as f64;
    let probes = [0.5_f64, 1.0]
        .iter()
        .map(|&t| {
            (
                t,
                left * (-(first as f64) * t).exp() + right * (-(second as f64) * t).exp(),
            )
        })
        .collect();
    BuiltCase {
        protocol,
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExprEquivProbes(probes),
        var: Some("t"),
        notes: None,
    }
}
