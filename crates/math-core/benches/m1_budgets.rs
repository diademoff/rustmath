//! M1, M2 and M3 latency budgets and `criterion` baselines.
//!
//! `cargo bench -p math-core -- --quick` prints the Criterion baseline. The
//! explicit p99 checks below fail the bench run when a budget regresses.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::hint::black_box;
use std::time::{Duration, Instant};

use criterion::{Criterion, criterion_group, criterion_main};
use math_core::ast::{Expr, Opts};
use math_core::{canon, parse_protocol, solve, to_expr};

const TYPING_BUDGET: Duration = Duration::from_millis(20);
const SOLVE_BUDGET: Duration = Duration::from_millis(5);
const M2_SOLVE_BUDGET: Duration = Duration::from_millis(30);
const BUDGET_SAMPLES: usize = 256;

const TYPING_INPUTS: [&str; 2] = ["{2x+3=7}", "{frac({2},{3})+frac({5},{6})}"];
const LINEAR: &str = "{3x-1=2x+4}";
const QUADRATIC_FACTORABLE: &str = "{x^2-5x+6=0}";
const QUADRATIC_IRRATIONAL: &str = "{x^2-2x-1=0}";
const SYSTEM_3X3: &str = "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}";
const SYSTEM_PARAM_3X3: &str = "{system({=({a*x+y},{1})},{=({x+a*y},{1})},{=({z},{a})})}";
const POLY_DEG6_FACTOR: &str = "{x^6-1=0}";
const INEQ_RATIONAL: &str = "{gte({frac({x-1},{x+1})},{0})}";
const DERIV_CHAIN_PRODUCT: &str = r"{derivation_diff({x},{x^2*sin({3x})*\e^x})}";
const LIMIT_LHOPITAL: &str = "{lim({0},{frac({sin({x})-x},{x^3})})}";
const INTEGRAL_BY_PARTS: &str = r"{integral({x^2*\e^x})}";
const INTEGRAL_PARTIAL_FRACTIONS: &str = "{integral({frac({2x+3},{x^2+x-2})})}";
const AREA_UNDER_CURVE: &str = "{integral_def({-2},{2},{x^2-1})}";

fn parse(input: &str) -> Expr {
    let node = parse_protocol(input).unwrap();
    to_expr(&node).unwrap()
}

fn typing_iteration() {
    for input in TYPING_INPUTS {
        let expr = parse(input);
        black_box(canon(&expr).unwrap());
    }
}

fn solve_once(input: &str) {
    solve_once_with(input, &Opts::new());
}

fn solve_once_with(input: &str, opts: &Opts) {
    let problem = parse(input);
    black_box(solve(&problem, opts).unwrap());
}

fn vars_opts(vars: &[&str]) -> Opts {
    Opts::new().with_system_vars(
        vars.iter()
            .map(|name| math_core::ast::SymbolId::new(*name))
            .collect(),
    )
}

fn p99(mut work: impl FnMut(), samples: usize) -> Duration {
    let mut times = Vec::with_capacity(samples);
    for _ in 0..samples {
        let start = Instant::now();
        work();
        times.push(start.elapsed());
    }
    times.sort_unstable();
    times[(samples * 99 / 100).min(samples - 1)]
}

fn enforce(label: &str, budget: Duration, work: impl FnMut()) {
    let measured = p99(work, BUDGET_SAMPLES);
    println!("budget {label}: p99 {measured:?} (limit {budget:?})");
    assert!(
        measured <= budget,
        "{label} p99 {measured:?} exceeds budget {budget:?}"
    );
}

fn enforce_budgets() {
    enforce("typing_parse_and_canon", TYPING_BUDGET, typing_iteration);
    enforce("solve_linear", SOLVE_BUDGET, || solve_once(LINEAR));
    enforce("solve_quadratic_factorable", SOLVE_BUDGET, || {
        solve_once(QUADRATIC_FACTORABLE);
    });
    enforce("solve_quadratic_irrational", SOLVE_BUDGET, || {
        solve_once(QUADRATIC_IRRATIONAL);
    });
    enforce("solve_system_3x3", M2_SOLVE_BUDGET, || {
        solve_once(SYSTEM_3X3);
    });
    let system_opts = vars_opts(&["x", "y", "z"]);
    enforce("solve_system_param_3x3", M2_SOLVE_BUDGET, || {
        solve_once_with(SYSTEM_PARAM_3X3, &system_opts);
    });
    enforce("solve_poly_deg6_factor", M2_SOLVE_BUDGET, || {
        solve_once(POLY_DEG6_FACTOR);
    });
    enforce("solve_ineq_rational", M2_SOLVE_BUDGET, || {
        solve_once(INEQ_RATIONAL);
    });
    enforce("solve_deriv_chain_product", M2_SOLVE_BUDGET, || {
        solve_once(DERIV_CHAIN_PRODUCT);
    });
    enforce("solve_limit_lhopital", M2_SOLVE_BUDGET, || {
        solve_once(LIMIT_LHOPITAL);
    });
    enforce("solve_integral_by_parts", M2_SOLVE_BUDGET, || {
        solve_once(INTEGRAL_BY_PARTS);
    });
    enforce("solve_integral_partial_fractions", M2_SOLVE_BUDGET, || {
        solve_once(INTEGRAL_PARTIAL_FRACTIONS);
    });
    let area_opts = Opts::new().with_area_mode(true);
    enforce("solve_area_under_curve", M2_SOLVE_BUDGET, || {
        solve_once_with(AREA_UNDER_CURVE, &area_opts);
    });
}

fn benchmarks(c: &mut Criterion) {
    enforce_budgets();
    c.bench_function("typing_parse_and_canon", |b| b.iter(typing_iteration));
    c.bench_function("solve_linear", |b| b.iter(|| solve_once(LINEAR)));
    c.bench_function("solve_quadratic_factorable", |b| {
        b.iter(|| solve_once(QUADRATIC_FACTORABLE));
    });
    c.bench_function("solve_quadratic_irrational", |b| {
        b.iter(|| solve_once(QUADRATIC_IRRATIONAL));
    });
    c.bench_function("solve_system_3x3", |b| b.iter(|| solve_once(SYSTEM_3X3)));
    let system_opts = vars_opts(&["x", "y", "z"]);
    c.bench_function("solve_system_param_3x3", |b| {
        b.iter(|| solve_once_with(SYSTEM_PARAM_3X3, &system_opts));
    });
    c.bench_function("solve_poly_deg6_factor", |b| {
        b.iter(|| solve_once(POLY_DEG6_FACTOR));
    });
    c.bench_function("solve_ineq_rational", |b| {
        b.iter(|| solve_once(INEQ_RATIONAL));
    });
    c.bench_function("solve_deriv_chain_product", |b| {
        b.iter(|| solve_once(DERIV_CHAIN_PRODUCT));
    });
    c.bench_function("solve_limit_lhopital", |b| {
        b.iter(|| solve_once(LIMIT_LHOPITAL));
    });
    c.bench_function("solve_integral_by_parts", |b| {
        b.iter(|| solve_once(INTEGRAL_BY_PARTS));
    });
    c.bench_function("solve_integral_partial_fractions", |b| {
        b.iter(|| solve_once(INTEGRAL_PARTIAL_FRACTIONS));
    });
    let area_opts = Opts::new().with_area_mode(true);
    c.bench_function("solve_area_under_curve", |b| {
        b.iter(|| solve_once_with(AREA_UNDER_CURVE, &area_opts));
    });
}

criterion_group!(benches, benchmarks);
criterion_main!(benches);
