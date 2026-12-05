//! M4 advanced-topic latency budgets and `criterion` baselines.
//!
//! `cargo bench -p math-core --bench m4_budgets -- --quick` prints the M4
//! baseline. The explicit p99 checks fail the bench run when a budget regresses.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::hint::black_box;
use std::time::{Duration, Instant};

use criterion::{Criterion, criterion_group, criterion_main};
use math_core::ast::{AnalysisMode, MethodId, Opts};
use math_core::{parse_protocol, solve, to_expr};

const M4_BUDGET: Duration = Duration::from_millis(30);
const BUDGET_SAMPLES: usize = 64;

const COMPLEX_ROOTS: &str = "{x^4-1=0}";
const COMBINATORICS: &str = "{factorial({20})}";
const BINOMIAL: &str = "{(x+1)^6}";
const MATRIX_DET4: &str = "{mat({mat_row({1},{2},{0},{0})},{mat_row({0},{1},{0},{0})},{mat_row({0},{0},{2},{1})},{mat_row({0},{0},{0},{2})})}";
const MATRIX_INV4: &str = "{mat({mat_row({2},{1},{0},{0})},{mat_row({1},{2},{0},{0})},{mat_row({0},{0},{3},{1})},{mat_row({0},{0},{1},{3})})}";
const EIGEN2: &str = "{mat({mat_row({2},{1})},{mat_row({1},{2})})}";
const FINITE_SUM: &str = "{sigma_def({k},{1},{100},{k^2})}";
const SERIES_CONVERGENCE: &str = "{sigma_def({n},{1},{inf},{frac({1},{n^2})})}";
const SERIES_RADIUS: &str = "{sigma_def({n},{0},{inf},{x^n})}";
const ROTATED_CONIC: &str = "{x^2+x*y+y^2-1=0}";
const FUNCTION_ANALYSIS: &str = "{frac({x^2+1},{x^2-4})}";
const ODE_FIRST: &str = r"{derivation_diff({x},{y})+2*y=\e^x}";
const ODE_SECOND: &str = "{nderivation_diff({x},{2},{y})-3*derivation_diff({x},{y})+2*y=0}";
const ODE_IVP: &str = "{system({=({nderivation_diff({x},{2},{y})+y},{0})},{=({function({y},{0})},{1})},{=({eval_expr({y},{1},{0})},{0})})}";

fn parse(input: &str) -> math_core::ast::Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_once(input: &str, opts: &Opts) {
    let problem = parse(input);
    black_box(solve(&problem, opts).unwrap());
}

fn forced(method: &str) -> Opts {
    Opts::new().with_method(MethodId::from_str_name(method).unwrap())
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

fn enforce(label: &str, work: impl FnMut()) {
    let measured = p99(work, BUDGET_SAMPLES);
    println!("budget {label}: p99 {measured:?} (limit {M4_BUDGET:?})");
    assert!(
        measured <= M4_BUDGET,
        "{label} p99 {measured:?} exceeds budget {M4_BUDGET:?}"
    );
}

fn enforce_budgets() {
    let complex = Opts::new().with_allow_complex(true);
    let conic = Opts::new().with_analysis_mode(AnalysisMode::ConicSection);
    let function = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    enforce("m4_complex_roots", || solve_once(COMPLEX_ROOTS, &complex));
    enforce("m4_combinatorics", || {
        solve_once(COMBINATORICS, &Opts::new());
    });
    enforce("m4_binomial_expansion", || {
        solve_once(BINOMIAL, &forced("binomial_expansion"));
    });
    enforce("m4_matrix_det4", || {
        solve_once(MATRIX_DET4, &forced("matrix_det"));
    });
    enforce("m4_matrix_inverse4", || {
        solve_once(MATRIX_INV4, &forced("matrix_inverse"));
    });
    enforce("m4_matrix_eigen2", || {
        solve_once(EIGEN2, &forced("matrix_eigen"));
    });
    enforce("m4_finite_sum", || {
        solve_once(FINITE_SUM, &Opts::new());
    });
    enforce("m4_series_convergence", || {
        solve_once(SERIES_CONVERGENCE, &Opts::new());
    });
    enforce("m4_series_radius", || {
        solve_once(SERIES_RADIUS, &Opts::new());
    });
    enforce("m4_rotated_conic", || solve_once(ROTATED_CONIC, &conic));
    enforce("m4_function_analysis", || {
        solve_once(FUNCTION_ANALYSIS, &function);
    });
    enforce("m4_ode_first_order", || {
        solve_once(ODE_FIRST, &Opts::new());
    });
    enforce("m4_ode_second_order", || {
        solve_once(ODE_SECOND, &Opts::new());
    });
    enforce("m4_ode_ivp", || solve_once(ODE_IVP, &Opts::new()));
}

fn benchmarks(c: &mut Criterion) {
    enforce_budgets();
    let complex = Opts::new().with_allow_complex(true);
    let conic = Opts::new().with_analysis_mode(AnalysisMode::ConicSection);
    let function = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    c.bench_function("m4_complex_roots", |b| {
        b.iter(|| solve_once(COMPLEX_ROOTS, &complex));
    });
    c.bench_function("m4_combinatorics", |b| {
        b.iter(|| solve_once(COMBINATORICS, &Opts::new()));
    });
    c.bench_function("m4_binomial_expansion", |b| {
        b.iter(|| solve_once(BINOMIAL, &forced("binomial_expansion")));
    });
    c.bench_function("m4_matrix_det4", |b| {
        b.iter(|| solve_once(MATRIX_DET4, &forced("matrix_det")));
    });
    c.bench_function("m4_matrix_inverse4", |b| {
        b.iter(|| solve_once(MATRIX_INV4, &forced("matrix_inverse")));
    });
    c.bench_function("m4_matrix_eigen2", |b| {
        b.iter(|| solve_once(EIGEN2, &forced("matrix_eigen")));
    });
    c.bench_function("m4_finite_sum", |b| {
        b.iter(|| solve_once(FINITE_SUM, &Opts::new()));
    });
    c.bench_function("m4_series_convergence", |b| {
        b.iter(|| solve_once(SERIES_CONVERGENCE, &Opts::new()));
    });
    c.bench_function("m4_series_radius", |b| {
        b.iter(|| solve_once(SERIES_RADIUS, &Opts::new()));
    });
    c.bench_function("m4_rotated_conic", |b| {
        b.iter(|| solve_once(ROTATED_CONIC, &conic));
    });
    c.bench_function("m4_function_analysis", |b| {
        b.iter(|| solve_once(FUNCTION_ANALYSIS, &function));
    });
    c.bench_function("m4_ode_first_order", |b| {
        b.iter(|| solve_once(ODE_FIRST, &Opts::new()));
    });
    c.bench_function("m4_ode_second_order", |b| {
        b.iter(|| solve_once(ODE_SECOND, &Opts::new()));
    });
    c.bench_function("m4_ode_ivp", |b| {
        b.iter(|| solve_once(ODE_IVP, &Opts::new()));
    });
}

criterion_group!(benches, benchmarks);
criterion_main!(benches);
