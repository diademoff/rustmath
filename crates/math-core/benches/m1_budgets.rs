//! M1 latency budgets and `criterion` baselines.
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
const BUDGET_SAMPLES: usize = 256;

const TYPING_INPUTS: [&str; 2] = ["{2x+3=7}", "{frac({2},{3})+frac({5},{6})}"];
const LINEAR: &str = "{3x-1=2x+4}";
const QUADRATIC_FACTORABLE: &str = "{x^2-5x+6=0}";
const QUADRATIC_IRRATIONAL: &str = "{x^2-2x-1=0}";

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
    let problem = parse(input);
    black_box(solve(&problem, &Opts::new()).unwrap());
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
}

criterion_group!(benches, benchmarks);
criterion_main!(benches);
