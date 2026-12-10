//! Topic 4 (sums and series) and topic 5 (conic sections) fuzz generators.

use super::{CaseSpec, Rng, TopicStats, add, frac, int, mul, pow, run_cases, sym};
use math_core::ast::{AnalysisMode, Expr, FuncKind, Opts, RelOp, SymbolId};

fn var(name: &str) -> SymbolId {
    SymbolId::new(name)
}

fn ksum(body: Expr, lower: i64, upper: Expr) -> Expr {
    Expr::sum(body, var("k"), int(lower), upper)
}

fn inf() -> Expr {
    Expr::infinity()
}

fn finite(rng: &mut Rng, index: usize) -> Expr {
    let k = sym("k");
    let n = rng.range(1, 30);
    match index % 6 {
        0 => ksum(k, 1, int(n)),
        1 => ksum(pow(k, int(2)), 1, int(n)),
        2 => ksum(pow(k, int(3)), 1, int(n)),
        3 => {
            let a = rng.nonzero(-4, 4);
            let b = rng.range(-5, 5);
            ksum(add(vec![mul(vec![int(a), k]), int(b)]), 0, int(n))
        }
        4 => {
            let ratio = match rng.below(4) {
                0 => int(2),
                1 => int(3),
                2 => Expr::rat(1, 2),
                _ => Expr::rat(1, 3),
            };
            ksum(pow(ratio, k), 0, int(n))
        }
        _ => {
            let shift = rng.range(0, 3);
            let first = add(vec![k.clone(), int(shift)]);
            let second = add(vec![k, int(shift + 1)]);
            ksum(frac(int(1), mul(vec![first, second])), 1, int(n))
        }
    }
}

fn symbolic(rng: &mut Rng) -> Expr {
    let k = sym("k");
    let n = sym("n");
    match rng.below(5) {
        0 => ksum(k, 1, n),
        1 => ksum(pow(k, int(2)), 1, n),
        2 => ksum(pow(k, int(3)), 1, n),
        3 => {
            let a = rng.nonzero(-3, 3);
            let b = rng.range(-4, 4);
            ksum(add(vec![mul(vec![int(a), k]), int(b)]), 1, n)
        }
        _ => ksum(int(rng.nonzero(-5, 5)), 1, n),
    }
}

fn infinite(rng: &mut Rng) -> Expr {
    let n = sym("n");
    match rng.below(5) {
        0 => {
            let ratio = match rng.below(6) {
                0 => Expr::rat(1, 2),
                1 => Expr::rat(1, 3),
                2 => Expr::rat(3, 4),
                3 => Expr::mul(vec![int(-1), Expr::rat(1, 2)]),
                4 => int(2),
                _ => int(3),
            };
            Expr::sum(pow(ratio, n), var("n"), int(0), inf())
        }
        1 => {
            let p = rng.range(1, 3);
            let coeff = int(rng.nonzero(1, 4));
            Expr::sum(mul(vec![coeff, pow(n, int(-p))]), var("n"), int(1), inf())
        }
        2 => {
            let body = if rng.below(2) == 0 {
                mul(vec![n.clone(), pow(add(vec![n, int(1)]), int(-1))])
            } else {
                pow(sym("n"), int(2))
            };
            Expr::sum(body, var("n"), int(1), inf())
        }
        3 => {
            let p = rng.range(1, 2);
            let body = mul(vec![pow(int(-1), sym("n")), pow(n, int(-p))]);
            Expr::sum(body, var("n"), int(1), inf())
        }
        _ => {
            let x = sym("x");
            let p = rng.range(1, 3);
            let body = mul(vec![pow(x, sym("n")), pow(n, int(-p))]);
            Expr::sum(body, var("n"), int(1), inf())
        }
    }
}

fn power_series(rng: &mut Rng) -> Expr {
    let x = sym("x");
    let n = sym("n");
    match rng.below(3) {
        0 => Expr::sum(pow(x, n), var("n"), int(0), inf()),
        1 => {
            let p = rng.range(1, 3);
            Expr::sum(
                mul(vec![pow(sym("x"), sym("n")), pow(sym("n"), int(-p))]),
                var("n"),
                int(1),
                inf(),
            )
        }
        _ => {
            let center = rng.range(-3, 3);
            let base = add(vec![x, int(-center)]);
            Expr::sum(pow(base, sym("n")), var("n"), int(0), inf())
        }
    }
}

fn series_budget(rng: &mut Rng) -> Expr {
    match rng.below(4) {
        0 => ksum(pow(sym("k"), int(5)), 1, int(500)),
        1 => ksum(frac(int(1), sym("k")), 1, sym("n")),
        2 => Expr::sum(
            mul(vec![
                Expr::func(FuncKind::Factorial, vec![sym("n")]),
                pow(sym("x"), sym("n")),
            ]),
            var("n"),
            int(0),
            inf(),
        ),
        _ => Expr::sum(
            pow(add(vec![mul(vec![int(2), sym("x")]), int(1)]), sym("n")),
            var("n"),
            int(0),
            inf(),
        ),
    }
}

fn gen_series(rng: &mut Rng, index: usize) -> CaseSpec {
    match index % 16 {
        0..=5 => CaseSpec::valid(finite(rng, index), Opts::new()),
        6..=9 => CaseSpec::valid(symbolic(rng), Opts::new()),
        10..=13 => CaseSpec::valid(infinite(rng), Opts::new()),
        14 => CaseSpec::valid(power_series(rng), Opts::new()),
        _ => CaseSpec::reject(series_budget(rng), Opts::new()),
    }
}

fn x() -> Expr {
    sym("x")
}
fn y() -> Expr {
    sym("y")
}
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn conic_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ConicSection)
}
fn shifted(base: Expr, offset: i64) -> Expr {
    pow(add(vec![base, int(-offset)]), int(2))
}

fn shape_case(rng: &mut Rng, index: usize) -> Expr {
    let variant = index % 13;
    let c = rng.range(1, 5);
    if variant < 9 {
        standard_shape(rng, variant, c)
    } else {
        rotated_shape(rng, variant, c)
    }
}

fn standard_shape(rng: &mut Rng, variant: usize, c: i64) -> Expr {
    let a = rng.range(1, 4);
    let b = rng.range(1, 4);
    let h = rng.range(-3, 3);
    let w = rng.range(-3, 3);
    match variant {
        0 => eq(
            add(vec![pow(x(), int(2)), pow(y(), int(2)), int(-c * c)]),
            int(0),
        ),
        1 => eq(
            add(vec![shifted(x(), h), shifted(y(), w), int(-c * c)]),
            int(0),
        ),
        2 => {
            let b2 = if b == a { b * b + 1 } else { b * b };
            eq(
                add(vec![
                    frac(pow(x(), int(2)), int(a * a)),
                    frac(pow(y(), int(2)), int(b2)),
                    int(-1),
                ]),
                int(0),
            )
        }
        3 => eq(
            add(vec![
                frac(shifted(x(), h), int(a * a)),
                frac(shifted(y(), w), int(b * b)),
                int(-1),
            ]),
            int(0),
        ),
        4 => eq(add(vec![pow(x(), int(2)), mul(vec![int(-c), y()])]), int(0)),
        5 => eq(add(vec![pow(y(), int(2)), mul(vec![int(-c), x()])]), int(0)),
        6 => eq(
            add(vec![
                pow(x(), int(2)),
                mul(vec![int(-1), pow(y(), int(2))]),
                int(-1),
            ]),
            int(0),
        ),
        7 => eq(
            add(vec![
                pow(y(), int(2)),
                mul(vec![int(-1), pow(x(), int(2))]),
                int(-1),
            ]),
            int(0),
        ),
        _ => eq(
            add(vec![
                shifted(x(), h),
                mul(vec![int(-1), shifted(y(), w)]),
                int(-1),
            ]),
            int(0),
        ),
    }
}

fn rotated_shape(rng: &mut Rng, variant: usize, c: i64) -> Expr {
    match variant {
        9 => eq(add(vec![mul(vec![x(), y()]), int(-1)]), int(0)),
        10 => eq(
            add(vec![
                pow(x(), int(2)),
                mul(vec![x(), y()]),
                pow(y(), int(2)),
                int(-1),
            ]),
            int(0),
        ),
        11 => eq(
            add(vec![
                pow(add(vec![x(), y()]), int(2)),
                mul(vec![int(-c), x()]),
            ]),
            int(0),
        ),
        _ => degenerate(rng),
    }
}

fn degenerate(rng: &mut Rng) -> Expr {
    match rng.below(4) {
        0 => eq(add(vec![pow(x(), int(2)), pow(y(), int(2))]), int(0)),
        1 => eq(
            add(vec![pow(x(), int(2)), pow(y(), int(2)), int(1)]),
            int(0),
        ),
        2 => eq(
            add(vec![pow(x(), int(2)), mul(vec![int(-1), pow(y(), int(2))])]),
            int(0),
        ),
        _ => eq(
            add(vec![
                pow(x(), int(2)),
                mul(vec![int(2), x(), y()]),
                pow(y(), int(2)),
                int(-1),
            ]),
            int(0),
        ),
    }
}

fn gen_conic(rng: &mut Rng, index: usize) -> CaseSpec {
    if index % 14 == 13 {
        let problem = eq(
            add(vec![
                pow(x(), int(2)),
                mul(vec![x(), y()]),
                mul(vec![int(2), pow(y(), int(2))]),
                int(-1),
            ]),
            int(0),
        );
        return CaseSpec::reject(problem, conic_opts());
    }
    CaseSpec::valid(shape_case(rng, index), conic_opts())
}

pub fn run_series(count: usize, seed: u64) -> TopicStats {
    run_cases(seed, count, gen_series)
}

pub fn run_conic(count: usize, seed: u64) -> TopicStats {
    run_cases(seed, count, gen_conic)
}
