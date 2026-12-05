//! Topic 6 (function properties) and topic 7 (ODEs/IVPs) fuzz generators.

use super::{
    CaseSpec, Rng, TopicStats, add, cos, exp, frac, int, ln, mul, pow, run_cases, sin, sqrt, sym,
};
use math_core::ast::{AnalysisMode, Expr, Opts, RelOp, SymbolId};

fn x() -> Expr {
    sym("x")
}
fn y() -> Expr {
    sym("y")
}
fn dx(order: u8) -> Expr {
    Expr::deriv(y(), Some(SymbolId::new("x")), order)
}
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn ic(order: u8, point: i64, value: Expr) -> Expr {
    eq(
        Expr::func_call(SymbolId::new("y"), order, vec![int(point)]),
        value,
    )
}
fn system(items: Vec<Expr>) -> Expr {
    Expr::system(items)
}
fn func_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties)
}
fn shifted(base: Expr, offset: i64) -> Expr {
    add(vec![base, int(-offset)])
}

fn function_case(rng: &mut Rng, index: usize) -> Expr {
    let a = rng.nonzero(-4, 4);
    let b = rng.nonzero(-5, 5);
    match index % 12 {
        0 => add(vec![pow(x(), int(2)), mul(vec![int(b), x()]), int(a)]),
        1 => add(vec![pow(x(), int(3)), mul(vec![int(a), x()])]),
        2 => add(vec![
            pow(x(), int(4)),
            mul(vec![int(-a.abs()), pow(x(), int(2))]),
        ]),
        3 => frac(int(1), shifted(x(), a)),
        4 => {
            let mut other = a + rng.nonzero(1, 3);
            if other == a {
                other += 1;
            }
            frac(int(1), mul(vec![shifted(x(), a), shifted(x(), other)]))
        }
        5 => frac(add(vec![pow(x(), int(2)), int(b.abs())]), x()),
        6 => frac(add(vec![pow(x(), int(2)), int(-a * a)]), shifted(x(), a)),
        7 => frac(int(1), add(vec![pow(x(), int(2)), int(a * a)])),
        8 => {
            let inner = if rng.below(2) == 0 {
                x()
            } else {
                shifted(x(), -a.abs())
            };
            sqrt(inner)
        }
        9 => {
            let inner = if rng.below(2) == 0 {
                x()
            } else {
                shifted(x(), -a.abs())
            };
            ln(inner)
        }
        10 => sin(x()),
        _ => y(),
    }
}

fn gen_function(rng: &mut Rng, index: usize) -> CaseSpec {
    if index % 12 == 11 {
        return CaseSpec::reject(sym("x"), func_opts());
    }
    CaseSpec::valid(function_case(rng, index), func_opts())
}

fn first_separable(rng: &mut Rng, index: usize) -> Expr {
    let a = rng.nonzero(-4, 4);
    match index % 7 {
        0 => eq(dx(1), mul(vec![int(a), y()])),
        1 => eq(dx(1), mul(vec![x(), y()])),
        2 => eq(dx(1), mul(vec![int(a), x()])),
        3 => eq(dx(1), pow(y(), int(2))),
        4 => eq(dx(1), mul(vec![x(), pow(y(), int(2))])),
        5 => eq(dx(1), pow(y(), int(3))),
        _ => eq(dx(1), mul(vec![shifted(x(), -a), y()])),
    }
}

fn first_linear(rng: &mut Rng, index: usize) -> Expr {
    let a = rng.nonzero(1, 4);
    let forcing = match index % 6 {
        0 => x(),
        1 => pow(x(), int(2)),
        2 => exp(x()),
        3 => exp(mul(vec![int(2), x()])),
        4 => sin(x()),
        _ => cos(x()),
    };
    eq(add(vec![dx(1), mul(vec![int(a), y()])]), forcing)
}

fn first_bernoulli(rng: &mut Rng, index: usize) -> Expr {
    let a = rng.nonzero(1, 4);
    let b = rng.range(-3, 3);
    let (coeff, rhs) = match index % 3 {
        0 => (a, mul(vec![x(), pow(y(), int(2))])),
        1 => (2, mul(vec![exp(x()), pow(y(), int(2))])),
        _ => (a, mul(vec![shifted(x(), -b), pow(y(), int(2))])),
    };
    eq(add(vec![dx(1), mul(vec![int(coeff), y()])]), rhs)
}

fn first_nonlinear(rng: &mut Rng, index: usize) -> Expr {
    match index % 6 {
        0 => eq(dx(1), add(vec![frac(y(), x()), frac(x(), y())])),
        1 => eq(dx(1), frac(pow(y(), int(2)), pow(x(), int(2)))),
        2 => eq(
            add(vec![
                mul(vec![int(2), x(), y()]),
                mul(vec![pow(x(), int(2)), dx(1)]),
            ]),
            int(0),
        ),
        3 => eq(add(vec![y(), mul(vec![x(), dx(1)])]), int(0)),
        4 => eq(
            add(vec![mul(vec![int(2), x()]), mul(vec![int(2), y(), dx(1)])]),
            int(0),
        ),
        _ => {
            let a = rng.nonzero(1, 3);
            eq(
                add(vec![
                    mul(vec![int(2), x(), y()]),
                    mul(vec![add(vec![pow(x(), int(2)), int(a)]), dx(1)]),
                ]),
                int(0),
            )
        }
    }
}

const HOMOGENEOUS: [(i64, i64); 8] = [
    (0, -1),
    (-3, 2),
    (1, 0),
    (0, 0),
    (2, 1),
    (0, 1),
    (2, 5),
    (0, 4),
];

fn second_order(rng: &mut Rng, index: usize) -> Expr {
    match index % 4 {
        0 => {
            let (b, c) = HOMOGENEOUS[rng.below(HOMOGENEOUS.len())];
            eq(
                add(vec![
                    dx(2),
                    mul(vec![int(b), dx(1)]),
                    mul(vec![int(c), y()]),
                ]),
                int(0),
            )
        }
        1 => {
            let c = [-1, 1, -4, 4][rng.below(4)];
            eq(add(vec![dx(2), mul(vec![int(c), y()])]), int(0))
        }
        2 => {
            let (coeff, rhs) = match rng.below(3) {
                0 => (1, x()),
                1 => (-1, add(vec![pow(x(), int(2)), int(1)])),
                _ => (0, pow(x(), int(2))),
            };
            eq(add(vec![dx(2), mul(vec![int(coeff), y()])]), rhs)
        }
        _ => {
            let (coeff, rhs) = match rng.below(6) {
                0 => (1, sin(x())),
                1 => (1, cos(mul(vec![int(2), x()]))),
                2 => (4, cos(mul(vec![int(2), x()]))),
                3 => (-1, sin(x())),
                4 => (1, exp(x())),
                _ => (-1, exp(mul(vec![int(2), x()]))),
            };
            eq(add(vec![dx(2), mul(vec![int(coeff), y()])]), rhs)
        }
    }
}

fn ivp_case(rng: &mut Rng, index: usize) -> CaseSpec {
    let a = rng.nonzero(1, 4);
    match index % 4 {
        0 => CaseSpec::ode(
            system(vec![
                eq(add(vec![dx(1), mul(vec![int(a), y()])]), exp(x())),
                ic(0, 0, int(rng.range(-3, 3))),
            ]),
            true,
        ),
        1 => CaseSpec::ode(
            system(vec![
                eq(add(vec![dx(1), mul(vec![int(a), y()])]), x()),
                ic(0, 0, int(rng.range(-3, 3))),
            ]),
            true,
        ),
        2 => CaseSpec::ode(
            system(vec![eq(dx(1), y()), ic(0, 0, int(rng.nonzero(1, 3)))]),
            false,
        ),
        _ => {
            let (b, c) = HOMOGENEOUS[rng.below(HOMOGENEOUS.len())];
            CaseSpec::ode(
                system(vec![
                    eq(
                        add(vec![
                            dx(2),
                            mul(vec![int(b), dx(1)]),
                            mul(vec![int(c), y()]),
                        ]),
                        int(0),
                    ),
                    ic(0, 0, int(rng.range(-3, 3))),
                    ic(1, 0, int(rng.range(-3, 3))),
                ]),
                true,
            )
        }
    }
}

fn reject_case(rng: &mut Rng) -> Expr {
    match rng.below(3) {
        0 => eq(add(vec![dx(3), y()]), int(0)),
        1 => eq(add(vec![mul(vec![x(), dx(2)]), y()]), int(0)),
        _ => eq(add(vec![dx(2), pow(y(), int(2))]), int(0)),
    }
}

fn gen_ode(rng: &mut Rng, index: usize) -> CaseSpec {
    match index % 30 {
        0..=6 => CaseSpec::ode(first_separable(rng, index), false),
        7..=12 => CaseSpec::ode(first_linear(rng, index), true),
        13..=15 => CaseSpec::ode(first_bernoulli(rng, index), false),
        16..=18 => CaseSpec::ode(first_nonlinear(rng, index), false),
        19..=22 => CaseSpec::ode(second_order(rng, index), true),
        23..=26 => ivp_case(rng, index),
        _ => CaseSpec::reject(reject_case(rng), Opts::new()),
    }
}

pub fn run_function(count: usize, seed: u64) -> TopicStats {
    run_cases(seed, count, gen_function)
}

pub fn run_ode(count: usize, seed: u64) -> TopicStats {
    run_cases(seed, count, gen_ode)
}
