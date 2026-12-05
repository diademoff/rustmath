//! Topic 1 (complex numbers) and topic 2 (combinatorics) fuzz generators.

use super::{CaseSpec, Rng, TopicStats, add, func, int, mul, pow, run_cases, sym};
use math_core::ast::{AnalysisMode, Expr, FuncKind, MathConst, MethodId, Opts, RelOp};

const SPECIAL: [(i64, i64); 8] = [
    (0, 1),
    (0, -1),
    (1, 1),
    (-1, 1),
    (-1, -1),
    (1, -1),
    (0, 2),
    (0, -2),
];

fn cplx(real: i64, imag: i64) -> Expr {
    let i = Expr::constant(MathConst::I);
    let term = match imag {
        0 => return int(real),
        1 => i,
        -1 => neg_one(i),
        value => mul(vec![int(value), i]),
    };
    if real == 0 {
        term
    } else {
        add(vec![int(real), term])
    }
}

fn neg_one(expr: Expr) -> Expr {
    mul(vec![int(-1), expr])
}

fn cplx_opts() -> Opts {
    Opts::new().with_allow_complex(true)
}

fn polar_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ComplexPolar)
}

fn quadratic(rng: &mut Rng) -> Expr {
    let x = sym("x");
    let p = int(rng.range(-5, 5));
    let q = int(rng.nonzero(-7, 7));
    let poly = add(vec![pow(x, int(2)), mul(vec![p, sym("x")]), q]);
    Expr::rel(RelOp::Eq, poly, int(0))
}

fn cubic(rng: &mut Rng) -> Expr {
    let x = sym("x");
    let sign = if rng.below(2) == 0 { 1 } else { -1 };
    Expr::rel(RelOp::Eq, add(vec![pow(x, int(3)), int(-sign)]), int(0))
}

fn biquadratic(rng: &mut Rng) -> Expr {
    let x = sym("x");
    let r = rng.range(1, 6);
    let s = rng.range(1, 6);
    let poly = add(vec![
        pow(x.clone(), int(4)),
        mul(vec![int(r + s), pow(x, int(2))]),
        int(r * s),
    ]);
    Expr::rel(RelOp::Eq, poly, int(0))
}

fn gen_complex(rng: &mut Rng, index: usize) -> CaseSpec {
    match index % 10 {
        0..=3 => {
            let a = cplx(rng.nonzero(-5, 5), rng.nonzero(-5, 5));
            let b = cplx(rng.nonzero(-5, 5), rng.nonzero(-5, 5));
            let problem = match index % 4 {
                0 => add(vec![a, b]),
                1 => add(vec![a, neg_one(b)]),
                2 => mul(vec![a, b]),
                _ => mul(vec![a, pow(b, int(-1))]),
            };
            CaseSpec::valid(problem, Opts::new())
        }
        4 => {
            let value = cplx(rng.nonzero(-5, 5), rng.nonzero(-5, 5));
            let kind = match rng.below(4) {
                0 => FuncKind::Re,
                1 => FuncKind::Im,
                2 => FuncKind::Conj,
                _ => FuncKind::Abs,
            };
            CaseSpec::valid(func(kind, vec![value]), Opts::new())
        }
        5..=6 => {
            let (real, imag) = SPECIAL[rng.below(SPECIAL.len())];
            let scale = rng.nonzero(1, 4);
            CaseSpec::valid(cplx(real * scale, imag * scale), polar_opts())
        }
        7 | 8 => {
            let problem = match rng.below(4) {
                0 | 1 => quadratic(rng),
                2 => cubic(rng),
                _ => biquadratic(rng),
            };
            CaseSpec::valid(problem, cplx_opts())
        }
        _ => {
            let x = sym("x");
            let problem = Expr::rel(RelOp::Eq, add(vec![pow(x, int(3)), int(-2)]), int(0));
            CaseSpec::reject(problem, cplx_opts())
        }
    }
}

fn factorial(n: i64) -> Expr {
    func(FuncKind::Factorial, vec![int(n)])
}

fn choose(n: i64, k: i64) -> Expr {
    func(FuncKind::Choose, vec![int(n), int(k)])
}

fn perm(n: i64, k: i64) -> Expr {
    func(FuncKind::Perm, vec![int(n), int(k)])
}

fn binom_opts() -> Opts {
    Opts::new().with_method(MethodId::BinomialExpansion)
}

fn budget_case(rng: &mut Rng) -> Expr {
    match rng.below(4) {
        0 => factorial(501),
        1 => factorial(-1),
        2 => func(FuncKind::Choose, vec![int(5), Expr::rat(1, 2)]),
        _ => pow(add(vec![sym("x"), sym("y")]), int(17)),
    }
}

fn gen_combinatorics(rng: &mut Rng, index: usize) -> CaseSpec {
    match index % 10 {
        0..=2 => CaseSpec::valid(factorial(rng.range(0, 40)), Opts::new()),
        3..=5 => {
            let n = rng.range(0, 60);
            let k = rng.range(0, n.max(0));
            CaseSpec::valid(choose(n, k), Opts::new())
        }
        6 | 7 => {
            let n = rng.range(1, 30);
            let k = rng.range(0, n);
            CaseSpec::valid(perm(n, k), Opts::new())
        }
        8 => {
            let x = sym("x");
            let a = int(rng.nonzero(-4, 4));
            let b = int(rng.nonzero(-5, 5));
            let base = add(vec![mul(vec![a, x]), b]);
            CaseSpec::valid(pow(base, int(rng.range(2, 16))), binom_opts())
        }
        _ => CaseSpec::reject(budget_case(rng), binom_opts()),
    }
}

pub fn run_complex(count: usize, seed: u64) -> TopicStats {
    run_cases(seed, count, gen_complex)
}

pub fn run_combinatorics(count: usize, seed: u64) -> TopicStats {
    run_cases(seed, count, gen_combinatorics)
}
