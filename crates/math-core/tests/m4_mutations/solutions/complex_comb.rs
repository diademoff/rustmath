use super::super::{add, cplx, eq, func, int, maybe_solve, mul, pow};
use super::extent;
use math_core::ast::{AnalysisMode, FuncKind, MethodId, Opts, Solution};

pub fn complex_expr_bases() -> Vec<Solution> {
    let pairs = [
        (1, 2),
        (3, -4),
        (-2, 1),
        (2, 3),
        (4, -1),
        (-3, 2),
        (5, 1),
        (-1, -3),
    ];
    let mut out = Vec::new();
    for &(re1, im1) in &pairs {
        for &(re2, im2) in pairs.iter().take(4) {
            let left = cplx(re1, im1);
            let right = cplx(re2, im2);
            let product = mul(vec![left.clone(), right.clone()]);
            let sum = add(vec![left, right]);
            for problem in [product, sum] {
                if let Some(solution) = maybe_solve(problem, &Opts::new()) {
                    out.push(solution);
                }
            }
        }
    }
    for kind in [FuncKind::Re, FuncKind::Im, FuncKind::Conj, FuncKind::Abs] {
        let value = cplx(3, 4);
        if let Some(solution) = maybe_solve(func(kind, vec![value]), &Opts::new()) {
            out.push(solution);
        }
    }
    out.truncate(28);
    super::need(out, "complex expressions")
}

pub fn complex_polar_bases() -> Vec<Solution> {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::ComplexPolar);
    let pairs = [(0, 1), (0, -1), (1, 1), (-1, 1), (-1, -1), (1, -1)];
    let mut out = Vec::new();
    for &(re, im) in &pairs {
        for scale in 1..=3 {
            let problem = cplx(re * scale, im * scale);
            if let Some(solution) = maybe_solve(problem, &opts) {
                out.push(solution);
            }
        }
    }
    super::need(out, "complex polar")
}

pub fn complex_root_bases() -> Vec<Solution> {
    let opts = Opts::new().with_allow_complex(true);
    let x = extent();
    let mut problems = Vec::new();
    for p in [-3, 0, 2] {
        for q in [1, 2, 5] {
            problems.push(eq(
                add(vec![
                    pow(x.clone(), int(2)),
                    mul(vec![int(p), x.clone()]),
                    int(q),
                ]),
                int(0),
            ));
        }
    }
    problems.push(eq(add(vec![pow(x.clone(), int(3)), int(-1)]), int(0)));
    problems.push(eq(add(vec![pow(x.clone(), int(3)), int(1)]), int(0)));
    problems.push(eq(add(vec![pow(x.clone(), int(4)), int(-1)]), int(0)));
    for (r, s) in [(1, 2), (1, 4), (2, 3), (3, 5)] {
        problems.push(eq(
            add(vec![
                pow(x.clone(), int(4)),
                mul(vec![int(r + s), pow(x.clone(), int(2))]),
                int(r * s),
            ]),
            int(0),
        ));
    }
    let mut out = Vec::new();
    for problem in problems {
        if let Some(solution) = maybe_solve(problem, &opts) {
            out.push(solution);
        }
    }
    super::need(out, "complex roots")
}

pub fn comb_bases() -> Vec<Solution> {
    let mut problems = Vec::new();
    for n in 0..=15 {
        problems.push(func(FuncKind::Factorial, vec![int(n)]));
    }
    for (n, k) in [
        (5, 2),
        (10, 3),
        (12, 5),
        (20, 4),
        (6, 0),
        (6, 6),
        (30, 7),
        (50, 10),
        (3, 5),
    ] {
        problems.push(func(FuncKind::Choose, vec![int(n), int(k)]));
    }
    for (n, k) in [(5, 2), (8, 3), (10, 4), (20, 5), (7, 0), (6, 6)] {
        problems.push(func(FuncKind::Perm, vec![int(n), int(k)]));
    }
    let x = extent();
    for n in 2..=8 {
        for (a, b) in [(1, 1), (2, 3), (-2, 1)] {
            let base = add(vec![mul(vec![int(a), x.clone()]), int(b)]);
            problems.push(pow(base, int(n)));
        }
    }
    let opts = Opts::new().with_method(MethodId::BinomialExpansion);
    let mut out = Vec::new();
    for problem in problems {
        if let Some(solution) = maybe_solve(problem, &opts) {
            out.push(solution);
        }
    }
    super::need(out, "combinatorics")
}
