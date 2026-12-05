use super::super::{add, eq, func, int, maybe_solve, mul, pow};
use super::{extent, why};
use math_core::ast::{AnalysisMode, Expr, FuncKind, Opts, Solution};

fn conic_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ConicSection)
}

fn shifted(base: Expr, offset: i64) -> Expr {
    pow(add(vec![base, int(-offset)]), int(2))
}

fn solve_all(problems: Vec<Expr>, opts: &Opts, what: &str) -> Vec<Solution> {
    let mut out = Vec::new();
    for problem in problems {
        if let Some(solution) = maybe_solve(problem, opts) {
            out.push(solution);
        }
    }
    super::need(out, what)
}

fn curve_problems() -> Vec<Expr> {
    let x = extent();
    let y = why();
    let mut problems = Vec::new();
    for radius in 1..=3 {
        problems.push(eq(
            add(vec![
                pow(x.clone(), int(2)),
                pow(y.clone(), int(2)),
                int(-radius * radius),
            ]),
            int(0),
        ));
        problems.push(eq(
            add(vec![
                shifted(x.clone(), 2),
                shifted(y.clone(), -1),
                int(-radius * radius),
            ]),
            int(0),
        ));
    }
    for (a, b) in [(1, 2), (2, 3), (1, 3)] {
        problems.push(eq(
            add(vec![
                mul(vec![pow(x.clone(), int(2)), pow(int(a), int(-1))]),
                mul(vec![pow(y.clone(), int(2)), pow(int(b), int(-1))]),
                int(-1),
            ]),
            int(0),
        ));
    }
    for c in 1..=3 {
        problems.push(eq(
            add(vec![pow(x.clone(), int(2)), mul(vec![int(-c), y.clone()])]),
            int(0),
        ));
        problems.push(eq(
            add(vec![pow(y.clone(), int(2)), mul(vec![int(-c), x.clone()])]),
            int(0),
        ));
    }
    problems
}

fn oblique_problems() -> Vec<Expr> {
    let x = extent();
    let y = why();
    let mut problems = Vec::new();
    for swap in [false, true] {
        let (first, second) = if swap {
            (pow(y.clone(), int(2)), pow(x.clone(), int(2)))
        } else {
            (pow(x.clone(), int(2)), pow(y.clone(), int(2)))
        };
        problems.push(eq(
            add(vec![first, mul(vec![int(-1), second]), int(-1)]),
            int(0),
        ));
    }
    problems.push(eq(
        add(vec![mul(vec![x.clone(), y.clone()]), int(-1)]),
        int(0),
    ));
    problems.push(eq(
        add(vec![
            pow(x.clone(), int(2)),
            mul(vec![x.clone(), y.clone()]),
            pow(y.clone(), int(2)),
            int(-1),
        ]),
        int(0),
    ));
    problems.push(eq(
        add(vec![
            pow(add(vec![x.clone(), y.clone()]), int(2)),
            mul(vec![int(-2), x.clone()]),
        ]),
        int(0),
    ));
    problems.push(eq(
        add(vec![pow(x.clone(), int(2)), pow(y.clone(), int(2))]),
        int(0),
    ));
    problems.push(eq(
        add(vec![pow(x.clone(), int(2)), pow(y.clone(), int(2)), int(1)]),
        int(0),
    ));
    problems.push(eq(
        add(vec![
            pow(x.clone(), int(2)),
            mul(vec![int(-1), pow(y.clone(), int(2))]),
        ]),
        int(0),
    ));
    problems
}

pub fn conic_bases() -> Vec<Solution> {
    let mut problems = curve_problems();
    problems.extend(oblique_problems());
    solve_all(problems, &conic_opts(), "conics")
}

fn func_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties)
}

pub fn function_bases() -> Vec<Solution> {
    let x = extent();
    let problems = vec![
        add(vec![
            pow(x.clone(), int(2)),
            mul(vec![int(2), x.clone()]),
            int(3),
        ]),
        add(vec![pow(x.clone(), int(3)), mul(vec![int(2), x.clone()])]),
        add(vec![
            pow(x.clone(), int(4)),
            mul(vec![int(-3), pow(x.clone(), int(2))]),
        ]),
        mul(vec![int(1), pow(add(vec![x.clone(), int(-2)]), int(-1))]),
        mul(vec![
            int(1),
            pow(
                mul(vec![
                    add(vec![x.clone(), int(-1)]),
                    add(vec![x.clone(), int(-3)]),
                ]),
                int(-1),
            ),
        ]),
        mul(vec![
            add(vec![pow(x.clone(), int(2)), int(4)]),
            pow(x.clone(), int(-1)),
        ]),
        mul(vec![
            add(vec![pow(x.clone(), int(2)), int(-4)]),
            pow(add(vec![x.clone(), int(-2)]), int(-1)),
        ]),
        mul(vec![
            int(1),
            pow(add(vec![pow(x.clone(), int(2)), int(4)]), int(-1)),
        ]),
        func(FuncKind::Sqrt, vec![x.clone()]),
        func(FuncKind::Ln, vec![add(vec![x.clone(), int(2)])]),
        func(FuncKind::Sin, vec![x.clone()]),
        add(vec![pow(x.clone(), int(2)), x]),
    ];
    let opts = func_opts();
    let mut out = Vec::new();
    for problem in problems {
        if let Some(solution) = maybe_solve(problem, &opts) {
            out.push(solution);
        }
    }
    super::need(out, "function analysis")
}
