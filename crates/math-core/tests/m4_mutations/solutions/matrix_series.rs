use super::super::{add, int, mat, maybe_solve, mul, pow, sym};
use super::{extent, ksum};
use math_core::ast::{Expr, MethodId, Opts, Solution, SymbolId};

pub enum MatrixKind {
    Product { left: Expr, right: Expr },
    Det,
    Inverse,
    Eigen,
}

pub struct MatrixCase {
    pub solution: Solution,
    pub kind: MatrixKind,
}

pub fn matrix_product_bases() -> Vec<MatrixCase> {
    let right = mat(vec![vec![5, 6], vec![7, 8]]);
    let mut out = Vec::new();
    for scale in 1..=8 {
        let left = mat(vec![vec![scale, 2 * scale], vec![3 * scale, 4 * scale]]);
        let forward = maybe_solve(mul(vec![left.clone(), right.clone()]), &Opts::new());
        let backward = maybe_solve(mul(vec![right.clone(), left.clone()]), &Opts::new());
        let (Some(forward), Some(backward)) = (forward, backward) else {
            continue;
        };
        if forward.answer != backward.answer {
            out.push(MatrixCase {
                solution: forward,
                kind: MatrixKind::Product {
                    left,
                    right: right.clone(),
                },
            });
        }
    }
    super::need(out, "matrix products")
}

pub fn matrix_other_bases() -> Vec<MatrixCase> {
    let mut out = Vec::new();
    let dets = [
        mat(vec![vec![1, 2], vec![3, 4]]),
        mat(vec![vec![2, 0], vec![0, 3]]),
        mat(vec![vec![1, 2, 3], vec![4, 5, 6], vec![7, 8, 10]]),
        mat(vec![vec![1, 0, 0], vec![0, 2, 0], vec![0, 0, 3]]),
        mat(vec![
            vec![1, 0, 0, 0],
            vec![0, 2, 0, 0],
            vec![0, 0, 3, 0],
            vec![0, 0, 0, 4],
        ]),
    ];
    for grid in dets {
        if let Some(solution) = maybe_solve(Expr::det(grid), &Opts::new()) {
            out.push(MatrixCase {
                solution,
                kind: MatrixKind::Det,
            });
        }
    }
    let inverse = Opts::new().with_method(MethodId::MatrixInverse);
    let inverse_values: Vec<Vec<i64>> = vec![
        vec![2, 3],
        vec![1, 2],
        vec![1, 2, 4],
        vec![2, 3, 5],
        vec![1, 1, 2, 2],
    ];
    for values in inverse_values {
        let grid = diagonal(&values);
        if let Some(solution) = maybe_solve(grid, &inverse) {
            out.push(MatrixCase {
                solution,
                kind: MatrixKind::Inverse,
            });
        }
    }
    let eigen = Opts::new().with_method(MethodId::MatrixEigen);
    let eigen_grids = [
        vec![vec![4]],
        vec![vec![2, 0], vec![0, 3]],
        vec![vec![2, 1], vec![0, 3]],
        vec![vec![2, 1], vec![1, 2]],
        vec![vec![1, 2], vec![0, 4]],
        vec![vec![1, 2, 3], vec![0, 4, 5], vec![0, 0, 6]],
        vec![vec![2, 0, 0], vec![1, 3, 0], vec![0, 0, 4]],
    ];
    for grid in eigen_grids {
        if let Some(solution) = maybe_solve(mat(grid), &eigen) {
            out.push(MatrixCase {
                solution,
                kind: MatrixKind::Eigen,
            });
        }
    }
    super::need(out, "matrix det/inverse/eigen")
}

fn diagonal(values: &[i64]) -> Expr {
    let size = values.len();
    mat((0..size)
        .map(|row| {
            (0..size)
                .map(|col| if row == col { values[row] } else { 0 })
                .collect()
        })
        .collect())
}

#[derive(Clone, Copy)]
pub enum SeriesKind {
    Finite,
    Convergence,
    Power,
}

pub struct SeriesCase {
    pub solution: Solution,
    pub kind: SeriesKind,
}

fn finite_series() -> Vec<Expr> {
    let k = sym("k");
    let mut problems = Vec::new();
    for upper in [3i64, 5, 8, 12, 20] {
        problems.push(ksum(k.clone(), int(upper)));
        problems.push(ksum(pow(k.clone(), int(2)), int(upper)));
        problems.push(ksum(pow(k.clone(), int(3)), int(upper)));
        problems.push(ksum(
            add(vec![mul(vec![int(2), k.clone()]), int(3)]),
            int(upper),
        ));
    }
    problems.push(ksum(pow(int(2), k.clone()), int(10)));
    problems.push(ksum(
        mul(vec![
            pow(k.clone(), int(-1)),
            pow(add(vec![k.clone(), int(1)]), int(-1)),
        ]),
        int(8),
    ));
    problems
}

fn infinite_series() -> Vec<Expr> {
    let n = sym("n");
    let mut problems = Vec::new();
    for ratio in [
        Expr::rat(1, 2),
        Expr::rat(1, 3),
        Expr::rat(3, 4),
        int(2),
        int(3),
    ] {
        problems.push(Expr::sum(
            pow(ratio, n.clone()),
            SymbolId::new("n"),
            int(0),
            super::infinity(),
        ));
    }
    for p in 1..=3 {
        problems.push(Expr::sum(
            pow(n.clone(), int(-p)),
            SymbolId::new("n"),
            int(1),
            super::infinity(),
        ));
    }
    problems.push(Expr::sum(
        mul(vec![pow(int(-1), n.clone()), pow(n.clone(), int(-1))]),
        SymbolId::new("n"),
        int(1),
        super::infinity(),
    ));
    problems.push(Expr::sum(
        mul(vec![n.clone(), pow(add(vec![n.clone(), int(1)]), int(-1))]),
        SymbolId::new("n"),
        int(1),
        super::infinity(),
    ));
    problems
}

fn power_series() -> Vec<Expr> {
    let n = sym("n");
    let x = extent();
    let mut problems = Vec::new();
    for p in 1..=3 {
        problems.push(Expr::sum(
            mul(vec![pow(x.clone(), n.clone()), pow(n.clone(), int(-p))]),
            SymbolId::new("n"),
            int(1),
            super::infinity(),
        ));
    }
    problems.push(Expr::sum(
        pow(x.clone(), n.clone()),
        SymbolId::new("n"),
        int(0),
        super::infinity(),
    ));
    for center in [-2i64, 0, 1, 3] {
        problems.push(Expr::sum(
            pow(add(vec![x.clone(), int(-center)]), n.clone()),
            SymbolId::new("n"),
            int(0),
            super::infinity(),
        ));
    }
    problems
}

pub fn series_bases() -> Vec<SeriesCase> {
    let mut out = Vec::new();
    for (problems, kind) in [
        (finite_series(), SeriesKind::Finite),
        (infinite_series(), SeriesKind::Convergence),
        (power_series(), SeriesKind::Power),
    ] {
        for problem in problems {
            if let Some(solution) = maybe_solve(problem, &Opts::new()) {
                out.push(SeriesCase { solution, kind });
            }
        }
    }
    super::need(out, "series")
}
