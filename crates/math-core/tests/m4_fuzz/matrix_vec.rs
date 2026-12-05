//! Topic 3: matrices and vectors fuzz generators.

use super::{CaseSpec, Rng, TopicStats, int, mul, run_cases};
use math_core::ast::{Expr, FuncKind, MethodId, Opts};

fn mat(rows: Vec<Vec<i64>>) -> Expr {
    Expr::matrix(
        rows.into_iter()
            .map(|row| row.into_iter().map(int).collect())
            .collect(),
    )
}

fn row(values: Vec<i64>) -> Expr {
    mat(vec![values])
}

fn column(values: Vec<i64>) -> Expr {
    mat(values.into_iter().map(|value| vec![value]).collect())
}

fn random_grid(rng: &mut Rng, rows: usize, cols: usize) -> Vec<Vec<i64>> {
    (0..rows)
        .map(|_| (0..cols).map(|_| rng.range(-4, 4)).collect())
        .collect()
}

fn forced(method: MethodId) -> Opts {
    Opts::new().with_method(method)
}

fn diagonal(rng: &mut Rng, size: usize) -> Vec<Vec<i64>> {
    (0..size)
        .map(|row| {
            (0..size)
                .map(|col| if row == col { rng.nonzero(-4, 5) } else { 0 })
                .collect()
        })
        .collect()
}

fn triangular(rng: &mut Rng, size: usize) -> Vec<Vec<i64>> {
    (0..size)
        .map(|row| {
            (0..size)
                .map(|col| match col.cmp(&row) {
                    std::cmp::Ordering::Less => 0,
                    std::cmp::Ordering::Equal => rng.range(1, 5),
                    std::cmp::Ordering::Greater => rng.range(-3, 3),
                })
                .collect()
        })
        .collect()
}

fn nondegenerate_1x1(rng: &mut Rng, index: usize) -> (Vec<Vec<i64>>, Vec<Vec<i64>>) {
    let left = rng.nonzero(1, 4);
    let right = if index % 4 == 1 {
        left + 1
    } else {
        rng.nonzero(1, 4)
    };
    (vec![vec![left]], vec![vec![right]])
}

fn binary_case(rng: &mut Rng, index: usize) -> CaseSpec {
    let size = rng.below(5) + 1;
    let (left_grid, right_grid) = if size == 1 {
        nondegenerate_1x1(rng, index)
    } else {
        (random_grid(rng, size, size), random_grid(rng, size, size))
    };
    match index % 4 {
        0 => CaseSpec::valid(
            Expr::add(vec![mat(left_grid), mat(right_grid)]),
            Opts::new(),
        ),
        1 => CaseSpec::valid(
            Expr::add(vec![mat(left_grid), mul(vec![int(-1), mat(right_grid)])]),
            Opts::new(),
        ),
        2 => CaseSpec::valid(
            mul(vec![int(rng.nonzero(-3, 3)), mat(left_grid)]),
            Opts::new(),
        ),
        _ => CaseSpec::valid(mul(vec![mat(left_grid), mat(right_grid)]), Opts::new()),
    }
}

fn product_case(rng: &mut Rng) -> CaseSpec {
    let rows = rng.below(5) + 1;
    let shared = rng.below(5) + 1;
    let cols = rng.below(5) + 1;
    let (left_grid, right_grid) = if rows == 1 && shared == 1 && cols == 1 {
        nondegenerate_1x1(rng, 0)
    } else {
        (
            random_grid(rng, rows, shared),
            random_grid(rng, shared, cols),
        )
    };
    CaseSpec::valid(mul(vec![mat(left_grid), mat(right_grid)]), Opts::new())
}

fn det_case(rng: &mut Rng) -> CaseSpec {
    let size = rng.below(5) + 1;
    let grid = if rng.below(2) == 0 {
        diagonal(rng, size)
    } else {
        random_grid(rng, size, size)
    };
    CaseSpec::valid(Expr::det(mat(grid)), Opts::new())
}

fn inverse_case(rng: &mut Rng) -> CaseSpec {
    let size = rng.below(5) + 1;
    CaseSpec::valid(mat(diagonal(rng, size)), forced(MethodId::MatrixInverse))
}

fn rank_case(rng: &mut Rng) -> CaseSpec {
    let rows = rng.below(5) + 1;
    let cols = rng.below(5) + 1;
    CaseSpec::valid(
        mat(random_grid(rng, rows, cols)),
        forced(MethodId::MatrixRank),
    )
}

fn eigen_case(rng: &mut Rng) -> CaseSpec {
    let size = rng.below(5) + 1;
    let grid = match rng.below(3) {
        0 => diagonal(rng, size),
        1 => triangular(rng, size),
        _ => {
            let a = rng.range(-4, 4);
            let b = rng.nonzero(-4, 4);
            vec![vec![a, b], vec![b, a]]
        }
    };
    CaseSpec::valid(mat(grid), forced(MethodId::MatrixEigen))
}

fn vector_case(rng: &mut Rng, index: usize) -> CaseSpec {
    match index % 3 {
        0 => {
            let len = rng.below(4) + 2;
            let left = row((0..len).map(|_| rng.range(-5, 5)).collect());
            let right = row((0..len).map(|_| rng.range(-5, 5)).collect());
            CaseSpec::valid(mul(vec![left, right]), forced(MethodId::VectorOps))
        }
        1 => {
            let left = row((0..3).map(|_| rng.range(-4, 4)).collect());
            let right = row((0..3).map(|_| rng.range(-4, 4)).collect());
            CaseSpec::valid(mul(vec![left, right]), forced(MethodId::VectorOps))
        }
        _ => {
            let len = rng.below(4) + 2;
            let value = column((0..len).map(|_| rng.range(-6, 6)).collect());
            CaseSpec::valid(
                Expr::func(FuncKind::Abs, vec![value]),
                forced(MethodId::VectorOps),
            )
        }
    }
}

fn out_of_scope_case(_rng: &mut Rng, index: usize) -> CaseSpec {
    match index % 3 {
        0 => CaseSpec::reject(
            Expr::add(vec![
                Expr::matrix(vec![vec![int(0); 6]; 6]),
                Expr::matrix(vec![vec![int(0); 6]; 6]),
            ]),
            Opts::new(),
        ),
        1 => CaseSpec::reject(
            Expr::det(mat(vec![vec![1, 2, 3], vec![4, 5, 6]])),
            Opts::new(),
        ),
        _ => CaseSpec::reject(
            mat(vec![vec![1, 2], vec![2, 4]]),
            forced(MethodId::MatrixInverse),
        ),
    }
}

fn gen_matrix_vector(rng: &mut Rng, index: usize) -> CaseSpec {
    match index % 16 {
        0..=3 => binary_case(rng, index),
        4 => product_case(rng),
        5 => det_case(rng),
        6 => inverse_case(rng),
        7 => rank_case(rng),
        8 => eigen_case(rng),
        9 | 10 => vector_case(rng, index),
        11 | 12 => vector_case(rng, index),
        _ => out_of_scope_case(rng, index),
    }
}

pub fn run_matrix_vector(count: usize, seed: u64) -> TopicStats {
    run_cases(seed, count, gen_matrix_vector)
}
