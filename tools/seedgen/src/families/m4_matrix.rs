//! `T7` M4 matrix families with independent planted truth.
//!
//! Every entry below is derived from integer generator parameters with exact
//! integer arithmetic; nothing here calls the solver, parser, or verifier.

use math_core::MethodId;
use math_core::ast::DecompKind;

use crate::families::helpers::VARS_NONE;
use crate::families::m4_matrix_vec::{det, grid, mat_proto, matrix_case, mul, to_float};
use crate::fmt_expr::wrap;
use crate::registry::{FamilySpec, GenCtx};
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::{ProblemOpts, Tier, Topic};

/// All `T7` matrix families.
pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        id: "m4_matrix_addsub",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 10,
        expected_methods: &[MethodId::MatrixArith],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_addsub,
    },
    FamilySpec {
        id: "m4_matrix_mul",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 20,
        expected_methods: &[MethodId::MatrixArith],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_mul,
    },
    FamilySpec {
        id: "m4_matrix_det",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 30,
        expected_methods: &[MethodId::MatrixDet],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_det,
    },
    FamilySpec {
        id: "m4_matrix_inv",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 40,
        expected_methods: &[MethodId::MatrixInverse],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_inv,
    },
    FamilySpec {
        id: "m4_matrix_rank",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 50,
        expected_methods: &[MethodId::MatrixRank],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_rank,
    },
    FamilySpec {
        id: "m4_matrix_eigen",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 60,
        expected_methods: &[MethodId::MatrixEigen],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_eigen,
    },
    FamilySpec {
        id: "m4_matrix_lu",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 62,
        expected_methods: &[MethodId::MatrixLu],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_lu,
    },
    FamilySpec {
        id: "m4_matrix_qr",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 64,
        expected_methods: &[MethodId::MatrixQr],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_qr,
    },
    FamilySpec {
        id: "m4_matrix_nullspace",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 66,
        expected_methods: &[MethodId::MatrixSubspace],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_nullspace,
    },
    FamilySpec {
        id: "m4_matrix_colspace",
        tier: Tier::T7,
        topic: Topic::Matrices,
        difficulty_weight: 68,
        expected_methods: &[MethodId::MatrixSubspace],
        tags: &[],
        allowed_vars: VARS_NONE,
        build: build_colspace,
    },
];

fn build_addsub(ctx: &mut GenCtx) -> BuiltCase {
    let size = 2 + (ctx.local_seed % 2) as usize;
    let (left, right) = (
        grid(&mut ctx.rng, size, size, -4, 4),
        grid(&mut ctx.rng, size, size, -4, 4),
    );
    let neg = ctx.rng.chance(50);
    let body = if neg {
        format!("{}-{}", mat_proto(&left), mat_proto(&right))
    } else {
        format!("{}+{}", mat_proto(&left), mat_proto(&right))
    };
    let values: Vec<Vec<i64>> = left
        .iter()
        .zip(&right)
        .map(|(a, b)| {
            a.iter()
                .zip(b)
                .map(|(&x, &y)| if neg { x - y } else { x + y })
                .collect()
        })
        .collect();
    matrix_case(body, to_float(&values), None)
}

fn build_mul(ctx: &mut GenCtx) -> BuiltCase {
    match ctx.local_seed % 3 {
        0 => {
            let (left, right) = (
                grid(&mut ctx.rng, 2, 2, -4, 4),
                grid(&mut ctx.rng, 2, 2, -4, 4),
            );
            matrix_case(
                format!("{}*{}", mat_proto(&left), mat_proto(&right)),
                to_float(&mul(&left, &right)),
                None,
            )
        }
        1 => {
            let (scalar, inner) = (ctx.rng.nonzero_i64(-3, 3), grid(&mut ctx.rng, 2, 2, -4, 4));
            let scaled: Vec<Vec<i64>> = inner
                .iter()
                .map(|row| row.iter().map(|&v| scalar * v).collect())
                .collect();
            matrix_case(
                format!("{scalar}*{}", mat_proto(&inner)),
                to_float(&scaled),
                None,
            )
        }
        _ => {
            let (left, right) = (
                grid(&mut ctx.rng, 2, 3, -3, 3),
                grid(&mut ctx.rng, 3, 2, -3, 3),
            );
            matrix_case(
                format!("{}*{}", mat_proto(&left), mat_proto(&right)),
                to_float(&mul(&left, &right)),
                None,
            )
        }
    }
}

fn build_det(ctx: &mut GenCtx) -> BuiltCase {
    let size = 2 + (ctx.local_seed / 4 % 2) as usize;
    let grid = match ctx.local_seed % 4 {
        0 => vec![vec![ctx.rng.nonzero_i64(-9, 9)]],
        1 => (0..size)
            .map(|r| {
                (0..size)
                    .map(|c| {
                        if r == c {
                            ctx.rng.nonzero_i64(-5, 5)
                        } else {
                            0
                        }
                    })
                    .collect()
            })
            .collect(),
        2 => (0..size)
            .map(|r| {
                (0..size)
                    .map(|c| {
                        if c < r {
                            0
                        } else if c == r {
                            ctx.rng.range_i64(1, 5)
                        } else {
                            ctx.rng.range_i64(-4, 4)
                        }
                    })
                    .collect()
            })
            .collect(),
        _ => grid(&mut ctx.rng, size, size, -4, 4),
    };
    let value = det(&grid);
    BuiltCase {
        protocol: wrap(&format!("det({{{}}})", mat_proto(&grid))),
        opts: ProblemOpts::default(),
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue(value as f64),
        var: None,
        notes: None,
    }
}

fn build_inv(ctx: &mut GenCtx) -> BuiltCase {
    if ctx.local_seed.is_multiple_of(2) {
        // Determinant `+-1` parametric catalog keeps every inverse integral.
        let mag = 1 + (ctx.local_seed / 2 % 40) as i64;
        let n = if (ctx.local_seed / 80).is_multiple_of(2) {
            mag
        } else {
            -mag
        };
        let grid = if (ctx.local_seed / 160).is_multiple_of(2) {
            vec![vec![n, n + 1], vec![n - 1, n]]
        } else {
            vec![vec![n + 1, n], vec![n, n - 1]]
        };
        let det = (grid[0][0] * grid[1][1] - grid[0][1] * grid[1][0]) as f64;
        let inv = vec![
            vec![grid[1][1] as f64 / det, -(grid[0][1] as f64) / det],
            vec![-(grid[1][0] as f64) / det, grid[0][0] as f64 / det],
        ];
        return matrix_case(mat_proto(&grid), inv, Some("matrix_inverse"));
    }
    let size = 2 + (ctx.local_seed / 2 % 2) as usize;
    let diag: Vec<i64> = (0..size).map(|_| ctx.rng.nonzero_i64(-9, 9)).collect();
    let grid: Vec<Vec<i64>> = (0..size)
        .map(|r| {
            (0..size)
                .map(|c| if r == c { diag[r] } else { 0 })
                .collect()
        })
        .collect();
    let inv: Vec<Vec<f64>> = (0..size)
        .map(|r| {
            (0..size)
                .map(|c| if r == c { 1.0 / diag[r] as f64 } else { 0.0 })
                .collect()
        })
        .collect();
    matrix_case(mat_proto(&grid), inv, Some("matrix_inverse"))
}

fn build_rank(ctx: &mut GenCtx) -> BuiltCase {
    let (grid, rank) = match ctx.local_seed % 3 {
        0 => {
            let size = 2 + (ctx.local_seed / 3 % 2) as usize;
            let grid: Vec<Vec<i64>> = (0..size)
                .map(|r| {
                    (0..size)
                        .map(|c| {
                            if r == c {
                                ctx.rng.nonzero_i64(-9, 9)
                            } else {
                                0
                            }
                        })
                        .collect()
                })
                .collect();
            (grid, size as f64)
        }
        1 => {
            let head = vec![
                ctx.rng.nonzero_i64(-9, 9),
                ctx.rng.range_i64(-9, 9),
                ctx.rng.range_i64(-9, 9),
            ];
            (
                vec![
                    head.clone(),
                    head.iter().map(|&v| 2 * v).collect(),
                    vec![0, 0, 0],
                ],
                1.0,
            )
        }
        _ => {
            let (d1, d2) = (ctx.rng.nonzero_i64(-9, 9), ctx.rng.nonzero_i64(-9, 9));
            (vec![vec![d1, 0, 0], vec![0, d2, 0], vec![0, 0, 0]], 2.0)
        }
    };
    BuiltCase {
        protocol: wrap(&mat_proto(&grid)),
        opts: ProblemOpts {
            forced_method: Some("matrix_rank"),
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::ExactValue(rank),
        var: None,
        notes: None,
    }
}

fn build_eigen(ctx: &mut GenCtx) -> BuiltCase {
    let (grid, first, second) = match ctx.local_seed % 3 {
        0 => {
            let span = 8;
            let d1 = -4 + (ctx.local_seed % span) as i64;
            let mut d2 = -4 + ((ctx.local_seed / span + 1) % span) as i64;
            if d2 == d1 {
                d2 += 1;
            }
            (vec![vec![d1, 0], vec![0, d2]], d1 as f64, d2 as f64)
        }
        1 => {
            let span = 8;
            let d1 = -3 + (ctx.local_seed % span) as i64;
            let mut d2 = -3 + ((ctx.local_seed / span + 1) % span) as i64;
            if d2 == d1 {
                d2 += 1;
            }
            let off = ctx.rng.range_i64(-4, 4);
            (vec![vec![d1, off], vec![0, d2]], d1 as f64, d2 as f64)
        }
        _ => {
            let (a, b) = (ctx.rng.range_i64(-4, 4), ctx.rng.nonzero_i64(-4, 4));
            (vec![vec![a, b], vec![b, a]], (a - b) as f64, (a + b) as f64)
        }
    };
    let mut values = vec![first, second];
    values.sort_by(f64::total_cmp);
    BuiltCase {
        protocol: wrap(&mat_proto(&grid)),
        opts: ProblemOpts {
            forced_method: Some("matrix_eigen"),
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::Eigen),
        truth: PlantedTruth::EigenValues(values),
        var: None,
        notes: None,
    }
}

fn decomp_case(
    body: String,
    method: &'static str,
    kind: DecompKind,
    grid: &[Vec<i64>],
) -> BuiltCase {
    BuiltCase {
        protocol: wrap(&body),
        opts: ProblemOpts {
            forced_method: Some(method),
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::Decomposition {
            kind,
            matrix: to_float(grid),
        },
        var: None,
        notes: None,
    }
}

fn build_lu(ctx: &mut GenCtx) -> BuiltCase {
    let seed = ctx.local_seed as i64;
    let grid = if seed % 3 == 0 {
        vec![
            vec![1 + seed % 5, (seed / 5) % 7 - 3, (seed / 35) % 7 - 3],
            vec![0, 1 + (seed / 7) % 5, (seed / 245) % 7 - 3],
            vec![0, 0, 1 + (seed / 11) % 5],
        ]
    } else {
        let a = 1 + seed % 5;
        let b = (seed / 5) % 7 - 3;
        let c = (seed / 35) % 7 - 3;
        let mut d = 1 + (seed / 245) % 5;
        if a * d - b * c == 0 {
            d += 1;
        }
        vec![vec![a, b], vec![c, d]]
    };
    decomp_case(
        format!("lu({{{}}})", mat_proto(&grid)),
        "matrix_lu",
        DecompKind::Lu,
        &grid,
    )
}

fn build_qr(ctx: &mut GenCtx) -> BuiltCase {
    let seed = ctx.local_seed as i64;
    let grid = if seed % 4 == 0 {
        vec![
            vec![1 + seed, (seed / 3) % 5 - 2, 0],
            vec![0, 1 + (seed / 7) % 4, (seed / 11) % 5 - 2],
            vec![0, 0, 1 + (seed / 13) % 4],
        ]
    } else {
        vec![vec![1 + seed, (seed / 3) % 5 - 2], vec![0, 1]]
    };
    decomp_case(
        format!("qr({{{}}})", mat_proto(&grid)),
        "matrix_qr",
        DecompKind::Qr,
        &grid,
    )
}

fn build_nullspace(ctx: &mut GenCtx) -> BuiltCase {
    let seed = ctx.local_seed as i64;
    let (u, v) = (
        [1 + seed % 5, (seed / 5) % 7 - 3],
        [(seed / 35) % 7 - 3, 1 + (seed / 245) % 5],
    );
    let grid = vec![
        vec![u[0] * v[0], u[0] * v[1]],
        vec![u[1] * v[0], u[1] * v[1]],
    ];
    decomp_case(
        format!("nullspace({{{}}})", mat_proto(&grid)),
        "matrix_subspace",
        DecompKind::Nullspace,
        &grid,
    )
}

fn build_colspace(ctx: &mut GenCtx) -> BuiltCase {
    let seed = ctx.local_seed as i64;
    let (u, v) = (
        [1 + seed % 5, (seed / 5) % 7 - 3],
        [(seed / 35) % 7 - 3, 1 + (seed / 245) % 5],
    );
    let grid = vec![
        vec![u[0] * v[0], u[0] * v[1], u[0]],
        vec![u[1] * v[0], u[1] * v[1], u[1]],
    ];
    decomp_case(
        format!("colspace({{{}}})", mat_proto(&grid)),
        "matrix_subspace",
        DecompKind::Colspace,
        &grid,
    )
}
