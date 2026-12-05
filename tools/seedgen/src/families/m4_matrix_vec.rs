//! Shared matrix/vector protocol and truth helpers for `T7` families.
//!
//! Every helper below uses exact integer arithmetic; nothing here calls the
//! solver, parser, or verifier.

use crate::fmt_expr::wrap;
use crate::rng::Rng;
use crate::truth::{AnswerKind, BuiltCase, ExpectedOutcome, PlantedTruth};
use crate::types::ProblemOpts;

pub(crate) fn mat_proto(grid: &[Vec<i64>]) -> String {
    let rows: Vec<String> = grid
        .iter()
        .map(|row| {
            let cells: Vec<String> = row.iter().map(|v| format!("{{{v}}}")).collect();
            format!("{{mat_row({})}}", cells.join(","))
        })
        .collect();
    format!("mat({})", rows.join(","))
}

pub(crate) fn grid(rng: &mut Rng, rows: usize, cols: usize, lo: i64, hi: i64) -> Vec<Vec<i64>> {
    (0..rows)
        .map(|_| (0..cols).map(|_| rng.range_i64(lo, hi)).collect())
        .collect()
}

pub(crate) fn to_float(grid: &[Vec<i64>]) -> Vec<Vec<f64>> {
    grid.iter()
        .map(|row| row.iter().map(|&v| v as f64).collect())
        .collect()
}

pub(crate) fn matrix_case(
    body: String,
    values: Vec<Vec<f64>>,
    method: Option<&'static str>,
) -> BuiltCase {
    BuiltCase {
        protocol: wrap(&body),
        opts: ProblemOpts {
            forced_method: method,
            ..ProblemOpts::default()
        },
        expected: ExpectedOutcome::Solved(AnswerKind::Expr),
        truth: PlantedTruth::MatrixValues(values),
        var: None,
        notes: None,
    }
}

pub(crate) fn mul(left: &[Vec<i64>], right: &[Vec<i64>]) -> Vec<Vec<i64>> {
    (0..left.len())
        .map(|i| {
            (0..right[0].len())
                .map(|j| (0..right.len()).map(|k| left[i][k] * right[k][j]).sum())
                .collect()
        })
        .collect()
}

pub(crate) fn det(grid: &[Vec<i64>]) -> i64 {
    match grid.len() {
        1 => grid[0][0],
        2 => grid[0][0] * grid[1][1] - grid[0][1] * grid[1][0],
        _ => {
            grid[0][0] * (grid[1][1] * grid[2][2] - grid[1][2] * grid[2][1])
                - grid[0][1] * (grid[1][0] * grid[2][2] - grid[1][2] * grid[2][0])
                + grid[0][2] * (grid[1][0] * grid[2][1] - grid[1][1] * grid[2][0])
        }
    }
}
