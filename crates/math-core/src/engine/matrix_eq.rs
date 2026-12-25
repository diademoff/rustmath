//! Preserve the order of factors in AXB=C and XA=AX.
use super::kernels::KernelOutcome;
use super::m4_matrix_steps::{assemble, matrix_expr, step};
use super::matrix_ops::{self, Matrix};
use super::systems::{self, Rows};
use crate::ast::{
    Answer, BaseSet, Expr, MatrixCheckKind, Obligation, RelOp, StepKind, SymbolId, Unsupported,
};
use crate::canon::{canon, eval::as_rat};
use crate::num::Rat;

const UNSUPPORTED: Unsupported = Unsupported::OutOfScope("matrix_equation");

struct Equation {
    left: Matrix,
    right: Matrix,
    rhs: Option<Matrix>,
}

fn factors<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Mul(items) = expr {
        for item in items {
            factors(item, out);
        }
    } else {
        out.push(expr);
    }
}

fn literal(expr: &Expr) -> Result<Matrix, Unsupported> {
    let Expr::Matrix(rows) = expr else {
        return Err(UNSUPPORTED);
    };
    let mut m = matrix_ops::validate(rows)?;
    if !(2..=4).contains(&matrix_ops::square(&m)?) {
        return Err(UNSUPPORTED);
    }
    for cell in m.iter_mut().flatten() {
        if !cell.free_symbols().is_empty() {
            return Err(UNSUPPORTED);
        }
        *cell = canon(cell)?;
        if as_rat(cell).is_none() {
            return Err(UNSUPPORTED);
        }
    }
    Ok(m)
}

fn parse(problem: &Expr) -> Result<Equation, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = problem else {
        return Err(UNSUPPORTED);
    };
    let (a, b) = if matches!(l.as_ref(), Expr::Matrix(_)) {
        (r, l)
    } else {
        (l, r)
    };
    let mut items = Vec::new();
    factors(a, &mut items);
    let x = Expr::sym("X");
    let (left, right) = match items.as_slice() {
        [m, s] if **s == x => (Some(literal(m)?), None),
        [s, m] if **s == x => (None, Some(literal(m)?)),
        [m, s, n] if **s == x => (Some(literal(m)?), Some(literal(n)?)),
        _ => return Err(UNSUPPORTED),
    };
    if !matches!(b.as_ref(), Expr::Matrix(_)) {
        let mut other = Vec::new();
        factors(b, &mut other);
        let m = match (&left, &right, other.as_slice()) {
            (Some(m), None, [s, n]) | (None, Some(m), [n, s]) if **s == x && literal(n)? == *m => m,
            _ => return Err(UNSUPPORTED),
        };
        return Ok(Equation {
            left: m.clone(),
            right: m.clone(),
            rhs: None,
        });
    }
    let rhs = literal(b)?;
    let size = rhs.len();
    let left = left.unwrap_or_else(|| matrix_ops::identity(size));
    let right = right.unwrap_or_else(|| matrix_ops::identity(size));
    if left.len() != size || right.len() != size {
        return Err(UNSUPPORTED);
    }
    Ok(Equation {
        left,
        right,
        rhs: Some(rhs),
    })
}

fn certificate(
    first: Expr,
    rule: &'static str,
    after: Expr,
    last_rule: &'static str,
    answer: Answer,
) -> Option<KernelOutcome> {
    let check = || Obligation::MatrixCheck {
        kind: MatrixCheckKind::Equation,
    };
    assemble(
        vec![
            step(first, check(), StepKind::Transform, rule),
            step(after, check(), StepKind::Conclusion, last_rule),
        ],
        Some(answer),
    )
}

pub(super) fn solve(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let eq = parse(problem)?;
    if let Some(rhs) = &eq.rhs
        && !matrix_ops::is_zero(&matrix_ops::determinant(&eq.left)?)?
        && !matrix_ops::is_zero(&matrix_ops::determinant(&eq.right)?)?
    {
        let left = matrix_ops::inverse(&eq.left)?;
        let right = matrix_ops::inverse(&eq.right)?;
        let mut factors = vec![Expr::Matrix(rhs.clone())];
        let identity = matrix_ops::identity(rhs.len());
        if left != identity || right == identity {
            factors.insert(0, Expr::Matrix(left.clone()));
        }
        if right != identity {
            factors.push(Expr::Matrix(right.clone()));
        }
        let product = Expr::rel(RelOp::Eq, Expr::sym("X"), Expr::mul(factors));
        let result = matrix_ops::folded_product(&matrix_ops::folded_product(&left, rhs)?, &right)?;
        let after = matrix_expr(&result)?;
        return Ok(certificate(
            product,
            "system_matrix_inverse",
            after.clone(),
            "matrix_arith_eval",
            Answer::Expr(after),
        ));
    }
    singular(&eq)
}

fn singular(eq: &Equation) -> Result<Option<KernelOutcome>, Unsupported> {
    let n = eq.left.len();
    let vars: Vec<_> = (0..n * n)
        .map(|k| SymbolId::new(format!("x{}{}", k / n + 1, k % n + 1)))
        .collect();
    let rows = coefficients(eq, n)?;
    let first = systems::system_expr(&vars, &rows);
    let reduced = systems::rref(rows, n * n)?;
    if reduced.inconsistent {
        let after = Expr::rel(RelOp::Eq, Expr::int(0), Expr::int(1));
        return Ok(certificate(
            first,
            "matrix_arith_expand",
            after,
            "system_no_solution",
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        ));
    }
    let Answer::SystemSolution { assignments, .. } = systems::solution_answer(&vars, &reduced)?
    else {
        return Err(UNSUPPORTED);
    };
    let matrix = vars
        .chunks(n)
        .map(|row| {
            row.iter()
                .map(|s| {
                    assignments
                        .get(s)
                        .cloned()
                        .unwrap_or_else(|| Expr::Symbol(s.clone()))
                })
                .collect()
        })
        .collect();
    let after = Expr::Matrix(matrix);
    Ok(certificate(
        first,
        "matrix_arith_expand",
        after.clone(),
        "system_gaussian_rref",
        Answer::Expr(after),
    ))
}

/// The coefficient of X[p,q] in (AXB)[i,j] is A[i,p] B[q,j].
fn coefficients(eq: &Equation, n: usize) -> Result<Rows, Unsupported> {
    let mut rows = Vec::new();
    for i in 0..n {
        for j in 0..n {
            let mut row = Vec::new();
            for p in 0..n {
                for q in 0..n {
                    let a = as_rat(&eq.left[i][p]).ok_or(UNSUPPORTED)?;
                    let b = as_rat(&eq.right[q][j]).ok_or(UNSUPPORTED)?;
                    let value = if eq.rhs.is_some() {
                        a.checked_mul(&b)
                    } else {
                        let ax = if q == j { a } else { Rat::zero() };
                        let xb = if p == i { b } else { Rat::zero() };
                        ax.checked_sub(&xb)
                    };
                    row.push(value.map_err(super::poly_extract::num_error)?);
                }
            }
            row.push(if let Some(rhs) = &eq.rhs {
                as_rat(&rhs[i][j]).ok_or(UNSUPPORTED)?
            } else {
                Rat::zero()
            });
            rows.push(row);
        }
    }
    Ok(rows)
}
