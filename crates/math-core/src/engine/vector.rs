//! Exact vector dot, cross and norm kernels over 1-row or 1-column matrices.

#![forbid(unsafe_code)]

use crate::ast::{Answer, Expr, FuncKind, MatrixCheckKind, Obligation, StepKind, Unsupported};
use crate::canon::canon;

use super::eval_chain;
use super::kernels::KernelOutcome;
use super::m4_matrix_steps::{assemble, calculation, distinct, step};
use super::matrix_ops;

const DIM: &str = "matrix_dim_or_nesting";

#[derive(Clone, Copy)]
enum Kind {
    Dot,
    Cross,
    Norm,
}

type Operands = (Vec<Expr>, Vec<Expr>);
type Operation = (Kind, Vec<Expr>, Vec<Expr>);

fn vector(expr: &Expr) -> Result<Vec<Expr>, Unsupported> {
    let Expr::Matrix(rows) = expr else {
        return Err(Unsupported::OutOfScope(DIM));
    };
    matrix_ops::validate(rows)?;
    if rows.len() == 1 {
        return Ok(rows[0].clone());
    }
    if rows.iter().all(|row| row.len() == 1) {
        return Ok(rows.iter().map(|row| row[0].clone()).collect());
    }
    Err(Unsupported::OutOfScope(DIM))
}

fn vector_dim(values: &[Expr]) -> Result<(), Unsupported> {
    if (2..=crate::ast::MAX_MATRIX_DIM).contains(&values.len()) {
        Ok(())
    } else {
        Err(Unsupported::OutOfScope(DIM))
    }
}

fn dot(left: &[Expr], right: &[Expr]) -> Result<Expr, Unsupported> {
    if left.len() != right.len() || left.is_empty() {
        return Err(Unsupported::OutOfScope(DIM));
    }
    Ok(Expr::add(
        left.iter()
            .zip(right)
            .map(|(a, b)| Expr::mul(vec![a.clone(), b.clone()]))
            .collect(),
    ))
}

fn cross(left: &[Expr], right: &[Expr]) -> Result<Vec<Expr>, Unsupported> {
    if left.len() != 3 || right.len() != 3 {
        return Err(Unsupported::OutOfScope(DIM));
    }
    Ok(vec![
        difference(&left[1], &right[2], &left[2], &right[1]),
        difference(&left[2], &right[0], &left[0], &right[2]),
        difference(&left[0], &right[1], &left[1], &right[0]),
    ])
}

fn difference(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Expr {
    Expr::add(vec![
        Expr::mul(vec![a.clone(), b.clone()]),
        Expr::mul(vec![Expr::int(-1), Expr::mul(vec![c.clone(), d.clone()])]),
    ])
}

fn stacked(expr: &Expr) -> Option<Operands> {
    let Expr::Matrix(rows) = expr else {
        return None;
    };
    if rows.len() == 2 && rows.iter().all(|row| (2..=5).contains(&row.len())) {
        return Some((rows[0].clone(), rows[1].clone()));
    }
    let width = rows.first()?.len();
    if width == 2 && (2..=5).contains(&rows.len()) {
        let left = rows.iter().map(|row| row[0].clone()).collect();
        let right = rows.iter().map(|row| row[1].clone()).collect();
        return Some((left, right));
    }
    None
}

fn product_operands(expr: &Expr) -> Option<Operands> {
    let Expr::Mul(factors) = expr else {
        return None;
    };
    let [left, right] = factors.as_slice() else {
        return None;
    };
    Some((vector(left).ok()?, vector(right).ok()?))
}

fn single_operand(problem: &Expr, current: &Expr) -> Option<Vec<Expr>> {
    for expr in [current, problem] {
        if let Expr::Func(FuncKind::Abs, args) = expr
            && let [inner] = args.as_slice()
            && let Ok(values) = vector(inner)
        {
            return Some(values);
        }
        if let Ok(values) = vector(expr) {
            return Some(values);
        }
    }
    None
}

fn operation(problem: &Expr, current: &Expr) -> Result<Option<Operation>, Unsupported> {
    for expr in [current, problem] {
        if let Some((left, right)) = stacked(expr) {
            vector_dim(&left)?;
            vector_dim(&right)?;
            return Ok(Some((Kind::Dot, left, right)));
        }
        if let Some((left, right)) = product_operands(expr) {
            vector_dim(&left)?;
            vector_dim(&right)?;
            let kind = if left.len() == 3 && right.len() == 3 {
                Kind::Cross
            } else {
                Kind::Dot
            };
            return Ok(Some((kind, left, right)));
        }
    }
    if let Some(values) = single_operand(problem, current) {
        vector_dim(&values)?;
        return Ok(Some((Kind::Norm, values, Vec::new())));
    }
    Ok(None)
}

fn value_expr(kind: Kind, left: &[Expr], right: &[Expr]) -> Result<Expr, Unsupported> {
    match kind {
        Kind::Dot => dot(left, right),
        Kind::Cross => {
            let values = cross(left, right)?;
            Ok(Expr::matrix(
                values.into_iter().map(|value| vec![value]).collect(),
            ))
        }
        Kind::Norm => Ok(Expr::func(FuncKind::Sqrt, vec![dot(left, left)?])),
    }
}

fn check_kind(kind: Kind) -> MatrixCheckKind {
    match kind {
        Kind::Dot => MatrixCheckKind::VectorDot,
        Kind::Cross => MatrixCheckKind::VectorCross,
        Kind::Norm => MatrixCheckKind::VectorNorm,
    }
}

fn args_for(kind: Kind, left: &[Expr], right: &[Expr]) -> Vec<Expr> {
    let first = Expr::matrix(left.iter().map(|value| vec![value.clone()]).collect());
    match kind {
        Kind::Norm => vec![first],
        Kind::Dot | Kind::Cross => vec![
            first,
            Expr::matrix(right.iter().map(|value| vec![value.clone()]).collect()),
        ],
    }
}

fn expand_rule(kind: Kind) -> &'static str {
    match kind {
        Kind::Dot => "vector_dot_expand",
        Kind::Cross => "vector_cross_expand",
        Kind::Norm => "vector_norm_expand",
    }
}

/// Evaluates one vector operation selected by the classified input shape.
pub(crate) fn kernel(problem: &Expr, current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((kind, left, right)) = operation(problem, current)? else {
        return Ok(None);
    };
    let expanded = value_expr(kind, &left, &right)?;
    let after = canon(&expanded)?;
    let chain = eval_chain::arith_eval_chain(&expanded, &after);
    let args = args_for(kind, &left, &right);
    let mut steps = Vec::new();
    if distinct(&expanded, current) && distinct(&expanded, &after) {
        let mut first = step(
            expanded,
            Obligation::MatrixCheck {
                kind: check_kind(kind),
            },
            StepKind::Transform,
            expand_rule(kind),
        );
        first.args = args.clone();
        steps.push(first);
    }
    let mut last = step(
        after.clone(),
        Obligation::MatrixCheck {
            kind: check_kind(kind),
        },
        StepKind::Conclusion,
        "vector_ops_eval",
    );
    let numeric = left
        .iter()
        .chain(right.iter())
        .all(|value| value.free_symbols().is_empty());
    if numeric && chain.len() >= 2 && !matches!(kind, Kind::Cross) {
        last.detail = Some(calculation(chain));
    }
    last.args = args;
    steps.push(last);
    Ok(assemble(steps, Some(Answer::Expr(after))))
}
