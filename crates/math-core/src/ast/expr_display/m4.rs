//! Rendering for sums, matrices, determinants and unknown-function calls.

use core::fmt;

use super::super::Expr;
use super::prec::write_sequence;

pub(super) fn write_m4(expr: &Expr, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => write!(f, "sum({body}, {var}, {lower}, {upper})"),
        Expr::Matrix(rows) => write_matrix(f, rows),
        Expr::Det(inner) => write!(f, "det({inner})"),
        Expr::FuncCall { name, order, args } => write_func_call(f, name, *order, args),
        _ => Ok(()),
    }
}

fn write_matrix(f: &mut fmt::Formatter<'_>, rows: &[Vec<Expr>]) -> fmt::Result {
    f.write_str("mat(")?;
    for (index, row) in rows.iter().enumerate() {
        if index > 0 {
            f.write_str(",")?;
        }
        f.write_str("{mat_row(")?;
        for (cell_index, cell) in row.iter().enumerate() {
            if cell_index > 0 {
                f.write_str(",")?;
            }
            write!(f, "{{{cell}}}")?;
        }
        f.write_str(")}")?;
    }
    f.write_str(")")
}

fn write_func_call(
    f: &mut fmt::Formatter<'_>,
    name: &super::super::SymbolId,
    order: u8,
    args: &[Expr],
) -> fmt::Result {
    write!(f, "{name}")?;
    for _ in 0..order {
        f.write_str("'")?;
    }
    f.write_str("(")?;
    write_sequence(f, args, ",")?;
    f.write_str(")")
}
