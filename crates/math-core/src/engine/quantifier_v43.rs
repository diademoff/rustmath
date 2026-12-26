//! Real fibers: universal iff the interval set is R, existential iff nonempty.
use super::{ineq_param::flip, ineq_param_quad as quad};
use crate::ast::{Answer, RelOp, SymbolId, Unsupported};
use crate::verify::param_v43_quad_roots::Cell;
use core::cmp::Ordering::{Equal, Less};

pub(super) fn answer(cell: &Cell, op: RelOp, x: &SymbolId) -> Result<Answer, Unsupported> {
    let op = if cell.right == Less { flip(op) } else { op };
    match cell.roots.as_slice() {
        [] => {
            let all = if cell.right == Equal {
                matches!(op, RelOp::Ge | RelOp::Le)
            } else {
                matches!(op, RelOp::Gt | RelOp::Ge)
            };
            Ok(if all {
                quad::all_reals(x)
            } else {
                quad::no_solution()
            })
        }
        [r] if r.multiplicity == 1 => quad::ray(x, op, r.expr.clone()),
        [r] => quad::double_root_answer(op, r.expr.clone(), x),
        [l, r] => quad::distinct_roots_answer(op, l.expr.clone(), r.expr.clone(), x),
        _ => Err(Unsupported::OutOfScope("quadratic_root_count")),
    }
}
