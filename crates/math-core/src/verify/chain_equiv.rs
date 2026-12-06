//! Algebraic equivalence between consecutive solution steps.

use crate::ast::{Expr, RelOp};

use super::{eval, trig_equiv};

/// Returns true when `a` and `b` are interchangeable across a step boundary.
pub(crate) fn chain_equiv(a: &Expr, b: &Expr) -> bool {
    if eval::equivalent(a, b) {
        return true;
    }
    if relation_equiv(a, b) || system_equiv(a, b) {
        return true;
    }
    trig_equiv::equivalent(a, b)
}

fn relation_equiv(a: &Expr, b: &Expr) -> bool {
    let (Expr::Rel(op_a, l1, r1), Expr::Rel(op_b, l2, r2)) = (a, b) else {
        return false;
    };
    if op_a != op_b {
        return false;
    }
    if eval::equivalent(l1, l2) && eval::equivalent(r1, r2) {
        return true;
    }
    *op_a == RelOp::Eq && eval::equivalent(l1, r2) && eval::equivalent(r1, l2)
}

fn system_equiv(a: &Expr, b: &Expr) -> bool {
    let (Expr::System(left), Expr::System(right)) = (a, b) else {
        return false;
    };
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(lhs, rhs)| chain_equiv(lhs, rhs))
}
