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
    assoc_equiv(a, b) || trig_equiv::equivalent(a, b)
}

const MAX_ASSOC_DEPTH: usize = 64;
const MAX_ASSOC_LEN: usize = 64;

/// Commutative-associative equality for sums and products.
///
/// Textbook rewrites regroup nested sums, so an anchored first step must be
/// accepted when it only changes the bracketing or order of additive terms.
fn assoc_equiv(a: &Expr, b: &Expr) -> bool {
    assoc_equiv_depth(a, b, 0)
}

fn assoc_equiv_depth(a: &Expr, b: &Expr, depth: usize) -> bool {
    if depth > MAX_ASSOC_DEPTH {
        return false;
    }
    if a == b {
        return true;
    }
    let next = depth + 1;
    match (a, b) {
        (Expr::Add(left), Expr::Add(right)) => multiset_equiv(left, right, true, next),
        (Expr::Mul(left), Expr::Mul(right)) => multiset_equiv(left, right, false, next),
        (Expr::Pow(lb, le), Expr::Pow(rb, re)) => {
            assoc_equiv_depth(lb, rb, next) && assoc_equiv_depth(le, re, next)
        }
        (Expr::Func(lk, la), Expr::Func(rk, ra)) => {
            lk == rk
                && la.len() == ra.len()
                && la
                    .iter()
                    .zip(ra)
                    .all(|(l, r)| assoc_equiv_depth(l, r, next))
        }
        (Expr::Rel(lo, ll, lr), Expr::Rel(ro, rl, rr)) => {
            lo == ro && assoc_equiv_depth(ll, rl, next) && assoc_equiv_depth(lr, rr, next)
        }
        _ => false,
    }
}

fn multiset_equiv(left: &[Expr], right: &[Expr], sums: bool, depth: usize) -> bool {
    let mut left = flatten(left, sums, depth);
    let right = flatten(right, sums, depth);
    if left.len() != right.len() || left.len() > MAX_ASSOC_LEN {
        return false;
    }
    for item in right {
        let Some(index) = left
            .iter()
            .position(|candidate| assoc_equiv_depth(candidate, &item, depth))
        else {
            return false;
        };
        left.remove(index);
    }
    true
}

fn flatten(items: &[Expr], sums: bool, depth: usize) -> Vec<Expr> {
    if depth > MAX_ASSOC_DEPTH {
        return items.to_vec();
    }
    let mut flat = Vec::new();
    for item in items {
        if flat.len() > MAX_ASSOC_LEN {
            break;
        }
        match (sums, item) {
            (true, Expr::Add(children)) => flat.extend(flatten(children, true, depth + 1)),
            (false, Expr::Mul(children)) => flat.extend(flatten(children, false, depth + 1)),
            _ => flat.push(item.clone()),
        }
    }
    flat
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
