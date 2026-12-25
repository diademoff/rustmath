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

/// Structural no-op: identical, or changed only by associative regrouping.
///
/// Semantic equivalence is deliberately excluded: a rewrite may simplify an
/// expression into an equivalent form without being a no-op.
pub(crate) fn is_no_op(a: &Expr, b: &Expr) -> bool {
    a == b || assoc_equiv_depth(a, b, 0, false)
}

/// Commutative-associative equality for sums and products.
///
/// Textbook rewrites regroup nested sums, so an anchored first step must be
/// accepted when it only changes the bracketing or order of additive terms.
fn assoc_equiv(a: &Expr, b: &Expr) -> bool {
    assoc_equiv_depth(a, b, 0, true)
}

fn assoc_equiv_depth(a: &Expr, b: &Expr, depth: usize, fold: bool) -> bool {
    if depth > MAX_ASSOC_DEPTH {
        return false;
    }
    if a == b {
        return true;
    }
    if fold && eval::equivalent(a, b) {
        return true;
    }
    let next = depth + 1;
    if let Some(result) = calculus_equiv(a, b, next, fold) {
        return result;
    }
    match (a, b) {
        (Expr::Add(left), Expr::Add(right)) => multiset_equiv(left, right, true, next, fold),
        (Expr::Mul(left), Expr::Mul(right)) => multiset_equiv(left, right, false, next, fold),
        (Expr::Pow(lb, le), Expr::Pow(rb, re)) => {
            assoc_equiv_depth(lb, rb, next, fold) && assoc_equiv_depth(le, re, next, fold)
        }
        (Expr::Func(lk, la), Expr::Func(rk, ra)) => {
            (lk == rk && children_equiv(la, ra, next, fold))
                || log10_alias_equiv(*lk, la, *rk, ra, next, fold)
        }
        (Expr::Rel(lo, ll, lr), Expr::Rel(ro, rl, rr)) => {
            lo == ro
                && assoc_equiv_depth(ll, rl, next, fold)
                && assoc_equiv_depth(lr, rr, next, fold)
        }
        (Expr::System(left), Expr::System(right)) => children_equiv(left, right, next, fold),
        _ => false,
    }
}

fn log10_alias_equiv(
    lk: crate::ast::FuncKind,
    la: &[Expr],
    rk: crate::ast::FuncKind,
    ra: &[Expr],
    next: usize,
    fold: bool,
) -> bool {
    use crate::ast::FuncKind;
    match (lk, la, rk, ra) {
        (FuncKind::Log, [lx, lb], FuncKind::Log10, [rx])
        | (FuncKind::Log10, [rx], FuncKind::Log, [lx, lb]) => {
            *lb == Expr::int(10) && assoc_equiv_depth(lx, rx, next, fold)
        }
        _ => false,
    }
}

/// Recurses through the M3 calculus wrappers.
fn calculus_equiv(a: &Expr, b: &Expr, next: usize, fold: bool) -> Option<bool> {
    match (a, b) {
        (
            Expr::Deriv {
                body: lb,
                var: lv,
                order: lo,
            },
            Expr::Deriv {
                body: rb,
                var: rv,
                order: ro,
            },
        ) => Some(lv == rv && lo == ro && assoc_equiv_depth(lb, rb, next, fold)),
        (
            Expr::Limit {
                body: lb,
                var: lv,
                point: lp,
                dir: ld,
            },
            Expr::Limit {
                body: rb,
                var: rv,
                point: rp,
                dir: rd,
            },
        ) => Some(
            lv == rv
                && ld == rd
                && assoc_equiv_depth(lb, rb, next, fold)
                && assoc_equiv_depth(lp, rp, next, fold),
        ),
        _ => integral_equiv(a, b, next, fold),
    }
}

fn integral_equiv(a: &Expr, b: &Expr, next: usize, fold: bool) -> Option<bool> {
    match (a, b) {
        (
            Expr::Integral {
                body: lb,
                var: lv,
                bounds: lbo,
            },
            Expr::Integral {
                body: rb,
                var: rv,
                bounds: rbo,
            },
        ) => Some(
            lv == rv
                && assoc_equiv_depth(lb, rb, next, fold)
                && match (lbo, rbo) {
                    (None, None) => true,
                    (Some((ll, lu)), Some((rl, ru))) => {
                        assoc_equiv_depth(ll, rl, next, fold)
                            && assoc_equiv_depth(lu, ru, next, fold)
                    }
                    _ => false,
                },
        ),
        (
            Expr::EvalBar {
                body: lb,
                var: lv,
                lower: ll,
                upper: lu,
            },
            Expr::EvalBar {
                body: rb,
                var: rv,
                lower: rl,
                upper: ru,
            },
        ) => Some(
            lv == rv
                && assoc_equiv_depth(lb, rb, next, fold)
                && assoc_equiv_depth(ll, rl, next, fold)
                && assoc_equiv_depth(lu, ru, next, fold),
        ),
        _ => m4_equiv(a, b, next, fold),
    }
}

/// Recurses through the M4 sum, matrix, determinant and function-call nodes.
fn m4_equiv(a: &Expr, b: &Expr, next: usize, fold: bool) -> Option<bool> {
    match (a, b) {
        (
            Expr::Sum {
                body: lb,
                var: lv,
                lower: ll,
                upper: lu,
            },
            Expr::Sum {
                body: rb,
                var: rv,
                lower: rl,
                upper: ru,
            },
        ) => Some(
            lv == rv
                && assoc_equiv_depth(lb, rb, next, fold)
                && assoc_equiv_depth(ll, rl, next, fold)
                && assoc_equiv_depth(lu, ru, next, fold),
        ),
        (Expr::Matrix(left), Expr::Matrix(right)) => Some(
            left.len() == right.len()
                && left
                    .iter()
                    .zip(right)
                    .all(|(l, r)| children_equiv(l, r, next, fold)),
        ),
        (Expr::Det(left), Expr::Det(right)) => Some(assoc_equiv_depth(left, right, next, fold)),
        (
            Expr::FuncCall {
                name: ln,
                order: lo,
                args: la,
            },
            Expr::FuncCall {
                name: rn,
                order: ro,
                args: ra,
            },
        ) => Some(ln == rn && lo == ro && children_equiv(la, ra, next, fold)),
        _ => None,
    }
}

fn children_equiv(left: &[Expr], right: &[Expr], depth: usize, fold: bool) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(l, r)| assoc_equiv_depth(l, r, depth, fold))
}

fn multiset_equiv(left: &[Expr], right: &[Expr], sums: bool, depth: usize, fold: bool) -> bool {
    let left = flatten(left, sums, depth);
    let right = flatten(right, sums, depth);
    if left.len() > MAX_ASSOC_LEN || right.len() > MAX_ASSOC_LEN {
        return false;
    }
    if !sums && (left.iter().any(has_matrix) || right.iter().any(has_matrix)) {
        return children_equiv(&left, &right, depth, fold);
    }
    if fold {
        let (left_const, left_rest): (Vec<_>, Vec<_>) = left
            .iter()
            .cloned()
            .partition(|item| item.free_symbols().is_empty());
        let (right_const, right_rest): (Vec<_>, Vec<_>) = right
            .iter()
            .cloned()
            .partition(|item| item.free_symbols().is_empty());
        if eval::equivalent(
            &constant_group(&left_const, sums),
            &constant_group(&right_const, sums),
        ) && pair_multiset(left_rest, right_rest, depth, fold)
        {
            return true;
        }
    }
    pair_multiset(left, right, depth, fold)
}

fn has_matrix(expr: &Expr) -> bool {
    matches!(expr, Expr::Matrix(_)) || expr.any_child(has_matrix)
}

fn constant_group(items: &[Expr], sums: bool) -> Expr {
    if items.is_empty() {
        return Expr::int(if sums { 0 } else { 1 });
    }
    if sums {
        Expr::add(items.to_vec())
    } else {
        Expr::mul(items.to_vec())
    }
}

fn pair_multiset(mut left: Vec<Expr>, right: Vec<Expr>, depth: usize, fold: bool) -> bool {
    if left.len() != right.len() {
        return false;
    }
    for item in right {
        let Some(index) = left
            .iter()
            .position(|candidate| assoc_equiv_depth(candidate, &item, depth, fold))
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
    let side = |left: &Expr, right: &Expr| {
        eval::equivalent(left, right) || assoc_equiv_depth(left, right, 0, true)
    };
    (side(l1, l2) && side(r1, r2)) || (*op_a == RelOp::Eq && side(l1, r2) && side(r1, l2))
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
