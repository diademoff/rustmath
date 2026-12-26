//! Exact real-line partitions with rational or quadratic-surd endpoints.
use std::collections::BTreeSet;

use crate::ast::{Expr, Guard, RelOp, SymbolId};
use crate::canon::interval::real_set::RealSet;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::{UniPoly, total_polynomial};

/// Normalize the relation with the parameter on the left. Only a constant
/// expression independent of every variable may contribute a surd endpoint.
pub(super) fn linear_boundary(
    expr: &Expr,
    op: RelOp,
    param: &SymbolId,
) -> Option<(RelOp, QuadSurd)> {
    if let Expr::Mul(parts) = expr
        && let [Expr::Int(n), sub] = parts.as_slice()
        && n.to_i64() == Some(-1)
    {
        return linear_boundary(sub, reversed(op), param);
    }
    if total_polynomial(expr) {
        let uni = UniPoly::from_expr(expr, param).ok()??;
        if uni.degree() != Some(1) {
            return None;
        }
        let a = uni.coeff(1);
        let root = uni.coeff(0).neg_val().checked_div(&a).ok()?;
        let normalized = if a.is_negative() { reversed(op) } else { op };
        return Some((normalized, QuadSurd::from_rat(&root)));
    }
    let Expr::Add(parts) = expr else { return None };
    let [Expr::Symbol(s), c] = parts.as_slice() else {
        return None;
    };
    if s != param || !c.free_symbols().is_empty() {
        return None;
    }
    let v = super::exact_eval::constant_expr_value(c)?;
    let root = QuadSurd::from_rat(&Rat::zero()).checked_sub(&v).ok()?;
    Some((op, root))
}

pub(super) fn linear_1d_complete(conditions: &[BTreeSet<Guard>]) -> bool {
    disjoint_cover(conditions) == Some(true)
}

fn disjoint_cover(conditions: &[BTreeSet<Guard>]) -> Option<bool> {
    let param = conditions
        .iter()
        .flatten()
        .next()?
        .lhs()
        .free_symbols()
        .pop_first()?;
    let mut covered = RealSet::empty();
    for cond in conditions {
        let mut region = RealSet::all();
        for guard in cond {
            let (op, root) = linear_boundary(guard.lhs(), guard.op(), &param)?;
            region = region.intersect(&RealSet::relation(op, root)?)?;
        }
        if region.is_empty() || !covered.intersect(&region)?.is_empty() {
            return Some(false);
        }
        covered = covered.union(&region)?;
    }
    covered.equals(&RealSet::all())
}

fn reversed(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}
