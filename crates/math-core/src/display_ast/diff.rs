//! Deterministic semantic diff annotation for presentation trees.
//!
//! Annotations are presentation-only: they never feed back into equality,
//! canonicalization or verification.

use super::{DiffRole, DisplayNode, DisplayNodeKind};
use crate::ast::{LimitStepKind, Obligation};
use DisplayNodeKind::*;

/// Annotates both sides of a transform step with semantic diff roles.
///
/// Identical sides stay unannotated. Removed terms and cancelled common
/// fraction factors are marked on `before`; new terms are marked on `after`.
pub fn annotate_step_diff(
    before: &mut DisplayNode,
    after: &mut DisplayNode,
    obligation: &Obligation,
) {
    if same_node(before, after) {
        return;
    }
    let added = if is_substitution(obligation) {
        DiffRole::Substituted
    } else {
        DiffRole::Added
    };
    annotate_nodes(before, after, added);
    if !has_any_diff(before) && !has_any_diff(after) {
        let after_role = if added == DiffRole::Substituted {
            DiffRole::Substituted
        } else {
            DiffRole::Changed
        };
        before.diff = Some(DiffRole::Changed);
        after.diff = Some(after_role);
    }
}

fn has_any_diff(node: &DisplayNode) -> bool {
    if node.diff.is_some() {
        return true;
    }
    match &node.node {
        Atom { .. } | IntervalSet { .. } => false,
        Unary { arg, .. } | Delimited { inner: arg, .. } | Prime { base: arg, .. } => {
            has_any_diff(arg)
        }
        Add { terms: xs } | Mul { factors: xs } | Stack { rows: xs, .. } => {
            xs.iter().any(has_any_diff)
        }
        Frac { num: a, den: b }
        | Pow { base: a, exp: b }
        | Sub { base: a, index: b }
        | PlusMinus { left: a, right: b }
        | Rel {
            left: a, right: b, ..
        }
        | Binom { n: a, r: b, .. } => has_any_diff(a) || has_any_diff(b),
        Mixed { whole, num, den } => has_any_diff(whole) || has_any_diff(num) || has_any_diff(den),
        Root { degree, radicand } => {
            degree.as_deref().is_some_and(has_any_diff) || has_any_diff(radicand)
        }
        Func {
            base, exp, args, ..
        } => {
            base.as_deref().is_some_and(has_any_diff)
                || exp.as_deref().is_some_and(has_any_diff)
                || args.iter().any(has_any_diff)
        }
        Deriv { body, .. } => has_any_diff(body),
        Limit { point, body, .. } => has_any_diff(point) || has_any_diff(body),
        Integral {
            lower, upper, body, ..
        } => {
            lower.as_deref().is_some_and(has_any_diff)
                || upper.as_deref().is_some_and(has_any_diff)
                || has_any_diff(body)
        }
        EvalBar {
            body, lower, upper, ..
        }
        | Sigma {
            lower, upper, body, ..
        } => has_any_diff(body) || has_any_diff(lower) || has_any_diff(upper),
        Matrix { rows, .. } => rows.iter().any(|r| r.iter().any(has_any_diff)),
    }
}

/// True when `after` replaces a variable rather than adding a fresh term.
fn is_substitution(obligation: &Obligation) -> bool {
    matches!(
        obligation,
        Obligation::Substitution
            | Obligation::IntegralStep { subst: Some(_) }
            | Obligation::AntiderivativeBackSubst { .. }
            | Obligation::LimitStep {
                kind: LimitStepKind::Subst { .. }
            }
            | Obligation::SystemSubstitution
            | Obligation::ApplyInjective { .. }
    )
}

fn same_node(left: &DisplayNode, right: &DisplayNode) -> bool {
    left.node == right.node
}

fn annotate_nodes(before: &mut DisplayNode, after: &mut DisplayNode, added: DiffRole) {
    if same_node(before, after) {
        return;
    }
    let missing = if matches!(&before.node, Frac { .. }) {
        missing_common_factors(before, after)
    } else {
        Vec::new()
    };
    if annotate_kind(&mut before.node, &mut after.node, added, &missing) {
        let after_role = if added == DiffRole::Substituted {
            DiffRole::Substituted
        } else {
            DiffRole::Changed
        };
        before.diff.get_or_insert(DiffRole::Changed);
        after.diff.get_or_insert(after_role);
    }
}

/// Handles the semantic containers plus the shapes that keep child slots.
#[rustfmt::skip]
fn annotate_kind(
    before: &mut DisplayNodeKind, after: &mut DisplayNodeKind, added: DiffRole,
    missing: &[DisplayNodeKind],
) -> bool {
    match (before, after) {
        (Add { terms: t1 }, Add { terms: t2 }) => { annotate_terms(t1, t2, added); false }
        (Mul { factors: f1 }, Mul { factors: f2 }) => { annotate_terms(f1, f2, added); false }
        (Frac { num: n1, den: d1 }, after_kind) => {
            mark_cancelled(n1, d1, missing);
            if let Frac { num: n2, den: d2 } = after_kind {
                annotate_nodes(n1, n2, added);
                annotate_nodes(d1, d2, added);
                false
            } else {
                missing.is_empty()
            }
        }
        (Rel { op: o1, left: l1, right: r1 }, Rel { op: o2, left: l2, right: r2 }) => {
            annotate_nodes(l1, l2, added);
            annotate_nodes(r1, r2, added);
            o1 != o2
        }
        (Stack { rows: r1, .. }, Stack { rows: r2, .. }) => {
            annotate_rows(r1, r2, added);
            false
        }
        (Unary { op: o1, arg: a1 }, Unary { op: o2, arg: a2 }) if o1 == o2 => {
            annotate_nodes(a1, a2, added);
            false
        }
        (Delimited { kind: k1, inner: i1 }, Delimited { kind: k2, inner: i2 }) if k1 == k2 => {
            annotate_nodes(i1, i2, added);
            false
        }
        (Matrix { delim: d1, augmented_col: c1, rows: r1 },
         Matrix { delim: d2, augmented_col: c2, rows: r2 })
            if d1 == d2 && c1 == c2 && r1.len() == r2.len() =>
        {
            for (row1, row2) in r1.iter_mut().zip(r2.iter_mut()) {
                annotate_rows(row1, row2, added);
            }
            false
        }
        (left, right) => annotate_compound(left, right, added),
    }
}

/// Recurses into operator slots and flags changed heads.
#[rustfmt::skip]
fn annotate_compound(
    before: &mut DisplayNodeKind, after: &mut DisplayNodeKind, added: DiffRole,
) -> bool {
    match (before, after) {
        (Pow { base: b1, exp: e1 }, Pow { base: b2, exp: e2 }) => {
            annotate_nodes(b1, b2, added);
            annotate_nodes(e1, e2, added);
            false
        }
        (Mixed { whole: w1, num: n1, den: d1 }, Mixed { whole: w2, num: n2, den: d2 }) => {
            annotate_nodes(w1, w2, added);
            annotate_nodes(n1, n2, added);
            annotate_nodes(d1, d2, added);
            false
        }
        (Root { degree: d1, radicand: r1 }, Root { degree: d2, radicand: r2 }) => {
            let changed = annotate_opt(d1, d2, added);
            annotate_nodes(r1, r2, added);
            changed
        }
        (Func { name: n1, order: o1, base: b1, exp: e1, args: a1 },
         Func { name: n2, order: o2, base: b2, exp: e2, args: a2 }) => {
            let mut changed = n1 != n2 || o1 != o2;
            changed |= annotate_opt(b1, b2, added);
            changed |= annotate_opt(e1, e2, added);
            annotate_rows(a1, a2, added);
            changed
        }
        (left, right) => annotate_calculus(left, right, added).unwrap_or(true),
    }
}

/// Calculus constructs recurse into their bodies and flag changed heads.
#[rustfmt::skip]
fn annotate_calculus(
    before: &mut DisplayNodeKind, after: &mut DisplayNodeKind, added: DiffRole,
) -> Option<bool> {
    match (before, after) {
        (Deriv { order: o1, var: v1, body: b1 },
         Deriv { order: o2, var: v2, body: b2 }) => {
            annotate_nodes(b1, b2, added);
            Some(o1 != o2 || v1 != v2)
        }
        (Limit { var: v1, point: p1, dir: d1, body: b1 },
         Limit { var: v2, point: p2, dir: d2, body: b2 }) => {
            annotate_nodes(p1, p2, added);
            annotate_nodes(b1, b2, added);
            Some(v1 != v2 || d1 != d2)
        }
        (left, right) => annotate_integral(left, right, added),
    }
}

/// Integral bodies and evaluation bars recurse into their bound slots.
#[rustfmt::skip]
fn annotate_integral(
    before: &mut DisplayNodeKind, after: &mut DisplayNodeKind, added: DiffRole,
) -> Option<bool> {
    match (before, after) {
        (Integral { lower: l1, upper: u1, body: b1, var: v1 },
         Integral { lower: l2, upper: u2, body: b2, var: v2 }) => {
            let mut changed = annotate_opt(l1, l2, added);
            changed |= annotate_opt(u1, u2, added);
            annotate_nodes(b1, b2, added);
            Some(v1 != v2 || changed)
        }
        (EvalBar { body: b1, var: v1, lower: l1, upper: u1 },
         EvalBar { body: b2, var: v2, lower: l2, upper: u2 }) => {
            annotate_nodes(b1, b2, added);
            annotate_nodes(l1, l2, added);
            annotate_nodes(u1, u2, added);
            Some(v1 != v2)
        }
        _ => None,
    }
}

fn annotate_opt(
    before: &mut Option<Box<DisplayNode>>,
    after: &mut Option<Box<DisplayNode>>,
    added: DiffRole,
) -> bool {
    match (before.as_deref_mut(), after.as_deref_mut()) {
        (Some(b), Some(a)) => {
            annotate_nodes(b, a, added);
            false
        }
        (None, None) => false,
        _ => true,
    }
}

fn annotate_rows(before: &mut [DisplayNode], after: &mut [DisplayNode], added: DiffRole) {
    let paired = before.len().min(after.len());
    for (b, a) in before.iter_mut().zip(after.iter_mut()) {
        annotate_nodes(b, a, added);
    }
    for node in before.iter_mut().skip(paired) {
        node.diff = Some(DiffRole::Cancelled);
    }
    for node in after.iter_mut().skip(paired) {
        node.diff = Some(added);
    }
}

fn numeric(node: &DisplayNode) -> bool {
    match &node.node {
        Atom { kind, .. } => *kind == super::AtomKind::Number,
        Frac { num, den } => numeric(num) && numeric(den),
        Pow { base, exp } => numeric(base) && numeric(exp),
        Add { terms } | Mul { factors: terms } => terms.iter().all(numeric),
        Unary { arg, .. } | Delimited { inner: arg, .. } => numeric(arg),
        Root { degree, radicand } => degree.as_deref().is_none_or(numeric) && numeric(radicand),
        _ => false,
    }
}

/// Multiset match: only elements that survive unchanged count as context.
fn annotate_terms(before: &mut [DisplayNode], after: &mut [DisplayNode], added: DiffRole) {
    let mut matched_before = vec![false; before.len()];
    let mut matched_after = vec![false; after.len()];
    for (i, b) in before.iter().enumerate() {
        let pair = (0..after.len()).find(|&j| !matched_after[j] && same_node(b, &after[j]));
        if let Some(j) = pair {
            matched_before[i] = true;
            matched_after[j] = true;
        }
    }
    for (i, node) in before.iter_mut().enumerate() {
        if matched_before[i] {
            continue;
        }
        if added != DiffRole::Substituted
            && matched_after.get(i) == Some(&false)
            && !matches!(node.node, Atom { .. })
            && numeric(node)
            && numeric(&after[i])
        {
            annotate_nodes(node, &mut after[i], added);
            matched_after[i] = true;
        } else {
            node.diff = Some(DiffRole::Cancelled);
        }
    }
    let all_matched = matched_before.iter().all(|&m| m) && matched_after.iter().all(|&m| m);
    if all_matched && before.len() == after.len() {
        for (b, a) in before.iter_mut().zip(after.iter_mut()) {
            if !same_node(b, a) {
                b.diff.get_or_insert(DiffRole::Changed);
                a.diff.get_or_insert(DiffRole::Changed);
            }
        }
        return;
    }
    for (j, node) in after.iter_mut().enumerate() {
        if !matched_after[j] {
            node.diff = Some(added);
        }
    }
}

fn flatten_factors(node: &DisplayNode) -> Vec<&DisplayNode> {
    match &node.node {
        Mul { factors } => factors.iter().collect(),
        _ => vec![node],
    }
}

/// Factors still exposed after the rewrite; a factor absent here disappeared.
fn exposed_factors(node: &DisplayNode) -> Vec<&DisplayNode> {
    match &node.node {
        Frac { num, den } => {
            let mut out = flatten_factors(num);
            out.extend(flatten_factors(den));
            out
        }
        _ => flatten_factors(node),
    }
}

fn missing_common_factors(before: &DisplayNode, after: &DisplayNode) -> Vec<DisplayNodeKind> {
    let Frac { num, den } = &before.node else {
        return Vec::new();
    };
    let denominator = flatten_factors(den);
    let remaining = exposed_factors(after);
    let mut missing = Vec::new();
    for factor in flatten_factors(num) {
        if denominator.iter().any(|other| same_node(other, factor))
            && !remaining.iter().any(|other| same_node(other, factor))
            && !missing.contains(&factor.node)
        {
            missing.push(factor.node.clone());
        }
    }
    missing
}

fn mark_cancelled(num: &mut DisplayNode, den: &mut DisplayNode, missing: &[DisplayNodeKind]) {
    for node in [num, den] {
        if missing.contains(&node.node) {
            node.diff = Some(DiffRole::Cancelled);
        } else if let Mul { factors } = &mut node.node {
            for factor in factors {
                if missing.contains(&factor.node) {
                    factor.diff = Some(DiffRole::Cancelled);
                }
            }
        }
    }
}
