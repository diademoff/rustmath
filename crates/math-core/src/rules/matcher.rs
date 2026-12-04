//! Deterministic structural matcher for rule patterns.
//!
//! Sums and products are matched as canonical n-ary nodes: a binary pattern
//! such as `$a + $b` is tried against every ordered partition of the actual
//! terms in canonical index order, and the number of bindings per rule is
//! capped by [`MAX_BINDINGS_PER_RULE`].

use std::collections::BTreeMap;
use std::collections::BTreeSet;

use crate::ast::{Expr, SymbolId};

use super::pattern::Pattern;

/// Hard cap on bindings produced for one rule against one expression.
pub const MAX_BINDINGS_PER_RULE: usize = 32;

/// One metavariable environment.
pub type Bindings = BTreeMap<String, Expr>;

/// Matches `pat` against `expr` and returns every binding in canonical order.
#[must_use]
pub fn match_pattern(pat: &Pattern, expr: &Expr, target_var: Option<&SymbolId>) -> Vec<Bindings> {
    let mut env = Bindings::new();
    if let Some(var) = target_var {
        env.insert("$target".to_string(), Expr::Symbol(var.clone()));
    }
    let mut out = Vec::new();
    match_into(pat, expr, &env, &mut out);
    let mut seen = BTreeSet::new();
    out.retain(|candidate| seen.insert(candidate.clone()));
    out
}

fn match_into(pat: &Pattern, expr: &Expr, env: &Bindings, out: &mut Vec<Bindings>) {
    if out.len() >= MAX_BINDINGS_PER_RULE || matches!(expr, Expr::Opaque(_)) {
        return;
    }
    match pat {
        Pattern::Var(name) => match env.get(name) {
            Some(bound) if bound != expr => {}
            Some(_) => out.push(env.clone()),
            None => {
                let mut next = env.clone();
                next.insert(name.clone(), expr.clone());
                out.push(next);
            }
        },
        Pattern::Int(_) | Pattern::Const(_) => match_literal(pat, expr, env, out),
        Pattern::Add(pats) => {
            if let Expr::Add(items) = expr {
                match_nary(SeqKind::Add, pats, items, env, out);
            }
        }
        Pattern::Mul(pats) => {
            if let Expr::Mul(items) = expr {
                match_nary(SeqKind::Mul, pats, items, env, out);
            }
        }
        Pattern::Pow(base, exponent) => {
            if let Expr::Pow(item_base, item_exponent) = expr {
                let mut bases = Vec::new();
                match_into(base, item_base, env, &mut bases);
                for bound in bases {
                    match_into(exponent, item_exponent, &bound, out);
                }
            }
        }
        Pattern::Func(kind, args) => {
            if let Expr::Func(item_kind, items) = expr
                && kind == item_kind
                && args.len() == items.len()
            {
                match_sequence(args, items, env, out);
            }
        }
        Pattern::Rel(op, left, right) => {
            if let Expr::Rel(item_op, item_left, item_right) = expr
                && op == item_op
            {
                let mut lefts = Vec::new();
                match_into(left, item_left, env, &mut lefts);
                for bound in lefts {
                    match_into(right, item_right, &bound, out);
                }
            }
        }
    }
}

fn match_literal(pat: &Pattern, expr: &Expr, env: &Bindings, out: &mut Vec<Bindings>) {
    let matches = match (pat, expr) {
        (Pattern::Int(pattern), Expr::Int(value)) => pattern == value,
        (Pattern::Const(pattern), Expr::Const(value)) => pattern == value,
        _ => false,
    };
    if matches {
        out.push(env.clone());
    }
}

fn match_sequence(pats: &[Pattern], items: &[Expr], env: &Bindings, out: &mut Vec<Bindings>) {
    if pats.is_empty() || pats.len() != items.len() {
        return;
    }
    let mut current = vec![env.clone()];
    for (pattern, item) in pats.iter().zip(items) {
        let mut next = Vec::new();
        for bound in &current {
            match_into(pattern, item, bound, &mut next);
        }
        current = next;
        if current.is_empty() {
            return;
        }
    }
    out.extend(current);
}

#[derive(Clone, Copy, Debug)]
enum SeqKind {
    Add,
    Mul,
}

fn combine(kind: SeqKind, mut items: Vec<Expr>) -> Expr {
    if items.len() == 1
        && let Some(single) = items.pop()
    {
        return single;
    }
    match kind {
        SeqKind::Add => Expr::add(items),
        SeqKind::Mul => Expr::mul(items),
    }
}

fn match_nary(
    kind: SeqKind,
    pats: &[Pattern],
    items: &[Expr],
    env: &Bindings,
    out: &mut Vec<Bindings>,
) {
    let available: Vec<usize> = (0..items.len()).collect();
    assign(kind, pats, items, &available, env, out);
}

fn assign(
    kind: SeqKind,
    pats: &[Pattern],
    items: &[Expr],
    available: &[usize],
    env: &Bindings,
    out: &mut Vec<Bindings>,
) {
    if out.len() >= MAX_BINDINGS_PER_RULE {
        return;
    }
    match pats.split_first() {
        None => {
            if available.is_empty() {
                out.push(env.clone());
            }
        }
        Some((last, [])) => {
            if available.is_empty() {
                return;
            }
            let subset = available
                .iter()
                .map(|&index| items[index].clone())
                .collect();
            match_into(last, &combine(kind, subset), env, out);
        }
        Some((first, rest)) => {
            let mut chosen = Vec::new();
            choose(
                kind,
                first,
                rest,
                items,
                available,
                0,
                &mut chosen,
                env,
                out,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn choose(
    kind: SeqKind,
    pat: &Pattern,
    rest: &[Pattern],
    items: &[Expr],
    available: &[usize],
    start: usize,
    chosen: &mut Vec<usize>,
    env: &Bindings,
    out: &mut Vec<Bindings>,
) {
    for index in start..available.len() {
        chosen.push(available[index]);
        if available.len() - chosen.len() >= rest.len() {
            let subset = chosen.iter().map(|&item| items[item].clone()).collect();
            let mut candidates = Vec::new();
            match_into(pat, &combine(kind, subset), env, &mut candidates);
            let remainder: Vec<usize> = available
                .iter()
                .copied()
                .filter(|item| !chosen.contains(item))
                .collect();
            for bound in candidates {
                assign(kind, rest, items, &remainder, &bound, out);
                if out.len() >= MAX_BINDINGS_PER_RULE {
                    return;
                }
            }
        }
        choose(
            kind,
            pat,
            rest,
            items,
            available,
            index + 1,
            chosen,
            env,
            out,
        );
        chosen.pop();
        if out.len() >= MAX_BINDINGS_PER_RULE {
            return;
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    fn pat(text: &str) -> Pattern {
        Pattern::parse(text).unwrap()
    }

    fn add(items: Vec<Expr>) -> Expr {
        Expr::add(items)
    }

    fn mul(items: Vec<Expr>) -> Expr {
        Expr::mul(items)
    }

    #[test]
    fn add_partitions_are_deterministic() {
        let expr = add(vec![Expr::int(2), Expr::int(3)]);
        let bindings = match_pattern(&pat("$a + $b"), &expr, None);
        assert_eq!(bindings.len(), 2);
        assert_eq!(bindings[0]["$a"], Expr::int(2));
        assert_eq!(bindings[0]["$b"], Expr::int(3));
        assert_eq!(bindings[1]["$a"], Expr::int(3));
        assert_eq!(bindings[1]["$b"], Expr::int(2));
    }

    #[test]
    fn mul_partitions_cover_every_order() {
        let expr = mul(vec![Expr::int(2), Expr::int(3), Expr::int(5)]);
        let bindings = match_pattern(&pat("$a * $b"), &expr, None);
        assert_eq!(bindings.len(), 6);
    }

    #[test]
    fn repeated_metavariable_requires_equality() {
        let expr = add(vec![Expr::sym("x"), Expr::sym("x")]);
        assert_eq!(match_pattern(&pat("$a + $a"), &expr, None).len(), 1);
        let other = add(vec![Expr::sym("x"), Expr::sym("y")]);
        assert!(match_pattern(&pat("$a + $a"), &other, None).is_empty());
    }

    #[test]
    fn bindings_are_capped() {
        let expr = add((1..=6).map(Expr::int).collect());
        let bindings = match_pattern(&pat("$a + $b"), &expr, None);
        assert_eq!(bindings.len(), MAX_BINDINGS_PER_RULE);
    }

    #[test]
    fn opaque_never_matches() {
        let node = crate::ast::CoreNode::leaf(crate::ast::CoreNodeType::Constant, "1");
        let expr = Expr::opaque(node);
        assert!(match_pattern(&pat("$a"), &expr, None).is_empty());
    }

    #[test]
    fn target_is_prebound() {
        let var = SymbolId::new("x");
        let bindings = match_pattern(
            &pat("$x + $target"),
            &add(vec![Expr::sym("x"), Expr::sym("x")]),
            Some(&var),
        );
        let bound = bindings
            .iter()
            .find(|env| env["$x"] == Expr::sym("x"))
            .unwrap();
        assert_eq!(bound["$target"], Expr::sym("x"));
    }

    #[test]
    fn mul_repeated_metavariable_matches() {
        let expr = mul(vec![Expr::sym("x"), Expr::sym("x")]);
        assert_eq!(match_pattern(&pat("$a * $a"), &expr, None).len(), 1);
    }

    #[test]
    fn power_and_function_match_structurally() {
        let expr = Expr::pow(Expr::sym("x"), Expr::int(2));
        assert_eq!(match_pattern(&pat("$b ^ $e"), &expr, None).len(), 1);
        let root = Expr::func(crate::ast::FuncKind::Sqrt, vec![Expr::sym("x")]);
        assert_eq!(match_pattern(&pat("sqrt($a)"), &root, None).len(), 1);
    }

    #[test]
    fn relations_require_the_same_operator() {
        let expr = Expr::rel(crate::ast::RelOp::Eq, Expr::int(1), Expr::int(2));
        assert_eq!(match_pattern(&pat("$a = $b"), &expr, None).len(), 1);
        assert!(match_pattern(&pat("$a != $b"), &expr, None).is_empty());
    }
}
