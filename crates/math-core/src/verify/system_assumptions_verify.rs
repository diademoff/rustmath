//! Independent TCB verification for system-carried domain assumptions
//! (`system(expr, a >= 0, b <= 0, ...)`).
//!
//! Verifies that every assumption declared in the original `Expr::System` is
//! present in `ctx.active_domain.constraints`, and proves `abs(v) = v` (for
//! `v >= 0` / `v > 0`) or `abs(v) = -v` (for `v <= 0` / `v < 0`) strictly
//! from the active domain constraints without calling the canonicalizer.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{BaseSet, Constraint, Expr, FuncKind, RelOp, Step, SymbolId};

use super::eval;
use super::obligations::VerificationContext;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SignFact {
    NonNeg,
    NonPos,
}

/// Extracts sign facts `v >= 0` or `v <= 0` directly from `Constraint`s in `domain`.
pub(crate) fn extract_sign_facts(
    constraints: &std::collections::BTreeSet<Constraint>,
) -> BTreeMap<SymbolId, SignFact> {
    let mut facts = BTreeMap::new();
    for c in constraints {
        match c {
            Constraint::Positive(e) | Constraint::NonNegative(e) => {
                if let Some((sym, neg)) = single_signed_var(e) {
                    facts.insert(
                        sym,
                        if neg {
                            SignFact::NonPos
                        } else {
                            SignFact::NonNeg
                        },
                    );
                }
            }
            Constraint::Negative(e) => {
                if let Some((sym, neg)) = single_signed_var(e) {
                    facts.insert(
                        sym,
                        if neg {
                            SignFact::NonNeg
                        } else {
                            SignFact::NonPos
                        },
                    );
                }
            }
            _ => {}
        }
    }
    facts
}

fn single_signed_var(expr: &Expr) -> Option<(SymbolId, bool)> {
    match expr {
        Expr::Symbol(s) => Some((s.clone(), false)),
        Expr::Mul(items) => {
            if let [Expr::Int(k), Expr::Symbol(s)] = items.as_slice() {
                if k.is_positive() {
                    return Some((s.clone(), false));
                }
                if k.is_negative() {
                    return Some((s.clone(), true));
                }
            }
            if let [Expr::Symbol(s), Expr::Int(k)] = items.as_slice() {
                if k.is_positive() {
                    return Some((s.clone(), false));
                }
                if k.is_negative() {
                    return Some((s.clone(), true));
                }
            }
            None
        }
        _ => None,
    }
}

/// Converts a single relation constraint (`a >= 0`, `b <= 0`, `a != 0`, `0 < a`, etc.)
/// into its canonical TCB [`Constraint`].
pub(crate) fn rel_to_constraint(expr: &Expr) -> Option<Constraint> {
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let diff = if is_zero(r) {
        l.as_ref().clone()
    } else if is_zero(l) {
        neg_expr(r)
    } else {
        Expr::add(vec![l.as_ref().clone(), neg_expr(r)])
    };
    match op {
        RelOp::Neq => Some(Constraint::non_zero(diff)),
        RelOp::Gt => Some(Constraint::positive(diff)),
        RelOp::Ge => Some(Constraint::non_negative(diff)),
        RelOp::Lt => Some(Constraint::negative(diff)),
        RelOp::Le => Some(Constraint::non_negative(neg_expr(&diff))),
        RelOp::Eq => None,
    }
}

fn is_zero(e: &Expr) -> bool {
    matches!(e, Expr::Int(i) if i.is_zero())
}

fn neg_expr(e: &Expr) -> Expr {
    match e {
        Expr::Mul(items) if matches!(items.first(), Some(Expr::Int(i)) if *i == crate::num::Int::from_i64(-1)) => {
            if items.len() == 2 {
                items[1].clone()
            } else {
                Expr::mul(items[1..].to_vec())
            }
        }
        Expr::Int(i) => Expr::Int(i.neg_val()),
        _ => Expr::mul(vec![Expr::int(-1), e.clone()]),
    }
}

/// Verifies an `ExprIdentity` step where `ctx.active_domain` carries sign assumptions
/// or where step 0 unwraps `system(expr, cond1, ...)` into `expr`.
pub(crate) fn check_under_assumptions(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real {
        return false;
    }
    // Step 0 unwrapping `system(expr, conds...) -> expr` when every cond is recorded in active_domain.
    if let Expr::System(items) = &step.before
        && items.len() >= 2
        && !matches!(items[0], Expr::Rel(..))
        && step.after == items[0]
        && items[1..].iter().all(|c| {
            rel_to_constraint(c).is_some_and(|con| ctx.active_domain.constraints.contains(&con))
        })
    {
        return true;
    }
    let facts = extract_sign_facts(&ctx.active_domain.constraints);
    if facts.is_empty() {
        return false;
    }
    let before_res = resolve_abs_and_even_roots(&step.before, &facts);
    let after_res = resolve_abs_and_even_roots(&step.after, &facts);
    eval::eval_diff_is_zero(&before_res, &after_res)
        || super::calc_deriv_equiv::equivalent_in_domain(&before_res, &after_res, ctx.active_domain)
}

/// Soundly resolves `abs(v)` and `root(2k, u)` under proved variable sign facts in `facts`.
pub(crate) fn resolve_abs_and_even_roots(
    expr: &Expr,
    facts: &BTreeMap<SymbolId, SignFact>,
) -> Expr {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = resolve_abs_and_even_roots(&args[0], facts);
            if let Some(sign) = expr_sign_under(&inner, facts) {
                return match sign {
                    SignFact::NonNeg => inner,
                    SignFact::NonPos => neg_expr(&inner),
                };
            }
            Expr::func(FuncKind::Abs, vec![inner])
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let inner = resolve_abs_and_even_roots(&args[0], facts);
            extract_even_root(2, &inner, facts)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let inner = resolve_abs_and_even_roots(&args[1], facts);
            if let Expr::Int(d) = &args[0]
                && let Some(n) = d.to_i64()
                && n >= 2
                && n % 2 == 0
                && n <= 12
            {
                return extract_even_root(n, &inner, facts);
            }
            Expr::func(FuncKind::Root, vec![args[0].clone(), inner])
        }
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| resolve_abs_and_even_roots(x, facts))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| resolve_abs_and_even_roots(x, facts))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            resolve_abs_and_even_roots(b, facts),
            resolve_abs_and_even_roots(e, facts),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|x| resolve_abs_and_even_roots(x, facts))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn expr_sign_under(expr: &Expr, facts: &BTreeMap<SymbolId, SignFact>) -> Option<SignFact> {
    match expr {
        Expr::Symbol(s) => facts.get(s).copied(),
        Expr::Int(i) if !i.is_negative() => Some(SignFact::NonNeg),
        Expr::Int(_) => Some(SignFact::NonPos),
        Expr::Pow(b, e) => {
            if let Expr::Int(k) = e.as_ref()
                && let Some(n) = k.to_i64()
                && n >= 0
            {
                if n % 2 == 0 {
                    return Some(SignFact::NonNeg);
                }
                return expr_sign_under(b, facts);
            }
            None
        }
        Expr::Mul(items) => {
            let mut neg = false;
            for item in items {
                match expr_sign_under(item, facts)? {
                    SignFact::NonNeg => {}
                    SignFact::NonPos => neg = !neg,
                }
            }
            Some(if neg {
                SignFact::NonPos
            } else {
                SignFact::NonNeg
            })
        }
        _ => None,
    }
}

fn extract_even_root(deg: i64, inner: &Expr, facts: &BTreeMap<SymbolId, SignFact>) -> Expr {
    let mut outer: Vec<Expr> = Vec::new();
    let mut rem: Vec<Expr> = Vec::new();
    let factors = match inner {
        Expr::Mul(xs) => xs.clone(),
        other => vec![other.clone()],
    };
    for f in factors {
        if let Expr::Int(n_val) = &f
            && let Some(v) = n_val.to_i64()
            && v > 1
        {
            let (out_k, rem_k) = split_int_nth_power(v, deg);
            if out_k > 1 {
                outer.push(Expr::int(out_k));
            }
            if rem_k > 1 {
                rem.push(Expr::int(rem_k));
            }
            continue;
        }
        if let Expr::Pow(base, exp) = &f
            && let Expr::Int(k) = exp.as_ref()
            && let Some(e) = k.to_i64()
            && e >= deg
        {
            push_extracted_power(base, e, deg, facts, &mut outer, &mut rem);
            continue;
        }
        rem.push(f);
    }
    if outer.is_empty() {
        return make_root(deg, inner.clone());
    }
    if !rem.is_empty() {
        let rem_expr = if rem.len() == 1 {
            rem.remove(0)
        } else {
            Expr::mul(rem)
        };
        outer.push(make_root(deg, rem_expr));
    }
    if outer.len() == 1 {
        outer.remove(0)
    } else {
        Expr::mul(outer)
    }
}

fn push_extracted_power(
    base: &Expr,
    e: i64,
    deg: i64,
    facts: &BTreeMap<SymbolId, SignFact>,
    outer: &mut Vec<Expr>,
    rem: &mut Vec<Expr>,
) {
    let (q, r) = (e / deg, e % deg);
    let base_abs = match expr_sign_under(base, facts) {
        Some(SignFact::NonNeg) => base.clone(),
        Some(SignFact::NonPos) => neg_expr(base),
        None if q % 2 == 0 => base.clone(),
        None => Expr::func(FuncKind::Abs, vec![base.clone()]),
    };
    outer.push(if q == 1 {
        base_abs
    } else {
        Expr::pow(base_abs, Expr::int(q))
    });
    if r == 1 {
        rem.push(base.clone());
    } else if r > 1 {
        rem.push(Expr::pow(base.clone(), Expr::int(r)));
    }
}

fn split_int_nth_power(mut v: i64, deg: i64) -> (i64, i64) {
    let mut out = 1i64;
    let mut rem = 1i64;
    let mut p = 2i64;
    while p * p <= v && p <= 97 {
        let mut cnt = 0i64;
        while v % p == 0 {
            v /= p;
            cnt += 1;
        }
        let q = cnt / deg;
        let r = cnt % deg;
        for _ in 0..q {
            out = out.saturating_mul(p);
        }
        for _ in 0..r {
            rem = rem.saturating_mul(p);
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if v > 1 {
        rem = rem.saturating_mul(v);
    }
    (out, rem)
}

fn make_root(deg: i64, radicand: Expr) -> Expr {
    if deg == 2 {
        Expr::func(FuncKind::Sqrt, vec![radicand])
    } else {
        Expr::func(FuncKind::Root, vec![Expr::int(deg), radicand])
    }
}
