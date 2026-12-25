//! Independent TCB verification for system-carried domain assumptions
//! (`system(expr, a >= 0, b <= 0, ...)`).
//!
//! Verifies that every assumption declared in the original `Expr::System` is
//! present in `ctx.active_domain.constraints`, and proves `abs(v) = v` (for
//! `v >= 0` / `v > 0`) or `abs(v) = -v` (for `v <= 0` / `v < 0`) strictly
//! from the active domain constraints without calling the canonicalizer.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, RelOp, Step, SymbolId};
use crate::poly::multivar::MultiPoly;

use super::eval;
use super::obligations::VerificationContext;
use super::sym_surd::Sign;
use super::sym_surd_check::sign_of;
use super::system_assumptions_bounds::{
    linear_bound_sign, perfect_square_root, split_int_nth_power,
};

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

/// True when `ctx.original_problem` is an assumption-carrying `system(expr, conds...)`
/// and resolving proved perfect-square/even-power roots under `ctx.active_domain` preserves domain.
pub(crate) fn domain_preserved(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    let Expr::System(items) = ctx.original_problem else {
        return false;
    };
    if items.len() < 2
        || matches!(items[0], Expr::Rel(..))
        || ctx.active_domain.base_set != BaseSet::Real
    {
        return false;
    }
    let facts = extract_sign_facts(&ctx.active_domain.constraints);
    let b = if matches!(step.before, Expr::System(_)) {
        items[0].clone()
    } else {
        step.before.clone()
    };
    let rb = resolve_under_domain(&b, ctx.active_domain, &facts);
    let ra = resolve_under_domain(&step.after, ctx.active_domain, &facts);
    super::domain_check::check_domain(ctx.active_domain, &rb, &ra).is_ok()
}

/// Verifies an `ExprIdentity` step where `ctx.active_domain` carries sign assumptions
/// or where step 0 unwraps `system(expr, cond1, ...)` into `expr`.
pub(crate) fn check_under_assumptions(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real
        || !matches!(ctx.original_problem, Expr::System(_))
        || matches!(step.before, Expr::Integral { .. } | Expr::Rel(..))
        || matches!(step.after, Expr::Integral { .. } | Expr::Rel(..))
    {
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
    if facts.is_empty() && ctx.active_domain.constraints.is_empty() {
        return false;
    }
    let before_res = resolve_under_domain(&step.before, ctx.active_domain, &facts);
    let after_res = resolve_under_domain(&step.after, ctx.active_domain, &facts);
    exprs_equiv_under(&before_res, &after_res, ctx.active_domain)
}

fn push_mul_flat(expr: Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                push_mul_flat(item, out);
            }
        }
        other => out.push(other),
    }
}

fn split_mul_coeff(expr: &Expr) -> (crate::num::Rat, Vec<Expr>) {
    let mut flat = Vec::new();
    push_mul_flat(expr.clone(), &mut flat);
    let mut coeff = crate::num::Rat::one();
    let mut rest = Vec::new();
    for item in flat {
        match item {
            Expr::Int(i) => {
                if let Ok(next) = coeff.checked_mul(&crate::num::Rat::from_int(i.clone())) {
                    coeff = next;
                } else {
                    rest.push(Expr::Int(i));
                }
            }
            Expr::Rat(r) => {
                if let Ok(next) = coeff.checked_mul(&r) {
                    coeff = next;
                } else {
                    rest.push(Expr::Rat(r));
                }
            }
            other => rest.push(other),
        }
    }
    rest.sort();
    (coeff, rest)
}

fn exprs_equiv_under(a: &Expr, b: &Expr, domain: &Domain) -> bool {
    if a == b
        || eval::eval_diff_is_zero(a, b)
        || super::calc_deriv_equiv::equivalent_in_domain(a, b, domain)
    {
        return true;
    }
    match (a, b) {
        (Expr::Func(ka, aa), Expr::Func(kb, bb)) if ka == kb && aa.len() == bb.len() => aa
            .iter()
            .zip(bb)
            .all(|(x, y)| exprs_equiv_under(x, y, domain)),
        (Expr::Mul(_), Expr::Mul(_)) => {
            let (ca, fa) = split_mul_coeff(a);
            let (cb, fb) = split_mul_coeff(b);
            ca == cb
                && fa.len() == fb.len()
                && fa
                    .iter()
                    .zip(&fb)
                    .all(|(x, y)| exprs_equiv_under(x, y, domain))
        }
        _ => false,
    }
}

/// Soundly resolves `abs(v)` and `root(2k, u)` under proved variable sign facts in `domain`.
pub(crate) fn resolve_under_domain(
    expr: &Expr,
    domain: &Domain,
    facts: &BTreeMap<SymbolId, SignFact>,
) -> Expr {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = resolve_under_domain(&args[0], domain, facts);
            if let Some(sign) = expr_sign_in_domain(&inner, domain, facts) {
                return match sign {
                    SignFact::NonNeg => inner,
                    SignFact::NonPos => neg_expr(&inner),
                };
            }
            Expr::func(FuncKind::Abs, vec![inner])
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let inner = resolve_under_domain(&args[0], domain, facts);
            extract_even_root(2, &inner, domain, facts)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let inner = resolve_under_domain(&args[1], domain, facts);
            if let Expr::Int(d) = &args[0]
                && let Some(n) = d.to_i64()
                && n >= 2
                && n % 2 == 0
                && n <= 12
            {
                return extract_even_root(n, &inner, domain, facts);
            }
            Expr::func(FuncKind::Root, vec![args[0].clone(), inner])
        }
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| resolve_under_domain(x, domain, facts))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| resolve_under_domain(x, domain, facts))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            resolve_under_domain(b, domain, facts),
            resolve_under_domain(e, domain, facts),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|x| resolve_under_domain(x, domain, facts))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn expr_sign_in_domain(
    expr: &Expr,
    domain: &Domain,
    facts: &BTreeMap<SymbolId, SignFact>,
) -> Option<SignFact> {
    if let Some(s) = expr_sign_under(expr, facts) {
        return Some(s);
    }
    if let Ok(Some(poly)) = MultiPoly::from_expr(expr) {
        match sign_of(domain, &poly) {
            Some(Sign::Positive | Sign::NonNegative | Sign::Zero) => return Some(SignFact::NonNeg),
            Some(Sign::Negative | Sign::NonPositive) => return Some(SignFact::NonPos),
            _ => {}
        }
    }
    linear_bound_sign(expr, domain)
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

fn extract_even_root(
    deg: i64,
    inner: &Expr,
    domain: &Domain,
    facts: &BTreeMap<SymbolId, SignFact>,
) -> Expr {
    if deg == 2
        && let Some(lin) = perfect_square_root(inner)
    {
        return match expr_sign_in_domain(&lin, domain, facts) {
            Some(SignFact::NonNeg) => lin,
            Some(SignFact::NonPos) => neg_expr(&lin),
            None => Expr::func(FuncKind::Abs, vec![lin]),
        };
    }
    let mut outer: Vec<Expr> = Vec::new();
    let mut rem: Vec<Expr> = Vec::new();
    let mut factors = Vec::new();
    push_mul_flat(inner.clone(), &mut factors);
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
            push_extracted_power(base, e, deg, domain, facts, &mut outer, &mut rem);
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
    domain: &Domain,
    facts: &BTreeMap<SymbolId, SignFact>,
    outer: &mut Vec<Expr>,
    rem: &mut Vec<Expr>,
) {
    let (q, r) = (e / deg, e % deg);
    let base_abs = match expr_sign_in_domain(base, domain, facts) {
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

fn make_root(deg: i64, radicand: Expr) -> Expr {
    if deg == 2 {
        Expr::func(FuncKind::Sqrt, vec![radicand])
    } else {
        Expr::func(FuncKind::Root, vec![Expr::int(deg), radicand])
    }
}
