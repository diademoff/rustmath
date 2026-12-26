//! Parsers for polynomial/rational body predicates and math-symbol collection
//! (ignoring `FuncCall` operator tags).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;

use super::ir::{BiPoly, BodyPred, EndSpec};
use super::parse_dom::{flatten_rels, parse_var_dom};
use super::subst::{const_i64, flip_op, try_split_homog_quartic, try_strip_outer_exp};

/// Collects mathematical variable symbols, skipping `FuncCall` operator names.
pub(super) fn collect_math_symbols(expr: &Expr, out: &mut BTreeSet<SymbolId>) {
    match expr {
        Expr::Symbol(s) => {
            out.insert(s.clone());
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            for item in xs {
                collect_math_symbols(item, out);
            }
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_math_symbols(a, out);
            collect_math_symbols(b, out);
        }
        Expr::FuncCall { args, .. } => {
            for arg in args {
                collect_math_symbols(arg, out);
            }
        }
        _ => {}
    }
}

/// Checks if `expr` is a named `FuncCall` with `order == 0` and exact `arity`.
pub(super) fn func_call_args<'a>(expr: &'a Expr, tag: &str, arity: usize) -> Option<&'a [Expr]> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == tag && args.len() == arity => Some(args.as_slice()),
        _ => None,
    }
}

/// Parses a boolean body expression in `(x, param)` into a `BodyPred`.
pub(super) fn parse_body_pred(expr: &Expr, x: &SymbolId, param: &SymbolId) -> Option<BodyPred> {
    if let Some([a, b]) = func_call_args(expr, "and_rel", 2) {
        return Some(BodyPred::And(vec![
            parse_body_pred(a, x, param)?,
            parse_body_pred(b, x, param)?,
        ]));
    }
    if let Some([a, b]) = func_call_args(expr, "or_rel", 2) {
        return Some(BodyPred::Or(vec![
            parse_body_pred(a, x, param)?,
            parse_body_pred(b, x, param)?,
        ]));
    }
    if let Some([a]) = func_call_args(expr, "not_rel", 1) {
        return Some(BodyPred::Not(Box::new(parse_body_pred(a, x, param)?)));
    }
    if let Some([a, b]) = func_call_args(expr, "implies_rel", 2) {
        return Some(BodyPred::Implies(
            Box::new(parse_body_pred(a, x, param)?),
            Box::new(parse_body_pred(b, x, param)?),
        ));
    }
    if let Some([val, dom_e]) = func_call_args(expr, "set_in", 2) {
        return parse_set_in_pred(val, dom_e, x, param);
    }
    if let Expr::System(items) = expr {
        let mut parts = Vec::with_capacity(items.len());
        for it in items {
            parts.push(parse_body_pred(it, x, param)?);
        }
        return Some(BodyPred::And(parts));
    }
    if matches!(expr, Expr::Rel(..)) {
        if let Some(stripped) = try_strip_outer_exp(expr, x) {
            return parse_body_pred(&stripped, x, param);
        }
        let mut rels = Vec::new();
        flatten_rels(expr, &mut rels);
        if rels.len() > 1 {
            let mut parts = Vec::with_capacity(rels.len());
            for (op, l, r) in rels {
                parts.push(parse_atomic_rel(op, &l, &r, x, param)?);
            }
            return Some(BodyPred::And(parts));
        }
        if let [(op, l, r)] = rels.as_slice() {
            return parse_atomic_rel(*op, l, r, x, param);
        }
    }
    None
}

fn parse_set_in_pred(val: &Expr, dom_e: &Expr, x: &SymbolId, param: &SymbolId) -> Option<BodyPred> {
    let dom = parse_var_dom(dom_e, Some(param))?;
    let mut iv_preds = Vec::with_capacity(dom.ivs.len());
    for iv in &dom.ivs {
        let mut conj = Vec::new();
        if let EndSpec::Poly(lo) = &iv.lo {
            let op = if iv.lo_incl { RelOp::Ge } else { RelOp::Gt };
            conj.push(parse_atomic_rel(op, val, &lo.to_expr(param), x, param)?);
        }
        if let EndSpec::Poly(hi) = &iv.hi {
            let op = if iv.hi_incl { RelOp::Le } else { RelOp::Lt };
            conj.push(parse_atomic_rel(op, val, &hi.to_expr(param), x, param)?);
        }
        iv_preds.push(if conj.is_empty() {
            parse_real_domain_pred(val, x, param)?
        } else {
            BodyPred::And(conj)
        });
    }
    let mut base = if iv_preds.len() == 1 {
        iv_preds.remove(0)
    } else {
        BodyPred::Or(iv_preds)
    };
    if !dom.excl.is_empty() {
        let mut all = vec![base];
        for ex in &dom.excl {
            all.push(parse_atomic_rel(
                RelOp::Neq,
                val,
                &ex.to_expr(param),
                x,
                param,
            )?);
        }
        base = BodyPred::And(all);
    }
    Some(base)
}

fn parse_real_domain_pred(val: &Expr, x: &SymbolId, param: &SymbolId) -> Option<BodyPred> {
    match val {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some(BodyPred::And(vec![
            parse_atomic_rel(RelOp::Gt, &args[0], &Expr::int(0), x, param)?,
            parse_atomic_rel(RelOp::Gt, &args[1], &Expr::int(0), x, param)?,
            parse_atomic_rel(RelOp::Neq, &args[1], &Expr::int(1), x, param)?,
        ])),
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            parse_atomic_rel(RelOp::Gt, &args[0], &Expr::int(0), x, param)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            parse_atomic_rel(RelOp::Ge, &args[0], &Expr::int(0), x, param)
        }
        _ => {
            let (_, den_mp) = extract_multivar_rational(val).ok()??;
            if den_mp.as_constant().is_some() {
                Some(BodyPred::True)
            } else {
                parse_atomic_rel(RelOp::Neq, &den_mp.to_expr(), &Expr::int(0), x, param)
            }
        }
    }
}

pub(super) fn parse_atomic_rel(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<BodyPred> {
    if let Some(abs_pred) = try_parse_abs_bound(op, lhs, rhs, x, param) {
        return Some(abs_pred);
    }
    if rhs == &Expr::int(0)
        && let Some(fac) = try_parse_factored_expr(lhs, op, x, param)
    {
        return Some(fac);
    }
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let (num_mp, den_mp) = extract_multivar_rational(&diff).ok()??;
    if op == RelOp::Eq
        && den_mp.degree_in(x) == 0
        && num_mp.degree_in(x) == 4
        && let Some((f1, f2)) = try_split_homog_quartic(&num_mp, x, param)
    {
        let den_bp = BiPoly::from_multi(&den_mp, x, param)?;
        return Some(BodyPred::And(vec![
            BodyPred::RatRel {
                op: RelOp::Neq,
                num: den_bp,
                den: BiPoly::one(),
            },
            BodyPred::Or(vec![
                BodyPred::RatRel {
                    op: RelOp::Eq,
                    num: f1,
                    den: BiPoly::one(),
                },
                BodyPred::RatRel {
                    op: RelOp::Eq,
                    num: f2,
                    den: BiPoly::one(),
                },
            ]),
        ]));
    }
    if num_mp.degree_in(x) <= 2 && den_mp.degree_in(x) <= 2 {
        let num = BiPoly::from_multi(&num_mp, x, param)?;
        let den = BiPoly::from_multi(&den_mp, x, param)?;
        return Some(BodyPred::RatRel { op, num, den });
    }
    None
}

fn try_parse_abs_bound(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<BodyPred> {
    let (inner, bound, eff_op) = match (lhs, rhs) {
        (Expr::Func(FuncKind::Abs, a), b) if a.len() == 1 => (&a[0], b, op),
        (b, Expr::Func(FuncKind::Abs, a)) if a.len() == 1 => (&a[0], b, flip_op(op)),
        _ => return None,
    };
    let neg_b = Expr::mul(vec![Expr::int(-1), bound.clone()]);
    match eff_op {
        RelOp::Le => Some(BodyPred::And(vec![
            parse_atomic_rel(RelOp::Ge, inner, &neg_b, x, param)?,
            parse_atomic_rel(RelOp::Le, inner, bound, x, param)?,
        ])),
        RelOp::Lt => Some(BodyPred::And(vec![
            parse_atomic_rel(RelOp::Gt, inner, &neg_b, x, param)?,
            parse_atomic_rel(RelOp::Lt, inner, bound, x, param)?,
        ])),
        RelOp::Ge => Some(BodyPred::Or(vec![
            parse_atomic_rel(RelOp::Le, inner, &neg_b, x, param)?,
            parse_atomic_rel(RelOp::Ge, inner, bound, x, param)?,
        ])),
        RelOp::Gt => Some(BodyPred::Or(vec![
            parse_atomic_rel(RelOp::Lt, inner, &neg_b, x, param)?,
            parse_atomic_rel(RelOp::Gt, inner, bound, x, param)?,
        ])),
        _ => None,
    }
}

fn try_parse_factored_expr(
    expr: &Expr,
    op: RelOp,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<BodyPred> {
    let mut nums = Vec::new();
    let mut dens = Vec::new();
    if !collect_factors(expr, x, param, 1, &mut nums, &mut dens) {
        return None;
    }
    if nums.len() + dens.len() <= 1 && nums.iter().all(|(_, e)| *e == 1) && dens.is_empty() {
        return None;
    }
    Some(BodyPred::FactoredRel {
        op,
        num_factors: nums,
        den_factors: dens,
    })
}

fn collect_factors(
    expr: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    mult: i32,
    nums: &mut Vec<(BiPoly, u32)>,
    dens: &mut Vec<(BiPoly, u32)>,
) -> bool {
    match expr {
        Expr::Mul(items) => items
            .iter()
            .all(|it| collect_factors(it, x, param, mult, nums, dens)),
        Expr::Pow(b, e) => {
            let Some(k) = const_i64(e).and_then(|v| i32::try_from(v).ok()) else {
                return false;
            };
            if k == 0 || k.unsigned_abs() > 8 {
                return false;
            }
            let Some(next) = mult.checked_mul(k) else {
                return false;
            };
            collect_factors(b, x, param, next, nums, dens)
        }
        other => {
            let Ok(Some(mp)) = MultiPoly::from_expr(other) else {
                return false;
            };
            if mp.degree_in(x) > 2 {
                return false;
            }
            let Some(bp) = BiPoly::from_multi(&mp, x, param) else {
                return false;
            };
            if mult > 0 {
                nums.push((bp, mult.unsigned_abs()));
            } else {
                dens.push((bp, mult.unsigned_abs()));
            }
            true
        }
    }
}
