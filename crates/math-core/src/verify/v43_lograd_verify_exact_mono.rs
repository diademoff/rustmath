//! Exact strict-monotonicity TCB certificate for 1-variable equations.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Answer, BaseSet, Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{domain_check, exact_eval, trans_const_eq_holds};
use super::exact::exact_in_domain;

type DomBound = (Option<(Rat, bool)>, Option<(Rat, bool)>);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mono {
    Const,
    Inc,
    Dec,
}

/// Exact monotonicity certificate for strictly monotone 1-variable equations.
pub(super) fn verify_strict_monotone(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<bool> {
    let (dom_lo, dom_hi) = simple_intrinsic_bounds(ctx.original_problem, var)?;
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let dir = mono_dir(&diff, var)?;
    if dir == Mono::Const {
        return None;
    }
    let Answer::RootSet { roots, .. } = ctx.answer? else {
        return None;
    };
    if op != RelOp::Eq || roots.len() != 1 {
        return None;
    }
    let r = &roots[0].expr;
    let r_val = exact_eval::constant_expr_value(r)?;
    if !in_dom_bounds(&r_val, &dom_lo, &dom_hi)? {
        return Some(false);
    }
    let sl = domain_check::substitute_expr(left, var, r);
    let sr = domain_check::substitute_expr(right, var, r);
    let ok = exact_in_domain(ctx, var, &r_val)
        && (exact_eval::eval_at_point(&diff, var, &r_val).is_some_and(|v| v.is_zero())
            || trans_const_eq_holds(&sl, &sr));
    Some(ok)
}

fn in_dom_bounds(
    val: &QuadSurd,
    lo: &Option<(Rat, bool)>,
    hi: &Option<(Rat, bool)>,
) -> Option<bool> {
    if let Some((l, inc)) = lo {
        let ord = val.cmp_real(&QuadSurd::from_rat(l)).ok()?;
        if ord == Ordering::Less || (ord == Ordering::Equal && !inc) {
            return Some(false);
        }
    }
    if let Some((h, inc)) = hi {
        let ord = val.cmp_real(&QuadSurd::from_rat(h)).ok()?;
        if ord == Ordering::Greater || (ord == Ordering::Equal && !inc) {
            return Some(false);
        }
    }
    Some(true)
}

fn simple_intrinsic_bounds(expr: &Expr, var: &SymbolId) -> Option<DomBound> {
    let mut req = BTreeSet::new();
    domain_check::collect_required(expr, BaseSet::Real, &mut req);
    let (mut lo, mut hi): DomBound = (None, None);
    for c in req {
        let (e, strict) = match c {
            crate::ast::Constraint::NonNegative(e) => (e, false),
            crate::ast::Constraint::Positive(e) => (e, true),
            _ => return None,
        };
        if !e.free_symbols().contains(var) {
            continue;
        }
        let up = UniPoly::from_expr(&e, var).ok()??;
        if up.degree() != Some(1) {
            return None;
        }
        let root = up.coeff(0).neg_val().checked_div(&up.coeff(1)).ok()?;
        if up.coeff(1).is_positive() {
            if lo
                .as_ref()
                .is_none_or(|(p, pi)| root > *p || (root == *p && strict && !pi))
            {
                lo = Some((root, !strict));
            }
        } else if hi
            .as_ref()
            .is_none_or(|(p, pi)| root < *p || (root == *p && strict && !pi))
        {
            hi = Some((root, !strict));
        }
    }
    Some((lo, hi))
}

fn mono_dir(e: &Expr, var: &SymbolId) -> Option<Mono> {
    if !e.free_symbols().contains(var) {
        return Some(Mono::Const);
    }
    match e {
        Expr::Symbol(s) if s == var => Some(Mono::Inc),
        Expr::Add(xs) => xs.iter().try_fold(Mono::Const, |acc, x| {
            let m = mono_dir(x, var)?;
            match (acc, m) {
                (Mono::Const, v) | (v, Mono::Const) => Some(v),
                (Mono::Inc, Mono::Inc) => Some(Mono::Inc),
                (Mono::Dec, Mono::Dec) => Some(Mono::Dec),
                _ => None,
            }
        }),
        Expr::Mul(xs) => mono_mul(xs, var),
        Expr::Pow(b, exp) => mono_pow(b, exp, var),
        Expr::Func(FuncKind::Sqrt | FuncKind::Ln | FuncKind::Log10, a) if a.len() == 1 => {
            mono_dir(&a[0], var)
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && a[1].free_symbols().is_empty() => {
            let b = exact_eval::constant_expr_value(&a[1])?;
            let ord = b.cmp_real(&QuadSurd::from_rat(&Rat::one())).ok()?;
            if b.sign_real().ok()? != Ordering::Greater || ord == Ordering::Equal {
                return None;
            }
            let m = mono_dir(&a[0], var)?;
            Some(if ord == Ordering::Greater {
                m
            } else {
                flip_mono(m)
            })
        }
        _ => None,
    }
}

fn flip_mono(m: Mono) -> Mono {
    match m {
        Mono::Const => Mono::Const,
        Mono::Inc => Mono::Dec,
        Mono::Dec => Mono::Inc,
    }
}

fn mono_mul(xs: &[Expr], var: &SymbolId) -> Option<Mono> {
    let mut coeff = QuadSurd::from_rat(&Rat::one());
    let mut var_item: Option<&Expr> = None;
    for x in xs {
        if x.free_symbols().is_empty() {
            coeff = coeff
                .checked_mul(&exact_eval::constant_expr_value(x)?)
                .ok()?;
        } else if var_item.is_none() {
            var_item = Some(x);
        } else {
            return None;
        }
    }
    match coeff.sign_real().ok()? {
        Ordering::Equal => Some(Mono::Const),
        Ordering::Greater => mono_dir(var_item?, var),
        Ordering::Less => Some(flip_mono(mono_dir(var_item?, var)?)),
    }
}

fn mono_pow(b: &Expr, exp: &Expr, var: &SymbolId) -> Option<Mono> {
    if let Expr::Int(k) = exp
        && k.to_i64().is_some_and(|n| n > 0 && n % 2 != 0)
    {
        return mono_dir(b, var);
    }
    if b.free_symbols().is_empty() {
        let bv = exact_eval::constant_expr_value(b)?;
        let ord = bv.cmp_real(&QuadSurd::from_rat(&Rat::one())).ok()?;
        if bv.sign_real().ok()? != Ordering::Greater || ord == Ordering::Equal {
            return None;
        }
        let em = mono_dir(exp, var)?;
        return Some(if ord == Ordering::Greater {
            em
        } else {
            flip_mono(em)
        });
    }
    None
}
