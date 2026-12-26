//! Shared exact algebra, AST inspection, and polynomial helpers for `v43_param_ext`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

pub(super) use super::v43_param_ext_util_roots::{
    between_rat, certified_uni_roots, extract_known_roots, floor_surd, polys_same_real_roots,
    sort_surds, sturm_roots_in_open, surd_cell_samples,
};

pub(super) fn rat_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn as_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(n) => Some(Rat::from_int(n.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Mul(xs) if !xs.is_empty() => {
            let mut acc = Rat::one();
            for x in xs {
                acc = acc.checked_mul(&as_rat(x)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(b, e) => {
            let exp = i32::try_from(as_i64(e)?).ok()?;
            as_rat(b)?.checked_pow(exp).ok()
        }
        Expr::Add(xs) if !xs.is_empty() => {
            let mut acc = Rat::zero();
            for x in xs {
                acc = acc.checked_add(&as_rat(x)?).ok()?;
            }
            Some(acc)
        }
        _ => None,
    }
}

pub(super) fn as_i64(expr: &Expr) -> Option<i64> {
    let r = as_rat(expr)?;
    r.is_integer().then(|| r.numer().to_i64()).flatten()
}

pub(super) fn clean_expr(expr: Expr) -> Expr {
    canon(&expr).unwrap_or(expr)
}

pub(super) fn diff_expr(lhs: &Expr, rhs: &Expr) -> Expr {
    Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ])
}

pub(super) fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

pub(super) fn rel_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}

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

pub(super) fn collect_math_symbols(expr: &Expr, out: &mut BTreeSet<SymbolId>) {
    match expr {
        Expr::Symbol(s) => {
            out.insert(s.clone());
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            for x in xs {
                collect_math_symbols(x, out);
            }
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_math_symbols(a, out);
            collect_math_symbols(b, out);
        }
        Expr::FuncCall { args, .. } => {
            for a in args {
                collect_math_symbols(a, out);
            }
        }
        Expr::Matrix(rows) => {
            for row in rows {
                for cell in row {
                    collect_math_symbols(cell, out);
                }
            }
        }
        Expr::Det(inner) => collect_math_symbols(inner, out),
        _ => {}
    }
}

pub(super) fn subst_expr(expr: &Expr, var: &SymbolId, val: &Expr) -> Expr {
    subst_depth(expr, var, val, true, 0)
}

pub(super) fn subst_depth(
    expr: &Expr,
    var: &SymbolId,
    val: &Expr,
    into_fc: bool,
    depth: usize,
) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    let sub_vec = |xs: &[Expr]| {
        xs.iter()
            .map(|x| subst_depth(x, var, val, into_fc, next))
            .collect()
    };
    match expr {
        Expr::Symbol(s) if s == var => val.clone(),
        Expr::Add(xs) => Expr::add(sub_vec(xs)),
        Expr::Mul(xs) => Expr::mul(sub_vec(xs)),
        Expr::Pow(b, e) => Expr::pow(
            subst_depth(b, var, val, into_fc, next),
            subst_depth(e, var, val, into_fc, next),
        ),
        Expr::Func(k, xs) => Expr::func(*k, sub_vec(xs)),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            subst_depth(l, var, val, into_fc, next),
            subst_depth(r, var, val, into_fc, next),
        ),
        Expr::System(xs) => Expr::system(sub_vec(xs)),
        Expr::Matrix(rows) => Expr::matrix(rows.iter().map(|r| sub_vec(r)).collect()),
        Expr::Det(inner) => Expr::det(subst_depth(inner, var, val, into_fc, next)),
        Expr::FuncCall { name, order, args } if into_fc => {
            Expr::func_call(name.clone(), *order, sub_vec(args))
        }
        _ => expr.clone(),
    }
}

/// Converts a `MultiPoly` in at most one variable `var` into a `UniPoly`.
pub(super) fn mp_to_uni(mp: &MultiPoly, var: &SymbolId) -> Option<UniPoly> {
    if mp.is_zero() {
        return Some(UniPoly::zero());
    }
    UniPoly::from_expr(&mp.to_expr(), var).ok()?
}

/// Builds a reduced rational expression `num / den` in `var`.
pub(super) fn poly_ratio_expr(num: &UniPoly, den: &UniPoly, var: &SymbolId) -> Option<Expr> {
    if den.is_zero() {
        return None;
    }
    if num.is_zero() {
        return Some(Expr::int(0));
    }
    let g = num.checked_gcd(den).ok()?;
    let (n, d) = if g.degree().is_some_and(|deg| deg >= 1) {
        (
            num.checked_div_rem(&g).ok()?.0,
            den.checked_div_rem(&g).ok()?.0,
        )
    } else {
        (num.clone(), den.clone())
    };
    if d.degree() == Some(0) {
        let inv = d.coeff(0).checked_recip().ok()?;
        return Some(clean_expr(n.checked_scale(&inv).ok()?.to_expr(var)));
    }
    Some(clean_expr(Expr::mul(vec![
        n.to_expr(var),
        Expr::pow(d.to_expr(var), Expr::int(-1)),
    ])))
}

/// Computes the exact polynomial square root `q` with `q^2 == p` (degree <= 6).
pub(super) fn exact_poly_sqrt(p: &UniPoly) -> Option<UniPoly> {
    if p.is_zero() {
        return Some(UniPoly::zero());
    }
    let deg = p.degree()?;
    if deg % 2 != 0 || deg > 6 {
        return None;
    }
    let half = deg / 2;
    let lead_sq = p.coeff(deg).checked_exact_sqrt().ok()??;
    let mut q = vec![Rat::zero(); half + 1];
    q[half] = lead_sq.clone();
    let two_lead = lead_sq.checked_mul(&Rat::from_i64(2)).ok()?;
    for k in (0..half).rev() {
        let mut rem = p.coeff(k + half);
        for j in (k + 1)..half {
            let prod = q[j].checked_mul(&q[k + half - j]).ok()?;
            rem = rem.checked_sub(&prod).ok()?;
        }
        q[k] = rem.checked_div(&two_lead).ok()?;
    }
    let cand = UniPoly::from_coeffs(q).ok()?;
    (cand.checked_mul(&cand).ok()? == *p).then_some(cand)
}

pub(super) fn replace_exact(e: &Expr, from: &Expr, to: &Expr) -> Expr {
    if e == from {
        return to.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|i| replace_exact(i, from, to)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|i| replace_exact(i, from, to)).collect()),
        Expr::Pow(b, p) => Expr::pow(replace_exact(b, from, to), replace_exact(p, from, to)),
        Expr::Func(k, xs) => {
            Expr::func(*k, xs.iter().map(|i| replace_exact(i, from, to)).collect())
        }
        _ => e.clone(),
    }
}
