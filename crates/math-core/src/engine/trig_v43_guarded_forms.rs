//! Branch extractors for product, absolute-value, radical, and rational
//! guarded trigonometric equations.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, rewrite_reciprocals};

use super::super::exp_subst_common::eval_const_rat;
use super::{
    flatten_add, flatten_mul, has_var_kind, has_var_neg_pow, is_zero_lit, neg_int_exp, sum_expr,
};

/// Splits `F(x) * sqrt(G(x)) = 0` or general zero-product trig equations.
pub(super) fn try_product_branches(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let prod = if is_zero_lit(right) {
        left
    } else if is_zero_lit(left) {
        right
    } else {
        return None;
    };
    let mut facs = Vec::new();
    flatten_mul(prod, &mut facs);
    let vf: Vec<&Expr> = facs
        .into_iter()
        .filter(|f| f.free_symbols().contains(var))
        .collect();
    if vf.len() == 1 {
        let Expr::Func(FuncKind::Sqrt, a) = vf[0] else {
            return None;
        };
        return (a.len() == 1).then(|| vec![Expr::rel(RelOp::Eq, a[0].clone(), Expr::int(0))]);
    }
    if vf.len() < 2
        || vf
            .iter()
            .any(|f| matches!(f, Expr::Pow(_, e) if neg_int_exp(e).is_some()))
    {
        return None;
    }
    Some(
        vf.into_iter()
            .map(|mut f| {
                loop {
                    match f {
                        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
                            return Expr::rel(RelOp::Eq, a[0].clone(), Expr::int(0));
                        }
                        Expr::Pow(b, e)
                            if eval_const_rat(e)
                                .is_some_and(|r| r.is_integer() && r.is_positive()) =>
                        {
                            f = b;
                        }
                        o => return Expr::rel(RelOp::Eq, o.clone(), Expr::int(0)),
                    }
                }
            })
            .collect(),
    )
}

/// Splits `|A| = |B|` or 1-2 innermost `|F_i(x)|` atoms into signed branches.
pub(super) fn try_abs_branches(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    if !has_var_kind(input, var, FuncKind::Abs) {
        return None;
    }
    if let (Expr::Func(FuncKind::Abs, la), Expr::Func(FuncKind::Abs, ra)) = (left, right)
        && la.len() == 1
        && ra.len() == 1
        && !has_var_kind(&la[0], var, FuncKind::Abs)
        && !has_var_kind(&ra[0], var, FuncKind::Abs)
    {
        return Some(vec![
            Expr::rel(RelOp::Eq, la[0].clone(), ra[0].clone()),
            Expr::rel(
                RelOp::Eq,
                la[0].clone(),
                Expr::mul(vec![Expr::int(-1), ra[0].clone()]),
            ),
        ]);
    }
    let mut atoms = Vec::new();
    collect_inner_abs(input, var, &mut atoms);
    if atoms.is_empty() || atoms.len() > 2 {
        return None;
    }
    Some(
        (0..(1usize << atoms.len()))
            .map(|mask| {
                let mut eq = input.clone();
                for (i, inner) in atoms.iter().enumerate() {
                    let needle = Expr::func(FuncKind::Abs, vec![inner.clone()]);
                    let repl = if (mask >> i) & 1 == 0 {
                        inner.clone()
                    } else {
                        Expr::mul(vec![Expr::int(-1), inner.clone()])
                    };
                    eq = replace_subexpr(&eq, &needle, &repl);
                }
                eq
            })
            .collect(),
    )
}

fn collect_inner_abs(e: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    match e {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            if has_var_kind(&a[0], var, FuncKind::Abs) {
                collect_inner_abs(&a[0], var, out);
            } else if a[0].free_symbols().contains(var) && !out.contains(&a[0]) {
                out.push(a[0].clone());
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_inner_abs(x, var, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_inner_abs(a, var, out);
            collect_inner_abs(b, var, out);
        }
        _ => {}
    }
}

fn replace_subexpr(e: &Expr, needle: &Expr, repl: &Expr) -> Expr {
    if e == needle {
        return repl.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| replace_subexpr(x, needle, repl))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| replace_subexpr(x, needle, repl))
                .collect(),
        ),
        Expr::Pow(a, b) => Expr::pow(
            replace_subexpr(a, needle, repl),
            replace_subexpr(b, needle, repl),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|x| replace_subexpr(x, needle, repl))
                .collect(),
        ),
        Expr::Rel(op, a, b) => Expr::rel(
            *op,
            replace_subexpr(a, needle, repl),
            replace_subexpr(b, needle, repl),
        ),
        o => o.clone(),
    }
}

/// Squares `F(x)*sqrt(A) = B` or `c1*sqrt(A) = c2*sqrt(B)` into a trig envelope.
pub(super) fn try_radical_branches(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    if !has_var_kind(left, var, FuncKind::Sqrt) && !has_var_kind(right, var, FuncKind::Sqrt) {
        return None;
    }
    let mut terms = Vec::new();
    flatten_add(left, 1, &mut terms);
    flatten_add(right, -1, &mut terms);
    let mut groups: BTreeMap<Expr, Vec<Expr>> = BTreeMap::new();
    let mut others = Vec::new();
    for term in terms {
        if has_var_kind(&term, var, FuncKind::Sqrt) {
            let (coeff, rad) = split_sqrt_factor(&term, var)?;
            groups.entry(canon(&rad).ok()?).or_default().push(coeff);
        } else {
            others.push(term);
        }
    }
    if groups.len() == 2 && others.is_empty() {
        let mut it = groups.into_iter();
        let ((r1, cs1), (r2, cs2)) = (it.next()?, it.next()?);
        let c1 = QuadSurd::try_from_expr(&canon(&sum_expr(cs1)).ok()?).ok()??;
        let c2 = QuadSurd::try_from_expr(&canon(&sum_expr(cs2)).ok()?).ok()??;
        let s1 = c1.checked_mul(&c1).ok()?.to_expr();
        let s2 = c2.checked_mul(&c2).ok()?.to_expr();
        return Some(vec![Expr::rel(
            RelOp::Eq,
            Expr::mul(vec![s1, r1]),
            Expr::mul(vec![s2, r2]),
        )]);
    }
    if groups.len() == 1 {
        let (rad, cs) = groups.into_iter().next()?;
        let lhs = Expr::mul(vec![Expr::pow(sum_expr(cs), Expr::int(2)), rad]);
        return Some(vec![Expr::rel(
            RelOp::Eq,
            lhs,
            Expr::pow(sum_expr(others), Expr::int(2)),
        )]);
    }
    None
}

fn split_sqrt_factor(term: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let mut facs = Vec::new();
    flatten_mul(term, &mut facs);
    let (mut rad, mut rest) = (None, Vec::new());
    for f in facs {
        if let Expr::Func(FuncKind::Sqrt, a) = f
            && a.len() == 1
            && a[0].free_symbols().contains(var)
        {
            if rad.is_some() || has_var_kind(&a[0], var, FuncKind::Sqrt) {
                return None;
            }
            rad = Some(a[0].clone());
        } else if has_var_kind(f, var, FuncKind::Sqrt) {
            return None;
        } else {
            rest.push(f.clone());
        }
    }
    let c = match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    };
    Some((c, rad?))
}

/// Clears variable negative-power denominators into a polynomial trig envelope.
pub(super) fn try_rational_branches(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    let clear = |l: &Expr, r: &Expr| -> Option<Expr> {
        let mut denoms = BTreeMap::new();
        collect_var_denoms(l, var, &mut denoms);
        collect_var_denoms(r, var, &mut denoms);
        if denoms.is_empty() || denoms.len() > 6 {
            return None;
        }
        let mut terms = Vec::new();
        flatten_add(l, 1, &mut terms);
        flatten_add(r, -1, &mut terms);
        let cleared: Option<Vec<Expr>> = terms
            .iter()
            .map(|t| canon(&mul_cancel_denoms(t, &denoms)?).ok())
            .collect();
        let num = canon(&sum_expr(cleared?)).ok()?;
        (!has_var_neg_pow(&num, var)).then(|| Expr::rel(RelOp::Eq, num, Expr::int(0)))
    };
    clear(left, right)
        .or_else(|| clear(&rewrite_reciprocals(left), &rewrite_reciprocals(right)))
        .map(|eq| vec![eq])
}

fn collect_var_denoms(e: &Expr, var: &SymbolId, out: &mut BTreeMap<Expr, i64>) {
    match e {
        Expr::Pow(b, p) => {
            if b.free_symbols().contains(var)
                && let Some(k) = neg_int_exp(p).filter(|k| (1..=4).contains(k))
            {
                let key = canon(b).unwrap_or_else(|_| b.as_ref().clone());
                let entry = out.entry(key).or_insert(0);
                *entry = (*entry).max(k);
            }
            collect_var_denoms(b, var, out);
            collect_var_denoms(p, var, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_var_denoms(x, var, out));
        }
        Expr::Rel(_, a, b) => {
            collect_var_denoms(a, var, out);
            collect_var_denoms(b, var, out);
        }
        _ => {}
    }
}

fn mul_cancel_denoms(e: &Expr, denoms: &BTreeMap<Expr, i64>) -> Option<Expr> {
    if let Expr::Add(xs) = e {
        return xs
            .iter()
            .map(|x| mul_cancel_denoms(x, denoms))
            .collect::<Option<Vec<_>>>()
            .map(sum_expr);
    }
    let mut facs = Vec::new();
    flatten_mul(e, &mut facs);
    let (mut rem, mut out) = (denoms.clone(), Vec::new());
    for f in facs {
        if let Expr::Pow(b, p) = f
            && let Some(k) = neg_int_exp(p)
            && let Some(avail) = rem.get_mut(&canon(b).unwrap_or_else(|_| b.as_ref().clone()))
            && *avail >= k
        {
            *avail -= k;
            continue;
        }
        out.push(f.clone());
    }
    for (base, pow) in rem {
        if pow == 1 {
            out.push(base);
        } else if pow > 1 {
            out.push(Expr::pow(base, Expr::int(pow)));
        }
    }
    Some(match out.len() {
        0 => Expr::int(1),
        1 => out.remove(0),
        _ => Expr::mul(out),
    })
}
