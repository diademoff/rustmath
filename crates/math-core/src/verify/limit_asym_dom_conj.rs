//! Conjugate-rationalization and flattening helpers for `verify::limit_asym_dom`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::Rat;

use super::exact_eval;
use super::limit_asym_dom::dom_asym;

const MAX_DOM_DEPTH: usize = 48;

/// Rationalizes `scale * (sqrt(A) - sqrt(B))` or `1 / (sqrt(A) - B)` when `A, B -> +inf`.
pub(super) fn rationalize_conjugate_inf(
    body: &Expr,
    var: &SymbolId,
    positive: bool,
) -> Option<Expr> {
    if let Some(recip) = rationalize_recip_conjugate_inf(body, var, positive) {
        return Some(recip);
    }
    let (scale, a, b) = split_sqrt_diff(body)?;
    for factor in &scale {
        dom_asym(factor, var, positive, 0)?;
    }
    let da = dom_asym(&a, var, positive, 0)?;
    let db = dom_asym(&b, var, positive, 0)?;
    if da.sign != 1
        || db.sign != 1
        || (da.exp_base, da.poly) <= (Rat::one(), Rat::zero())
        || (db.exp_base, db.poly) <= (Rat::one(), Rat::zero())
    {
        return None;
    }
    let diff_ab = exact_sub_matching_addends(&a, &b);
    let mut num_factors = scale;
    num_factors.push(diff_ab);
    let numer = if num_factors.len() == 1 {
        num_factors.remove(0)
    } else {
        Expr::mul(num_factors)
    };
    let denom = Expr::add(vec![
        Expr::func(FuncKind::Sqrt, vec![a]),
        Expr::func(FuncKind::Sqrt, vec![b]),
    ]);
    Some(Expr::mul(vec![numer, Expr::pow(denom, Expr::int(-1))]))
}

fn signed_sqrt_tcb(e: &Expr) -> Option<(i8, Expr)> {
    match e {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some((1, args[0].clone())),
        Expr::Mul(xs) if xs.len() == 2 => {
            let is_neg = |x: &Expr| exact_eval::constant_rational(x) == Some(Rat::from_i64(-1));
            if is_neg(&xs[0])
                && let Expr::Func(FuncKind::Sqrt, args) = &xs[1]
                && args.len() == 1
            {
                return Some((-1, args[0].clone()));
            }
            if is_neg(&xs[1])
                && let Expr::Func(FuncKind::Sqrt, args) = &xs[0]
                && args.len() == 1
            {
                return Some((-1, args[0].clone()));
            }
            None
        }
        _ => None,
    }
}

fn neg_expr_tcb(e: &Expr) -> Expr {
    if let Expr::Mul(xs) = e
        && xs.len() == 2
    {
        if exact_eval::constant_rational(&xs[0]) == Some(Rat::from_i64(-1)) {
            return xs[1].clone();
        }
        if exact_eval::constant_rational(&xs[1]) == Some(Rat::from_i64(-1)) {
            return xs[0].clone();
        }
    }
    Expr::mul(vec![Expr::int(-1), e.clone()])
}

fn rationalize_recip_conjugate_inf(body: &Expr, var: &SymbolId, positive: bool) -> Option<Expr> {
    let Expr::Pow(den, exp) = body else {
        return None;
    };
    if exact_eval::constant_rational(exp) != Some(Rat::from_i64(-1)) {
        return None;
    }
    let Expr::Add(items) = den.as_ref() else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    let (a, b_expr, b_sq, flip) = match (signed_sqrt_tcb(first), signed_sqrt_tcb(second)) {
        (Some((1, r)), None) => {
            let nb = neg_expr_tcb(second);
            (r, nb.clone(), Expr::pow(nb, Expr::int(2)), false)
        }
        (None, Some((1, r))) => {
            let nb = neg_expr_tcb(first);
            (r, nb.clone(), Expr::pow(nb, Expr::int(2)), false)
        }
        (Some((1, r1)), Some((-1, r2))) | (Some((-1, r2)), Some((1, r1))) => {
            (r1, Expr::func(FuncKind::Sqrt, vec![r2.clone()]), r2, false)
        }
        (Some((-1, r)), None) => (
            r,
            second.clone(),
            Expr::pow(second.clone(), Expr::int(2)),
            true,
        ),
        (None, Some((-1, r))) => (
            r,
            first.clone(),
            Expr::pow(first.clone(), Expr::int(2)),
            true,
        ),
        _ => return None,
    };
    let (da, db) = (
        dom_asym(&a, var, positive, 0)?,
        dom_asym(&b_expr, var, positive, 0)?,
    );
    if da.sign != 1 || db.sign != 1 || (da.exp_base, da.poly) <= (Rat::one(), Rat::zero()) {
        return None;
    }
    let diff = exact_sub_matching_addends(&a, &b_sq);
    let sum = Expr::add(vec![Expr::func(FuncKind::Sqrt, vec![a]), b_expr]);
    let numer = if flip { neg_expr_tcb(&sum) } else { sum };
    Some(Expr::mul(vec![numer, Expr::pow(diff, Expr::int(-1))]))
}

fn split_sqrt_diff(expr: &Expr) -> Option<(Vec<Expr>, Expr, Expr)> {
    if let Expr::Add(items) = expr
        && let [first, second] = items.as_slice()
        && let (Some((s1, f1, r1)), Some((s2, f2, r2))) =
            (scaled_signed_sqrt(first), scaled_signed_sqrt(second))
        && s1 != s2
        && f1 == f2
    {
        return Some(if s1 > 0 { (f1, r1, r2) } else { (f1, r2, r1) });
    }
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut scale = Vec::new();
    let mut diff = None;
    for f in factors {
        if diff.is_none()
            && let Some(pair) = parse_two_sqrt_diff(f)
        {
            diff = Some(pair);
        } else {
            scale.push(f.clone());
        }
    }
    let (a, b) = diff?;
    Some((scale, a, b))
}

fn scaled_signed_sqrt(expr: &Expr) -> Option<(i8, Vec<Expr>, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut sign, mut rad, mut rest) = (1i8, None, Vec::new());
    for f in factors {
        if exact_eval::constant_rational(f) == Some(Rat::from_i64(-1)) {
            sign = -sign;
        } else if rad.is_none()
            && let Expr::Func(FuncKind::Sqrt, args) = f
            && args.len() == 1
        {
            rad = Some(args[0].clone());
        } else {
            rest.push(f.clone());
        }
    }
    Some((sign, rest, rad?))
}

fn parse_two_sqrt_diff(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    let ((s1, f1, r1), (s2, f2, r2)) = (scaled_signed_sqrt(first)?, scaled_signed_sqrt(second)?);
    if s1 == s2 || !f1.is_empty() || !f2.is_empty() {
        return None;
    }
    Some(if s1 > 0 { (r1, r2) } else { (r2, r1) })
}

fn exact_sub_matching_addends(a: &Expr, b: &Expr) -> Expr {
    let (mut left, mut right) = (Vec::new(), Vec::new());
    flatten_add(a, &mut left);
    flatten_add(b, &mut right);
    let mut rem_left = Vec::new();
    for term in left {
        if let Some(pos) = right.iter().position(|r| *r == term) {
            right.remove(pos);
        } else {
            rem_left.push(term.clone());
        }
    }
    for term in right {
        rem_left.push(Expr::mul(vec![Expr::int(-1), term.clone()]));
    }
    match rem_left.len() {
        0 => Expr::int(0),
        1 => rem_left.remove(0),
        _ => Expr::add(rem_left),
    }
}

pub(super) fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    flatten_mul_depth(expr, out, 0);
}

fn flatten_mul_depth<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) {
    if depth > MAX_DOM_DEPTH {
        out.push(expr);
        return;
    }
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_mul_depth(item, out, depth + 1);
            }
        }
        other => out.push(other),
    }
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    flatten_add_depth(expr, out, 0);
}

fn flatten_add_depth<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) {
    if depth > MAX_DOM_DEPTH {
        out.push(expr);
        return;
    }
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add_depth(item, out, depth + 1);
            }
        }
        other => out.push(other),
    }
}
