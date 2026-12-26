//! Piecewise-linear critical-point extraction and sign-consistency helpers
//! for `ineq_shapes_abs`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::exact_eval;

const MAX_ABS_TERMS: usize = 6;

struct AbsTerm {
    coeff: Rat,
    a: Rat,
    b: Rat,
}

struct LinearAbsSum {
    terms: Vec<AbsTerm>,
    slope: Rat,
    constant: Rat,
}

type Cell = (Option<Rat>, Option<Rat>, Rat);

pub(super) fn single_abs_negative_rhs(left: &Expr, right: &Expr) -> bool {
    let residual = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let mut terms = Vec::new();
    flatten_add(&residual, &mut terms);
    let (mut abs_sign, mut const_sum): (Option<Ordering>, QuadSurd) =
        (None, QuadSurd::from_rat(&Rat::zero()));
    for term in terms {
        if let Some((coeff, _)) = scaled_abs(term) {
            let s = coeff.cmp(&Rat::zero());
            if s != Ordering::Equal && abs_sign.replace(s).is_some_and(|p| p != s) {
                return false;
            }
        } else if let Some(val) = exact_eval::constant_expr_value(term)
            && let Ok(next) = const_sum.checked_add(&val)
        {
            const_sum = next;
        } else {
            return false;
        }
    }
    let Some(s) = abs_sign else { return false };
    let Ok(cs) = const_sum.sign_real() else {
        return false;
    };
    (s == Ordering::Greater && cs == Ordering::Greater)
        || (s == Ordering::Less && cs == Ordering::Less)
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_add(i, out)),
        other => out.push(other),
    }
}

pub(super) fn critical_points(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<QuadSurd>> {
    let form = extract_sum(left, right, var)?;
    let mut breaks = Vec::new();
    for term in &form.terms {
        if !term.a.is_zero() {
            breaks.push(term.b.neg_val().checked_div(&term.a).ok()?);
        }
    }
    breaks.sort();
    breaks.dedup();
    let mut out: Vec<QuadSurd> = breaks.iter().map(QuadSurd::from_rat).collect();
    for (lower, upper, sample) in cells(&breaks)? {
        if let Some(root) = cell_root(&form, &sample)?
            && lower.as_ref().is_none_or(|lo| root > *lo)
            && upper.as_ref().is_none_or(|hi| root < *hi)
        {
            out.push(QuadSurd::from_rat(&root));
        }
    }
    Some(out)
}

fn cell_root(form: &LinearAbsSum, sample: &Rat) -> Option<Option<Rat>> {
    let (mut slope, mut constant) = (form.slope.clone(), form.constant.clone());
    for term in &form.terms {
        let val = term.a.checked_mul(sample).ok()?.checked_add(&term.b).ok()?;
        let sign = if val.is_negative() {
            term.coeff.neg_val()
        } else {
            term.coeff.clone()
        };
        slope = slope.checked_add(&sign.checked_mul(&term.a).ok()?).ok()?;
        constant = constant
            .checked_add(&sign.checked_mul(&term.b).ok()?)
            .ok()?;
    }
    if slope.is_zero() {
        Some(None)
    } else {
        Some(Some(constant.neg_val().checked_div(&slope).ok()?))
    }
}

fn cells(points: &[Rat]) -> Option<Vec<Cell>> {
    let (one, two) = (Rat::one(), Rat::from_i64(2));
    let Some(first) = points.first() else {
        return Some(vec![(None, None, Rat::zero())]);
    };
    let mut out = vec![(None, Some(first.clone()), first.checked_sub(&one).ok()?)];
    for pair in points.windows(2) {
        let mid = pair[0].checked_add(&pair[1]).ok()?.checked_div(&two).ok()?;
        out.push((Some(pair[0].clone()), Some(pair[1].clone()), mid));
    }
    if let Some(last) = points.last() {
        out.push((Some(last.clone()), None, last.checked_add(&one).ok()?));
    }
    Some(out)
}

fn extract_sum(left: &Expr, right: &Expr, var: &SymbolId) -> Option<LinearAbsSum> {
    let mut form = LinearAbsSum {
        terms: Vec::new(),
        slope: Rat::zero(),
        constant: Rat::zero(),
    };
    if !collect_expr(left, &Rat::one(), var, &mut form)
        || !collect_expr(right, &Rat::from_i64(-1), var, &mut form)
    {
        return None;
    }
    (!form.terms.is_empty() && form.terms.len() <= MAX_ABS_TERMS).then_some(form)
}

fn collect_expr(expr: &Expr, scale: &Rat, var: &SymbolId, out: &mut LinearAbsSum) -> bool {
    if let Expr::Add(items) = expr {
        return items.iter().all(|item| collect_expr(item, scale, var, out));
    }
    if let Some((coeff, inner)) = scaled_abs(expr) {
        let Ok(total) = scale.checked_mul(&coeff) else {
            return false;
        };
        if is_non_negative_abs_sum(inner) {
            return collect_expr(inner, &total, var, out);
        }
        let Some(poly) = UniPoly::from_expr(inner, var).ok().flatten() else {
            return false;
        };
        if poly.degree().is_none_or(|deg| deg > 1) {
            return false;
        }
        out.terms.push(AbsTerm {
            coeff: total,
            a: poly.coeff(1),
            b: poly.coeff(0),
        });
        return true;
    }
    let Some(poly) = UniPoly::from_expr(expr, var).ok().flatten() else {
        return false;
    };
    if poly.degree().is_some_and(|deg| deg > 1) {
        return false;
    }
    let (Ok(s), Ok(c)) = (
        scale.checked_mul(&poly.coeff(1)),
        scale.checked_mul(&poly.coeff(0)),
    ) else {
        return false;
    };
    let (Ok(ns), Ok(nc)) = (out.slope.checked_add(&s), out.constant.checked_add(&c)) else {
        return false;
    };
    (out.slope, out.constant) = (ns, nc);
    true
}

fn is_non_negative_abs_sum(expr: &Expr) -> bool {
    let Expr::Add(items) = expr else { return false };
    let mut saw_abs = false;
    for item in items {
        if scaled_abs(item).is_some_and(|(coeff, _)| !coeff.is_negative()) {
            saw_abs = true;
        } else if !exact_eval::constant_rational(item).is_some_and(|v| !v.is_negative()) {
            return false;
        }
    }
    saw_abs
}

fn scaled_abs(expr: &Expr) -> Option<(Rat, &Expr)> {
    if let Expr::Func(FuncKind::Abs, args) = expr
        && let [inner] = args.as_slice()
    {
        return Some((Rat::one(), inner));
    }
    let Expr::Mul(items) = expr else { return None };
    let (mut coeff, mut found) = (Rat::one(), None);
    for item in items {
        if let Expr::Func(FuncKind::Abs, args) = item
            && let [inner] = args.as_slice()
        {
            if found.is_some() {
                return None;
            }
            found = Some(inner);
        } else {
            coeff = coeff
                .checked_mul(&exact_eval::constant_rational(item)?)
                .ok()?;
        }
    }
    found.map(|inner| (coeff, inner))
}
