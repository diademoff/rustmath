//! Independent critical-point completeness checker for piecewise-linear
//! sums of absolute values (`sum c_i*|a_i*x + b_i| + d*x + e op 0`).

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::{exact_eval, interval_scan, rational_eval, sturm};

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

/// Appends every breakpoint and interior root of a piecewise-linear or piecewise-rational abs form.
pub(super) fn add_boundaries(left: &Expr, right: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) {
    if let Some(points) =
        critical_points(left, right, var).or_else(|| rational_abs_critical_points(left, right, var))
    {
        out.extend(points);
    }
}

/// Returns `true` when `left op right` is a piecewise-linear or piecewise-rational abs form
/// and `critical` contains every breakpoint, pole, and interior root.
pub(super) fn is_complete(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    critical: &[QuadSurd],
) -> bool {
    let Some(required) = critical_points(left, right, var)
        .or_else(|| rational_abs_critical_points(left, right, var))
    else {
        return false;
    };
    required.iter().all(|point| {
        critical
            .iter()
            .any(|candidate| candidate.cmp_real(point).ok() == Some(core::cmp::Ordering::Equal))
    })
}

fn critical_points(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<QuadSurd>> {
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
    let mut slope = form.slope.clone();
    let mut constant = form.constant.clone();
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
        return Some(None);
    }
    Some(Some(constant.neg_val().checked_div(&slope).ok()?))
}

type Cell = (Option<Rat>, Option<Rat>, Rat);

fn cells(points: &[Rat]) -> Option<Vec<Cell>> {
    let one = Rat::one();
    let two = Rat::from_i64(2);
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
    if !collect_expr(left, &Rat::one(), var, &mut form) {
        return None;
    }
    if !collect_expr(right, &Rat::from_i64(-1), var, &mut form) {
        return None;
    }
    (!form.terms.is_empty() && form.terms.len() <= MAX_ABS_TERMS).then_some(form)
}

fn collect_expr(expr: &Expr, scale: &Rat, var: &SymbolId, out: &mut LinearAbsSum) -> bool {
    if let Expr::Add(items) = expr {
        return items.iter().all(|item| collect_expr(item, scale, var, out));
    }
    if let Some((coeff, inner)) = scaled_abs(expr) {
        if is_non_negative_abs_sum(inner) {
            let Ok(total) = scale.checked_mul(&coeff) else {
                return false;
            };
            return collect_expr(inner, &total, var, out);
        }
        let Some(poly) = UniPoly::from_expr(inner, var).ok().flatten() else {
            return false;
        };
        if poly.degree().is_none_or(|deg| deg > 1) {
            return false;
        }
        let Ok(total) = scale.checked_mul(&coeff) else {
            return false;
        };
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
    out.slope = ns;
    out.constant = nc;
    true
}

fn is_non_negative_abs_sum(expr: &Expr) -> bool {
    let Expr::Add(items) = expr else {
        return false;
    };
    let mut saw_abs = false;
    for item in items {
        if let Some((coeff, _)) = scaled_abs(item)
            && !coeff.is_negative()
        {
            saw_abs = true;
        } else if exact_eval::constant_rational(item).is_some_and(|v| !v.is_negative()) {
        } else {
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
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut found: Option<&Expr> = None;
    for item in items {
        if let Expr::Func(FuncKind::Abs, args) = item
            && let [inner] = args.as_slice()
        {
            if found.is_some() {
                return None;
            }
            found = Some(inner);
        } else {
            let val = exact_eval::constant_rational(item)?;
            coeff = coeff.checked_mul(&val).ok()?;
        }
    }
    found.map(|inner| (coeff, inner))
}

/// Independent Sturm-complete critical points for general piecewise-rational abs inequalities.
fn rational_abs_critical_points(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<QuadSurd>> {
    let mut abs_args = Vec::new();
    collect_abs_args(left, var, &mut abs_args);
    collect_abs_args(right, var, &mut abs_args);
    if abs_args.is_empty() || abs_args.len() > 3 || abs_args.iter().any(has_any_abs) {
        return None;
    }
    let mut breakpoints = Vec::new();
    for arg in &abs_args {
        let (num, den) = rational_eval::univariate_fraction(arg, &Expr::int(0), var)?;
        breakpoints.extend(complete_poly_roots(&num)?);
        breakpoints.extend(complete_poly_roots(&den)?);
    }
    let breakpoints = interval_scan::sorted_critical(breakpoints)?;
    let samples = interval_scan::cell_samples(&breakpoints)?;
    let mut out = breakpoints.clone();
    for (idx, sample) in samples.iter().enumerate() {
        let lo = idx.checked_sub(1).and_then(|i| breakpoints.get(i));
        let hi = breakpoints.get(idx);
        let mut signs = Vec::with_capacity(abs_args.len());
        for arg in &abs_args {
            let val = exact_eval::eval_at_point(arg, var, sample)?;
            let s = if val.sign_real().ok()? == core::cmp::Ordering::Less {
                -1
            } else {
                1
            };
            signs.push((arg.clone(), s));
        }
        let l_c = replace_abs_signs(left, &signs);
        let r_c = replace_abs_signs(right, &signs);
        let (num, den) = rational_eval::univariate_fraction(&l_c, &r_c, var)?;
        for root in complete_poly_roots(&num)? {
            if lo.is_none_or(|l| root.cmp_real(l).ok() == Some(core::cmp::Ordering::Greater))
                && hi.is_none_or(|h| root.cmp_real(h).ok() == Some(core::cmp::Ordering::Less))
            {
                out.push(root);
            }
        }
        out.extend(complete_poly_roots(&den)?);
    }
    Some(out)
}

fn complete_poly_roots(poly: &crate::poly::unipoly::UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let roots = interval_scan::roots_of(poly)?;
    (sturm::real_root_count(poly) == Ok(roots.len())).then_some(roots)
}

fn collect_abs_args(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            if args[0].free_symbols().contains(var) && !out.contains(&args[0]) {
                out.push(args[0].clone());
            }
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            items.iter().for_each(|i| collect_abs_args(i, var, out));
        }
        Expr::Pow(b, e) => {
            collect_abs_args(b, var, out);
            collect_abs_args(e, var, out);
        }
        _ => {}
    }
}

fn has_any_abs(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Abs, _)) || expr.any_child(has_any_abs)
}

fn replace_abs_signs(expr: &Expr, signs: &[(Expr, i64)]) -> Expr {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            if let Some((_, s)) = signs.iter().find(|(a, _)| a == &args[0]) {
                return if *s < 0 {
                    Expr::mul(vec![Expr::int(-1), args[0].clone()])
                } else {
                    args[0].clone()
                };
            }
            expr.clone()
        }
        Expr::Add(items) => Expr::add(items.iter().map(|i| replace_abs_signs(i, signs)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| replace_abs_signs(i, signs)).collect()),
        Expr::Pow(b, e) => Expr::pow(replace_abs_signs(b, signs), replace_abs_signs(e, signs)),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter().map(|a| replace_abs_signs(a, signs)).collect(),
        ),
        other => other.clone(),
    }
}
