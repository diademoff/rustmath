//! Independent critical-point completeness checker for piecewise-linear
//! sums of absolute values (`sum c_i*|a_i*x + b_i| + d*x + e op 0`).

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_shapes_abs_rat::{
    has_point, rational_abs_critical_points, rational_abs_is_complete,
};
use super::{exact_eval, interval_scan};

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

/// Independently solves `c*|u(x)| + k = surd` (negative RHS -> empty) and
/// signed piecewise-linear `sum c_i*|a_i*x + b_i| + d*x + e = 0` equations
/// into exact coalesced real intervals (empty `Vec` proves `NoSolution`).
pub(super) fn abs_eq_intervals(
    problem: &Expr,
    var: &SymbolId,
) -> Option<Vec<crate::ast::Interval>> {
    use crate::ast::{Bound, Condition, Interval, RelOp};
    use crate::canon::interval::coalesce_intervals;
    let (op, left, right) = interval_scan::rel_parts(problem)?;
    if op != RelOp::Eq {
        return None;
    }
    if single_abs_negative_rhs(left, right) {
        return Some(Vec::new());
    }
    let form = extract_sum(left, right, var)?;
    let mut breaks = Vec::new();
    for term in &form.terms {
        if !term.a.is_zero() {
            breaks.push(term.b.neg_val().checked_div(&term.a).ok()?);
        }
    }
    breaks.sort();
    breaks.dedup();
    let mut raw = Vec::new();
    for (lo, hi, sample) in cells(&breaks)? {
        let (slope, intercept) = cell_linear(&form, &sample)?;
        if slope.is_zero() {
            if intercept.is_zero() {
                let lb = lo
                    .as_ref()
                    .map_or_else(Bound::neg_inf, |v| Bound::open(rat_expr(v)));
                let ub = hi
                    .as_ref()
                    .map_or_else(Bound::pos_inf, |v| Bound::open(rat_expr(v)));
                raw.push(Interval::new(lb, ub).ok()?);
            }
            continue;
        }
        let root = intercept.neg_val().checked_div(&slope).ok()?;
        let inside = lo.as_ref().is_none_or(|v| root > *v) && hi.as_ref().is_none_or(|v| root < *v);
        if inside {
            raw.push(Interval::point(rat_expr(&root)));
        }
    }
    for bp in &breaks {
        if eval_linear_abs(&form, bp)?.is_zero() {
            raw.push(Interval::point(rat_expr(bp)));
        }
    }
    coalesce_intervals(raw, &Condition::empty()).ok()
}

fn single_abs_negative_rhs(left: &Expr, right: &Expr) -> bool {
    let residual = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let mut terms = Vec::new();
    flatten_add(&residual, &mut terms);
    let mut abs_sign: Option<core::cmp::Ordering> = None;
    let mut const_sum = QuadSurd::from_rat(&Rat::zero());
    for term in terms {
        if let Some((coeff, _)) = scaled_abs(term) {
            let s = coeff.cmp(&Rat::zero());
            if s == core::cmp::Ordering::Equal {
                continue;
            }
            match abs_sign {
                None => abs_sign = Some(s),
                Some(prev) if prev == s => {}
                Some(_) => return false,
            }
        } else if let Some(val) = exact_eval::constant_expr_value(term) {
            let Ok(next) = const_sum.checked_add(&val) else {
                return false;
            };
            const_sum = next;
        } else {
            return false;
        }
    }
    let Some(s) = abs_sign else {
        return false;
    };
    let Ok(cs) = const_sum.sign_real() else {
        return false;
    };
    (s == core::cmp::Ordering::Greater && cs == core::cmp::Ordering::Greater)
        || (s == core::cmp::Ordering::Less && cs == core::cmp::Ordering::Less)
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_add(i, out)),
        other => out.push(other),
    }
}

fn cell_linear(form: &LinearAbsSum, sample: &Rat) -> Option<(Rat, Rat)> {
    let mut slope = form.slope.clone();
    let mut intercept = form.constant.clone();
    for term in &form.terms {
        let val = term.a.checked_mul(sample).ok()?.checked_add(&term.b).ok()?;
        let eff = if val.is_negative() {
            term.coeff.neg_val()
        } else {
            term.coeff.clone()
        };
        slope = slope.checked_add(&eff.checked_mul(&term.a).ok()?).ok()?;
        intercept = intercept
            .checked_add(&eff.checked_mul(&term.b).ok()?)
            .ok()?;
    }
    Some((slope, intercept))
}

fn eval_linear_abs(form: &LinearAbsSum, x: &Rat) -> Option<Rat> {
    let mut total = form
        .slope
        .checked_mul(x)
        .ok()?
        .checked_add(&form.constant)
        .ok()?;
    for term in &form.terms {
        let inner = term.a.checked_mul(x).ok()?.checked_add(&term.b).ok()?;
        let abs_v = if inner.is_negative() {
            inner.neg_val()
        } else {
            inner
        };
        total = total
            .checked_add(&term.coeff.checked_mul(&abs_v).ok()?)
            .ok()?;
    }
    Some(total)
}

fn rat_expr(v: &Rat) -> Expr {
    if v.is_integer() {
        Expr::Int(v.numer())
    } else {
        Expr::Rat(v.clone())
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
    if let Some(required) = critical_points(left, right, var) {
        return required.iter().all(|point| has_point(critical, point));
    }
    rational_abs_is_complete(left, right, var, critical)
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
