//! Helper routines for breakpoint collection and cell evaluation in `abs_eq_general`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Bound, Expr, FuncKind, Interval, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_rational;

use super::super::ineq_extra::{roots_of, sample_between, sorted_roots};

const MAX_ABS_DEPTH: usize = 6;
const MAX_BREAKPOINTS: usize = 24;

pub(super) type BreakCell = (Option<QuadSurd>, Option<QuadSurd>, QuadSurd);

pub(super) fn contains_any_abs(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Abs, _)) || expr.any_child(contains_any_abs)
}

pub(super) fn has_var_abs(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => args[0].free_symbols().contains(var),
        other => other.any_child(|c| has_var_abs(c, var)),
    }
}

fn signed_int(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(v) => v.to_i64(),
        Expr::Mul(xs) => match xs.as_slice() {
            [Expr::Int(a), Expr::Int(b)] => a.to_i64()?.checked_mul(b.to_i64()?),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn is_abs_rational_expr(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Symbol(s) => s == var,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(|x| is_abs_rational_expr(x, var)),
        Expr::Pow(b, e) => {
            signed_int(e).is_some_and(|k| k.unsigned_abs() <= 8) && is_abs_rational_expr(b, var)
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => is_abs_rational_expr(&args[0], var),
        _ => false,
    }
}

pub(super) fn eval_zero(expr: &Expr, var: &SymbolId, pt: &QuadSurd) -> bool {
    crate::verify::eval_at_point(expr, var, pt).is_some_and(|v| v.is_zero())
}

fn collect_innermost_abs(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            if contains_any_abs(&a[0]) {
                collect_innermost_abs(&a[0], out);
            } else if !out.contains(&a[0]) {
                out.push(a[0].clone());
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_innermost_abs(x, out))
        }
        Expr::Pow(b, e) => {
            collect_innermost_abs(b, out);
            collect_innermost_abs(e, out);
        }
        _ => {}
    }
}

pub(super) fn unwrap_one_layer(expr: &Expr, var: &SymbolId, sample: &QuadSurd) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            if !contains_any_abs(&a[0]) {
                let val = crate::verify::eval_at_point(&a[0], var, sample)?;
                return Some(if val.sign_real().ok()? == Ordering::Less {
                    Expr::mul(vec![Expr::int(-1), a[0].clone()])
                } else {
                    a[0].clone()
                });
            }
            Some(Expr::func(
                FuncKind::Abs,
                vec![unwrap_one_layer(&a[0], var, sample)?],
            ))
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| unwrap_one_layer(x, var, sample))
            .collect::<Option<_>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| unwrap_one_layer(x, var, sample))
            .collect::<Option<_>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            unwrap_one_layer(b, var, sample)?,
            e.as_ref().clone(),
        )),
        other => Some(other.clone()),
    }
}

pub(super) fn collect_raw_denom_roots(
    expr: &Expr,
    var: &SymbolId,
    out: &mut Vec<QuadSurd>,
) -> Result<bool, Unsupported> {
    match expr {
        Expr::Pow(b, e) => {
            if signed_int(e).is_some_and(|k| k < 0) && b.free_symbols().contains(var) {
                match extract_rational(b, var) {
                    Ok(Some(form)) if !form.numer.is_zero() => {
                        out.extend(roots_of(&form.numer)?);
                        out.extend(roots_of(&form.denom)?);
                    }
                    Ok(_) | Err(Unsupported::OutOfScope("division_by_zero")) => return Ok(false),
                    Err(err) => return Err(err),
                }
            }
            Ok(collect_raw_denom_roots(b, var, out)? && collect_raw_denom_roots(e, var, out)?)
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for x in xs {
                if !collect_raw_denom_roots(x, var, out)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(true),
    }
}

pub(super) fn breakpoint_cells(breaks: &[QuadSurd]) -> Result<Vec<BreakCell>, Unsupported> {
    let one = QuadSurd::from_rat(&Rat::one());
    let Some(first) = breaks.first() else {
        return Ok(vec![(None, None, QuadSurd::from_rat(&Rat::zero()))]);
    };
    let mut out = vec![(None, Some(first.clone()), first.checked_sub(&one)?)];
    for pair in breaks.windows(2) {
        out.push((
            Some(pair[0].clone()),
            Some(pair[1].clone()),
            sample_between(&pair[0], &pair[1])?,
        ));
    }
    if let Some(last) = breaks.last() {
        out.push((Some(last.clone()), None, last.checked_add(&one)?));
    }
    Ok(out)
}

pub(super) fn in_open_cell(pt: &QuadSurd, lo: Option<&QuadSurd>, hi: Option<&QuadSurd>) -> bool {
    lo.is_none_or(|l| pt.cmp_real(l).ok() == Some(Ordering::Greater))
        && hi.is_none_or(|h| pt.cmp_real(h).ok() == Some(Ordering::Less))
}

pub(super) fn collect_all_breakpoints(
    residual: &Expr,
    var: &SymbolId,
) -> Result<Option<Vec<QuadSurd>>, Unsupported> {
    let mut breaks: Vec<QuadSurd> = Vec::new();
    for layer in 0..=MAX_ABS_DEPTH {
        let (mut next_breaks, mut any_abs) = (Vec::new(), false);
        for (lo, hi, sample) in breakpoint_cells(&breaks)? {
            let Some(cur) =
                (0..layer).try_fold(residual.clone(), |c, _| unwrap_one_layer(&c, var, &sample))
            else {
                continue;
            };
            if !contains_any_abs(&cur) {
                continue;
            }
            any_abs = true;
            let mut inner = Vec::new();
            collect_innermost_abs(&cur, &mut inner);
            for arg in inner {
                let mut local = Vec::new();
                if !collect_raw_denom_roots(&arg, var, &mut local)? {
                    continue;
                }
                match extract_rational(&arg, var) {
                    Ok(Some(f)) => {
                        local.extend(roots_of(&f.numer)?);
                        local.extend(roots_of(&f.denom)?);
                    }
                    Err(Unsupported::OutOfScope("division_by_zero")) => continue,
                    Ok(None) => return Ok(None),
                    Err(err) => return Err(err),
                }
                next_breaks.extend(
                    local
                        .into_iter()
                        .filter(|r| in_open_cell(r, lo.as_ref(), hi.as_ref())),
                );
            }
        }
        if !any_abs {
            return Ok(Some(breaks));
        }
        breaks.extend(next_breaks);
        breaks = sorted_roots(breaks)?;
        if breaks.len() > MAX_BREAKPOINTS {
            return Ok(None);
        }
    }
    Ok(None)
}

pub(super) fn push_open_cell_split(
    residual: &Expr,
    var: &SymbolId,
    lo: Option<&QuadSurd>,
    hi: Option<&QuadSurd>,
    poles: &[QuadSurd],
    raw: &mut Vec<Interval>,
) -> Result<bool, Unsupported> {
    let one = QuadSurd::from_rat(&Rat::one());
    let mut bounds: Vec<Option<QuadSurd>> = vec![lo.cloned()];
    bounds.extend(poles.iter().cloned().map(Some));
    bounds.push(hi.cloned());
    let mut added = false;
    for pair in bounds.windows(2) {
        let (a, b) = (pair[0].as_ref(), pair[1].as_ref());
        let sample = match (a, b) {
            (Some(l), Some(h)) => sample_between(l, h)?,
            (Some(l), None) => l.checked_add(&one)?,
            (None, Some(h)) => h.checked_sub(&one)?,
            (None, None) => QuadSurd::from_rat(&Rat::zero()),
        };
        if eval_zero(residual, var, &sample) {
            let lb = a.map_or_else(Bound::neg_inf, |v| Bound::open(v.to_expr()));
            let ub = b.map_or_else(Bound::pos_inf, |v| Bound::open(v.to_expr()));
            raw.push(Interval::new(lb, ub)?);
            added = true;
        }
    }
    Ok(added)
}
