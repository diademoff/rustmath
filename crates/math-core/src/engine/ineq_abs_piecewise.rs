//! Piecewise-linear absolute-value inequality solver (`sum c_i*|a_i*x + b_i| + d*x + e op 0`).

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{
    finish, holds, intervals_from_checks, relation, roots_of, sample_between, sorted_roots,
};
use super::kernels::KernelOutcome;
use super::poly_extract::num_error;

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

/// Solves a piecewise-linear sum of absolute values (`|x-1| + |x+2| < 5`, …).
pub(crate) fn solve(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let Some(form) = extract_sum(left, right, var)? else {
        return solve_rational_abs(current, problem, var);
    };
    let mut breakpoints = Vec::new();
    for term in &form.terms {
        if !term.a.is_zero() {
            let root = term.b.neg_val().checked_div(&term.a).map_err(num_error)?;
            breakpoints.push(root);
        }
    }
    breakpoints.sort();
    breakpoints.dedup();
    let mut critical: Vec<QuadSurd> = breakpoints.iter().map(QuadSurd::from_rat).collect();
    for (lower, upper, sample) in cells(&breakpoints)? {
        if let Some(root) = form.cell_root(&sample)?
            && lower.as_ref().is_none_or(|lo| root > *lo)
            && upper.as_ref().is_none_or(|hi| root < *hi)
        {
            critical.push(QuadSurd::from_rat(&root));
        }
    }
    let critical = sorted_roots(critical)?;
    let check = |point: &QuadSurd| -> Result<bool, Unsupported> {
        let value = form.eval_surd(point)?;
        Ok(holds(op, value.sign_real()?))
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    let chart_points = super::m2_sign_chart::points_of(critical);
    let result = finish(current, var, intervals, Vec::new())?;
    super::m2_sign_chart::attach(result, problem, var, op, chart_points, &[])
}

impl LinearAbsSum {
    fn cell_root(&self, sample: &Rat) -> Result<Option<Rat>, Unsupported> {
        let mut slope = self.slope.clone();
        let mut constant = self.constant.clone();
        for term in &self.terms {
            let val = term
                .a
                .checked_mul(sample)
                .map_err(num_error)?
                .checked_add(&term.b)
                .map_err(num_error)?;
            let sign = if val.is_negative() {
                term.coeff.neg_val()
            } else {
                term.coeff.clone()
            };
            slope = slope
                .checked_add(&sign.checked_mul(&term.a).map_err(num_error)?)
                .map_err(num_error)?;
            constant = constant
                .checked_add(&sign.checked_mul(&term.b).map_err(num_error)?)
                .map_err(num_error)?;
        }
        if slope.is_zero() {
            return Ok(None);
        }
        Ok(Some(
            constant.neg_val().checked_div(&slope).map_err(num_error)?,
        ))
    }

    fn eval_surd(&self, point: &QuadSurd) -> Result<QuadSurd, Unsupported> {
        let mut total = QuadSurd::from_rat(&self.slope)
            .checked_mul(point)?
            .checked_add(&QuadSurd::from_rat(&self.constant))?;
        let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
        for term in &self.terms {
            let mut inner = QuadSurd::from_rat(&term.a)
                .checked_mul(point)?
                .checked_add(&QuadSurd::from_rat(&term.b))?;
            if inner.sign_real()? == Ordering::Less {
                inner = inner.checked_mul(&neg_one)?;
            }
            let scaled = QuadSurd::from_rat(&term.coeff).checked_mul(&inner)?;
            total = total.checked_add(&scaled)?;
        }
        Ok(total)
    }
}

type Cell = (Option<Rat>, Option<Rat>, Rat);

fn cells(points: &[Rat]) -> Result<Vec<Cell>, Unsupported> {
    let one = Rat::one();
    let two = Rat::from_i64(2);
    let Some(first) = points.first() else {
        return Ok(vec![(None, None, Rat::zero())]);
    };
    let mut out = vec![(
        None,
        Some(first.clone()),
        first.checked_sub(&one).map_err(num_error)?,
    )];
    for pair in points.windows(2) {
        let mid = pair[0]
            .checked_add(&pair[1])
            .map_err(num_error)?
            .checked_div(&two)
            .map_err(num_error)?;
        out.push((Some(pair[0].clone()), Some(pair[1].clone()), mid));
    }
    if let Some(last) = points.last() {
        out.push((
            Some(last.clone()),
            None,
            last.checked_add(&one).map_err(num_error)?,
        ));
    }
    Ok(out)
}

fn extract_sum(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<LinearAbsSum>, Unsupported> {
    let mut form = LinearAbsSum {
        terms: Vec::new(),
        slope: Rat::zero(),
        constant: Rat::zero(),
    };
    if !collect_expr(left, &Rat::one(), var, &mut form)? {
        return Ok(None);
    }
    if !collect_expr(right, &Rat::from_i64(-1), var, &mut form)? {
        return Ok(None);
    }
    if form.terms.is_empty() || form.terms.len() > MAX_ABS_TERMS {
        return Ok(None);
    }
    Ok(Some(form))
}

fn collect_expr(
    expr: &Expr,
    scale: &Rat,
    var: &SymbolId,
    out: &mut LinearAbsSum,
) -> Result<bool, Unsupported> {
    if let Expr::Add(items) = expr {
        for item in items {
            if !collect_expr(item, scale, var, out)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    if let Some((coeff, inner)) = scaled_abs(expr)? {
        if is_non_negative_abs_sum(inner)? {
            let total = scale.checked_mul(&coeff).map_err(num_error)?;
            return collect_expr(inner, &total, var, out);
        }
        let Some(poly) = UniPoly::from_expr(inner, var)? else {
            return Ok(false);
        };
        if poly.degree().is_none_or(|deg| deg > 1) {
            return Ok(false);
        }
        let total = scale.checked_mul(&coeff).map_err(num_error)?;
        out.terms.push(AbsTerm {
            coeff: total,
            a: poly.coeff(1),
            b: poly.coeff(0),
        });
        return Ok(true);
    }
    let Some(poly) = UniPoly::from_expr(expr, var)? else {
        return Ok(false);
    };
    if poly.degree().is_some_and(|deg| deg > 1) {
        return Ok(false);
    }
    out.slope = out
        .slope
        .checked_add(&scale.checked_mul(&poly.coeff(1)).map_err(num_error)?)
        .map_err(num_error)?;
    out.constant = out
        .constant
        .checked_add(&scale.checked_mul(&poly.coeff(0)).map_err(num_error)?)
        .map_err(num_error)?;
    Ok(true)
}

fn scaled_abs(expr: &Expr) -> Result<Option<(Rat, &Expr)>, Unsupported> {
    if let Expr::Func(FuncKind::Abs, args) = expr
        && let [inner] = args.as_slice()
    {
        return Ok(Some((Rat::one(), inner)));
    }
    let Expr::Mul(items) = expr else {
        return Ok(None);
    };
    let mut coeff = Rat::one();
    let mut found: Option<&Expr> = None;
    for item in items {
        if let Expr::Func(FuncKind::Abs, args) = item
            && let [inner] = args.as_slice()
        {
            if found.is_some() {
                return Ok(None);
            }
            found = Some(inner);
        } else if let Some(val) = rat_const(item)? {
            coeff = coeff.checked_mul(&val).map_err(num_error)?;
        } else {
            return Ok(None);
        }
    }
    Ok(found.map(|inner| (coeff, inner)))
}

fn is_non_negative_abs_sum(expr: &Expr) -> Result<bool, Unsupported> {
    let Expr::Add(items) = expr else {
        return Ok(false);
    };
    let mut saw_abs = false;
    for item in items {
        if let Some((coeff, _)) = scaled_abs(item)?
            && !coeff.is_negative()
        {
            saw_abs = true;
        } else if let Some(val) = rat_const(item)?
            && !val.is_negative()
        {
        } else {
            return Ok(false);
        }
    }
    Ok(saw_abs)
}

fn rat_const(expr: &Expr) -> Result<Option<Rat>, Unsupported> {
    match expr {
        Expr::Int(v) => Ok(Some(Rat::from_int(v.clone()))),
        Expr::Rat(v) => Ok(Some(v.clone())),
        _ => Ok(None),
    }
}

/// Solves general piecewise-rational absolute-value inequalities (`1..=3` non-nested `|u_i(x)|`).
fn solve_rational_abs(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let mut abs_args = Vec::new();
    collect_abs_args(left, var, &mut abs_args);
    collect_abs_args(right, var, &mut abs_args);
    if abs_args.is_empty() || abs_args.len() > 3 || abs_args.iter().any(has_any_abs) {
        return Ok(None);
    }
    let residual = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let Some(critical) = rational_abs_critical(&residual, &abs_args, var)? else {
        return Ok(None);
    };
    let guards = super::multivar_rat::collect_denom_guards(problem);
    let check = |point: &QuadSurd| -> Result<bool, Unsupported> {
        let Some(val) = eval_surd_expr(&residual, var, point)? else {
            return Ok(false);
        };
        Ok(holds(op, val.sign_real()?))
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    let chart_points = super::m2_sign_chart::points_of(critical);
    let result = finish(current, var, intervals, guards.clone())?;
    super::m2_sign_chart::attach(result, problem, var, op, chart_points, &guards)
}

fn rational_abs_critical(
    residual: &Expr,
    abs_args: &[Expr],
    var: &SymbolId,
) -> Result<Option<Vec<QuadSurd>>, Unsupported> {
    let mut breakpoints = Vec::new();
    for arg in abs_args {
        let Some(form) = extract_rational(arg, var)? else {
            return Ok(None);
        };
        breakpoints.extend(roots_of(&form.numer)?);
        breakpoints.extend(roots_of(&form.denom)?);
    }
    let breakpoints = sorted_roots(breakpoints)?;
    let mut critical = breakpoints.clone();
    for (lo, hi, sample) in breakpoint_cells(&breakpoints)? {
        let mut signs = Vec::with_capacity(abs_args.len());
        for arg in abs_args {
            let Some(val) = eval_surd_expr(arg, var, &sample)? else {
                return Ok(None);
            };
            let s = if val.sign_real()? == Ordering::Less {
                -1
            } else {
                1
            };
            signs.push((arg.clone(), s));
        }
        let Some(form) = extract_rational(&replace_abs_signs(residual, &signs), var)? else {
            return Ok(None);
        };
        for root in roots_of(&form.numer)? {
            let inside = lo
                .as_ref()
                .is_none_or(|l| root.cmp_real(l).ok() == Some(Ordering::Greater))
                && hi
                    .as_ref()
                    .is_none_or(|h| root.cmp_real(h).ok() == Some(Ordering::Less));
            if inside {
                critical.push(root);
            }
        }
        critical.extend(roots_of(&form.denom)?);
    }
    Ok(Some(sorted_roots(critical)?))
}

type BreakCell = (Option<QuadSurd>, Option<QuadSurd>, QuadSurd);

fn breakpoint_cells(breakpoints: &[QuadSurd]) -> Result<Vec<BreakCell>, Unsupported> {
    let one = QuadSurd::from_rat(&Rat::one());
    let mut cells = Vec::new();
    if let Some(first) = breakpoints.first() {
        cells.push((None, Some(first.clone()), first.checked_sub(&one)?));
        for pair in breakpoints.windows(2) {
            cells.push((
                Some(pair[0].clone()),
                Some(pair[1].clone()),
                sample_between(&pair[0], &pair[1])?,
            ));
        }
        if let Some(last) = breakpoints.last() {
            cells.push((Some(last.clone()), None, last.checked_add(&one)?));
        }
    } else {
        cells.push((None, None, QuadSurd::from_rat(&Rat::zero())));
    }
    Ok(cells)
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

fn eval_surd_expr(
    expr: &Expr,
    var: &SymbolId,
    pt: &QuadSurd,
) -> Result<Option<QuadSurd>, Unsupported> {
    match expr {
        Expr::Int(v) => Ok(Some(QuadSurd::from_rat(&Rat::from_int(v.clone())))),
        Expr::Rat(r) => Ok(Some(QuadSurd::from_rat(r))),
        Expr::Symbol(s) if s == var => Ok(Some(pt.clone())),
        Expr::Add(items) => {
            let mut acc = QuadSurd::from_rat(&Rat::zero());
            for item in items {
                let Some(v) = eval_surd_expr(item, var, pt)? else {
                    return Ok(None);
                };
                acc = acc.checked_add(&v)?;
            }
            Ok(Some(acc))
        }
        Expr::Mul(items) => {
            let mut acc = QuadSurd::from_rat(&Rat::one());
            for item in items {
                let Some(v) = eval_surd_expr(item, var, pt)? else {
                    return Ok(None);
                };
                acc = acc.checked_mul(&v)?;
            }
            Ok(Some(acc))
        }
        Expr::Pow(b, e) => {
            let Some(base) = eval_surd_expr(b, var, pt)? else {
                return Ok(None);
            };
            let Some(n) = (match e.as_ref() {
                Expr::Int(v) => v.to_i64(),
                _ => None,
            }) else {
                return Ok(None);
            };
            let abs = u32::try_from(n.unsigned_abs()).ok().filter(|&k| k <= 12);
            let Some(abs) = abs else { return Ok(None) };
            if n < 0 {
                if base.is_zero() {
                    return Ok(None);
                }
                let p = base.checked_pow(abs)?;
                Ok(Some(QuadSurd::from_rat(&Rat::one()).checked_div(&p)?))
            } else {
                Ok(Some(base.checked_pow(abs)?))
            }
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let Some(v) = eval_surd_expr(&args[0], var, pt)? else {
                return Ok(None);
            };
            if v.sign_real()? == Ordering::Less {
                Ok(Some(
                    v.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))?,
                ))
            } else {
                Ok(Some(v))
            }
        }
        _ => Ok(None),
    }
}
