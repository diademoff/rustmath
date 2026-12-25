//! Piecewise-rational absolute-value inequality solver (`1..=3` non-nested `|u_i(x)|`).

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_rational;

use super::ineq_extra::{
    finish, holds, intervals_from_checks, relation, roots_of, sample_between, sorted_roots,
};
use super::kernels::KernelOutcome;

/// Solves general piecewise-rational absolute-value inequalities (`1..=3` non-nested `|u_i(x)|`).
pub(super) fn solve_rational_abs(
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
    let mut guards = super::multivar_rat::collect_denom_guards(&residual);
    super::ineq_steps::merge_guards(
        &mut guards,
        super::multivar_rat::collect_denom_guards(problem),
    );
    let check = |point: &QuadSurd| -> Result<bool, Unsupported> {
        match eval_surd_expr(&residual, var, point)? {
            Some(val) => Ok(holds(op, val.sign_real()?)),
            None => Ok(false),
        }
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    let chart_points = super::m2_sign_chart::points_of(critical.iter().cloned());
    let result = finish(current, var, intervals, guards.clone())?;
    let steps = super::ineq_steps::sign_chart_steps(current, var, problem, &critical);
    super::ineq_steps::attach_chart(result, problem, var, op, chart_points, &guards, steps)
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
        let cell_expr = replace_abs_signs(residual, &signs);
        // Preserve unreduced denominator poles before `extract_rational` cancels common factors.
        collect_raw_denom_roots(&cell_expr, var, &mut critical)?;
        let Some(form) = extract_rational(&cell_expr, var)? else {
            return Ok(None);
        };
        for root in roots_of(&form.numer)? {
            if lo
                .as_ref()
                .is_none_or(|l| root.cmp_real(l).ok() == Some(Ordering::Greater))
                && hi
                    .as_ref()
                    .is_none_or(|h| root.cmp_real(h).ok() == Some(Ordering::Less))
            {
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

fn collect_raw_denom_roots(
    expr: &Expr,
    var: &SymbolId,
    out: &mut Vec<QuadSurd>,
) -> Result<(), Unsupported> {
    match expr {
        Expr::Pow(b, e) => {
            if matches!(e.as_ref(), Expr::Int(v) if v.is_negative())
                && b.free_symbols().contains(var)
                && let Some(form) = extract_rational(b, var)?
            {
                out.extend(roots_of(&form.numer)?);
                out.extend(roots_of(&form.denom)?);
            }
            collect_raw_denom_roots(b, var, out)?;
            collect_raw_denom_roots(e, var, out)
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs
            .iter()
            .try_for_each(|x| collect_raw_denom_roots(x, var, out)),
        _ => Ok(()),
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
        Expr::Pow(b, e) => eval_surd_pow(b, e, var, pt),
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

fn eval_surd_pow(
    b: &Expr,
    e: &Expr,
    var: &SymbolId,
    pt: &QuadSurd,
) -> Result<Option<QuadSurd>, Unsupported> {
    let Some(base) = eval_surd_expr(b, var, pt)? else {
        return Ok(None);
    };
    let Expr::Int(v) = e else {
        return Ok(None);
    };
    let Some(n) = v.to_i64() else {
        return Ok(None);
    };
    let Some(abs) = u32::try_from(n.unsigned_abs()).ok().filter(|&k| k <= 12) else {
        return Ok(None);
    };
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
