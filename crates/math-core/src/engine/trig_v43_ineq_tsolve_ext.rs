//! Piecewise single-abs and quadratic-surd `t`-inequality solvers for `tsolve`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::eval_num::{flatten_add, flatten_mul};
use super::ext::{diff_expr, neg_expr};
use crate::engine::ineq_extra::{holds, intervals_from_checks, sorted_roots};

/// Solves single-abs surd-quadratic inequalities like `t^2 >= (|t - sqrt(3)| + sqrt(3)) * t`.
pub(super) fn solve_t_piecewise_abs(
    op: RelOp,
    tl: &Expr,
    tr: &Expr,
    t_sym: &SymbolId,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let diff = diff_expr(tl, tr);
    let Some(abs_arg) = find_first_abs(&diff, t_sym) else {
        return Ok(None);
    };
    let Some((a, b)) = surd_linear(&abs_arg, t_sym) else {
        return Ok(None);
    };
    let split = b
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))?
        .checked_div(&a)?;
    let pos_e = replace_abs(&diff, &abs_arg, abs_arg.clone());
    let neg_e = replace_abs(&diff, &abs_arg, neg_expr(abs_arg.clone()));
    let (Some(p_pos), Some(p_neg)) = (surd_quad(&pos_e, t_sym), surd_quad(&neg_e, t_sym)) else {
        return Ok(None);
    };
    let mut crit = vec![split.clone()];
    crit.extend(surd_quad_roots(&p_pos)?);
    crit.extend(surd_quad_roots(&p_neg)?);
    let critical = sorted_roots(crit)?;
    let a_pos = a.sign_real()? == Ordering::Greater;
    let eval_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let ord = pt.cmp_real(&split)?;
        let use_pos = if a_pos {
            ord != Ordering::Less
        } else {
            ord != Ordering::Greater
        };
        let poly = if use_pos { &p_pos } else { &p_neg };
        Ok(holds(op, eval_surd_quad(poly, pt)?.sign_real()?))
    };
    intervals_from_checks(&critical, eval_pt, eval_pt).map(Some)
}

/// Solves quadratics with irrational `QuadSurd` coefficients (e.g. `sqrt(2)*t^2 + 3t - 5*sqrt(2)`).
pub(super) fn solve_t_surd_quad(
    op: RelOp,
    tl: &Expr,
    tr: &Expr,
    t_sym: &SymbolId,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let diff = diff_expr(tl, tr);
    let Some(q) = surd_quad(&diff, t_sym) else {
        return Ok(None);
    };
    if q.0.b().is_zero() && q.1.b().is_zero() && q.2.b().is_zero() {
        return Ok(None);
    }
    let critical = sorted_roots(surd_quad_roots(&q)?)?;
    let eval_pt = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        Ok(holds(op, eval_surd_quad(&q, pt)?.sign_real()?))
    };
    intervals_from_checks(&critical, eval_pt, eval_pt).map(Some)
}

fn find_first_abs(e: &Expr, var: &SymbolId) -> Option<Expr> {
    match e {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 && a[0].free_symbols().contains(var) => {
            Some(a[0].clone())
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_first_abs(x, var))
        }
        Expr::Pow(b, p) => find_first_abs(b, var).or_else(|| find_first_abs(p, var)),
        _ => None,
    }
}

fn replace_abs(e: &Expr, target: &Expr, repl: Expr) -> Expr {
    match e {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 && a[0] == *target => repl,
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| replace_abs(x, target, repl.clone()))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| replace_abs(x, target, repl.clone()))
                .collect(),
        ),
        Expr::Pow(b, p) => Expr::pow(
            replace_abs(b, target, repl.clone()),
            replace_abs(p, target, repl),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|x| replace_abs(x, target, repl.clone()))
                .collect(),
        ),
        _ => e.clone(),
    }
}

fn surd_linear(expr: &Expr, var: &SymbolId) -> Option<(QuadSurd, QuadSurd)> {
    let (c2, c1, c0) = surd_quad(expr, var)?;
    (c2.is_zero() && !c1.is_zero()).then_some((c1, c0))
}

fn surd_quad(expr: &Expr, var: &SymbolId) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let exp = canon_expand(expr).ok()?;
    let mut terms = Vec::new();
    flatten_add(&exp, &mut terms);
    let z = QuadSurd::from_rat(&Rat::zero());
    let (mut c2, mut c1, mut c0) = (z.clone(), z.clone(), z);
    for t in terms {
        let mut fs = Vec::new();
        flatten_mul(t, &mut fs);
        let (mut coeff, mut deg) = (QuadSurd::from_rat(&Rat::one()), 0u32);
        for f in fs {
            if !f.free_symbols().contains(var) {
                coeff = coeff
                    .checked_mul(&QuadSurd::try_from_expr(&canon(f).ok()?).ok()??)
                    .ok()?;
            } else if *f == Expr::Symbol(var.clone()) {
                deg += 1;
            } else if let Expr::Pow(b, e) = f
                && **b == Expr::Symbol(var.clone())
                && **e == Expr::int(2)
            {
                deg += 2;
            } else {
                return None;
            }
        }
        match deg {
            0 => c0 = c0.checked_add(&coeff).ok()?,
            1 => c1 = c1.checked_add(&coeff).ok()?,
            2 => c2 = c2.checked_add(&coeff).ok()?,
            _ => return None,
        }
    }
    Some((c2, c1, c0))
}

fn surd_quad_roots(q: &(QuadSurd, QuadSurd, QuadSurd)) -> Result<Vec<QuadSurd>, Unsupported> {
    let (a, b, c) = q;
    let neg1 = QuadSurd::from_rat(&Rat::from_i64(-1));
    if a.is_zero() {
        return Ok(if b.is_zero() {
            Vec::new()
        } else {
            vec![c.checked_mul(&neg1)?.checked_div(b)?]
        });
    }
    let four_ac = QuadSurd::from_rat(&Rat::from_i64(4))
        .checked_mul(a)?
        .checked_mul(c)?;
    let disc = b.checked_mul(b)?.checked_sub(&four_ac)?;
    if disc.sign_real()? == Ordering::Less {
        return Ok(Vec::new());
    }
    let disc_e = canon(&Expr::func(FuncKind::Sqrt, vec![disc.to_expr()]))?;
    let Some(root_d) = QuadSurd::try_from_expr(&disc_e)? else {
        return Err(Unsupported::OutOfScope("nested_surd_discriminant"));
    };
    let two_a = QuadSurd::from_rat(&Rat::from_i64(2)).checked_mul(a)?;
    let neg_b = b.checked_mul(&neg1)?;
    let r1 = neg_b.checked_add(&root_d)?.checked_div(&two_a)?;
    let r2 = neg_b.checked_sub(&root_d)?.checked_div(&two_a)?;
    Ok(if r1 == r2 { vec![r1] } else { vec![r1, r2] })
}

fn eval_surd_quad(
    q: &(QuadSurd, QuadSurd, QuadSurd),
    x: &QuadSurd,
) -> Result<QuadSurd, Unsupported> {
    let x2 = x.checked_mul(x)?;
    q.0.checked_mul(&x2)?
        .checked_add(&q.1.checked_mul(x)?)?
        .checked_add(&q.2)
}
