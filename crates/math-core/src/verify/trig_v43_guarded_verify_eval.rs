//! Exact, interval, and numeric point/guard evaluation for guarded
//! trigonometric equation verification.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, SymbolId};

const NUM_TOL: f64 = 1e-8;

/// Evaluates whether a real-domain constraint holds at `var = pt`.
/// Returns `(holds, exact)`.
pub(super) fn eval_guard_at(g: &Constraint, var: &SymbolId, pt: &Expr) -> Option<(bool, bool)> {
    let e = match g {
        Constraint::NonZero(e)
        | Constraint::NonNegative(e)
        | Constraint::Positive(e)
        | Constraint::Negative(e)
        | Constraint::Zero(e) => e,
    };
    let f = fold_const(&super::super::domain_check::substitute_expr(e, var, pt), 0);
    let (ord, ex) = if let Some(v) = super::super::exact_eval::constant_expr_value(&f)
        && let Ok(o) = v.sign_real()
    {
        (o, true)
    } else if super::super::trans_const_eq_holds(&f, &Expr::int(0))
        || super::super::multisurd::constant_radical_equal(&f, &Expr::int(0))
        || super::super::trig_equiv::equivalent(&f, &Expr::int(0))
    {
        (Ordering::Equal, true)
    } else if let Some(o) = super::super::log_eq_reduce_verify::exact_log_sum_sign(&f) {
        (o, true)
    } else if super::super::rat_interval::is_interval_positive(&f) {
        (Ordering::Greater, true)
    } else if super::super::rat_interval::is_interval_negative(&f) {
        (Ordering::Less, true)
    } else {
        let x = super::super::numeric_eval::numeric_value(pt)?;
        let val = super::super::numeric_eval::eval_at(e, var, x)?;
        if val.abs() <= NUM_TOL {
            (Ordering::Equal, false)
        } else if val > 1e-10 {
            (Ordering::Greater, false)
        } else if val < -1e-10 {
            (Ordering::Less, false)
        } else {
            return None;
        }
    };
    let ok = match g {
        Constraint::NonZero(_) => ord != Ordering::Equal,
        Constraint::NonNegative(_) => ord != Ordering::Less,
        Constraint::Positive(_) => ord == Ordering::Greater,
        Constraint::Negative(_) => ord == Ordering::Less,
        Constraint::Zero(_) => ord == Ordering::Equal,
    };
    Some((ok, ex))
}

/// Evaluates whether `l == r` holds at `var = pt`. Returns `(holds, exact)`.
pub(super) fn eval_eq_at(
    l: &Expr,
    r: &Expr,
    var: &SymbolId,
    pt: &Expr,
    dom: &Domain,
) -> Option<(bool, bool)> {
    let fl = fold_const(&super::super::domain_check::substitute_expr(l, var, pt), 0);
    let fr = fold_const(&super::super::domain_check::substitute_expr(r, var, pt), 0);
    let diff = Expr::add(vec![fl.clone(), Expr::mul(vec![Expr::int(-1), fr.clone()])]);
    if super::super::trans_const_eq_holds(&fl, &fr)
        || super::super::multisurd::constant_radical_equal(&fl, &fr)
        || super::super::log_normal::identity_under(&fl, &fr, dom)
        || super::super::trig_equiv::equivalent(&fl, &fr)
        || super::super::trig_equiv_radicals::equivalent_with_radicals(&fl, &fr, dom, BaseSet::Real)
    {
        return Some((true, true));
    }
    if super::super::exact_eval::constant_expr_value(&diff).is_some_and(|v| !v.is_zero())
        || super::super::rat_interval::is_interval_nonzero(&diff)
        || matches!(
            super::super::log_eq_reduce_verify::exact_log_sum_sign(&diff),
            Some(Ordering::Less | Ordering::Greater)
        )
    {
        return Some((false, true));
    }
    let lv = super::super::numeric_eval::numeric_value(&fl).or_else(|| {
        let x = super::super::numeric_eval::numeric_value(pt)?;
        super::super::numeric_eval::eval_at(l, var, x)
    })?;
    let rv = super::super::numeric_eval::numeric_value(&fr).or_else(|| {
        let x = super::super::numeric_eval::numeric_value(pt)?;
        super::super::numeric_eval::eval_at(r, var, x)
    })?;
    let d = (lv - rv).abs();
    if d <= NUM_TOL {
        Some((true, false))
    } else if d > 1e-5 {
        Some((false, false))
    } else {
        None
    }
}

fn fold_const(e: &Expr, depth: usize) -> Expr {
    if depth > 40 {
        return e.clone();
    }
    let n = depth + 1;
    let built = match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| fold_const(x, n)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| fold_const(x, n)).collect()),
        Expr::Pow(b, p) => Expr::pow(fold_const(b, n), fold_const(p, n)),
        Expr::Func(k, a) => {
            let fa: Vec<Expr> = a.iter().map(|x| fold_const(x, n)).collect();
            fold_func(*k, &fa, n).unwrap_or_else(|| Expr::func(*k, fa))
        }
        o => o.clone(),
    };
    super::super::exact_eval::constant_expr_value(&built).map_or(built, |v| v.to_expr())
}

fn fold_func(k: FuncKind, a: &[Expr], depth: usize) -> Option<Expr> {
    use FuncKind::{Abs, Cos, Cot, Csc, Log, Sec, Sin, Tan};
    match (k, a) {
        (Sin | Cos | Tan | Cot | Sec | Csc, [arg]) => {
            super::super::trig_equiv_angles::special_value(k, arg)
                .or_else(|| super::super::trig_equiv_inv::exact_inv_composition(k, arg))
                .or_else(|| {
                    if matches!(k, Sin | Cos) {
                        return super::super::trig_equiv_inv_ext::shifted_trig_expr(k, arg)
                            .map(|ex| fold_const(&ex, depth));
                    }
                    let (s, c) = (fold_func(Sin, a, depth)?, fold_func(Cos, a, depth)?);
                    Some(match k {
                        Tan => Expr::mul(vec![s, Expr::pow(c, Expr::int(-1))]),
                        Cot => Expr::mul(vec![c, Expr::pow(s, Expr::int(-1))]),
                        Sec => Expr::pow(c, Expr::int(-1)),
                        _ => Expr::pow(s, Expr::int(-1)),
                    })
                })
        }
        (FuncKind::Sqrt, [arg]) => {
            if let Some(v) = super::super::exact_eval::constant_expr_value(arg) {
                if v.is_zero() {
                    return Some(Expr::int(0));
                }
                if v.b().is_zero()
                    && v.a().is_positive()
                    && let Some(r) = super::super::exact_nth_root_rat(v.a(), 2)
                {
                    return Some(super::super::exp_subst_eval::rat_expr(&r));
                }
            }
            None
        }
        (Abs, [arg]) => {
            if let Some(v) = super::super::exact_eval::constant_expr_value(arg) {
                return Some(if v.sign_real().ok()? == Ordering::Less {
                    Expr::mul(vec![Expr::int(-1), v.to_expr()])
                } else {
                    v.to_expr()
                });
            }
            if super::super::rat_interval::is_interval_positive(arg) {
                Some(arg.clone())
            } else if super::super::rat_interval::is_interval_negative(arg) {
                Some(Expr::mul(vec![Expr::int(-1), arg.clone()]))
            } else {
                None
            }
        }
        (Log, [arg, base])
            if super::super::eval::eval_diff_is_zero(arg, &Expr::int(1))
                && (super::super::rat_interval::is_interval_positive(base)
                    || super::super::exact_eval::constant_expr_value(base)
                        .and_then(|v| v.sign_real().ok())
                        == Some(Ordering::Greater)) =>
        {
            Some(Expr::int(0))
        }
        _ => None,
    }
}
