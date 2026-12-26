//! Independent TCB verifiers for finite AP intersection and quadratic integer range `sum_cond`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::super::exact_eval::constant_expr_value;
use super::parse::{const_i64, const_rat, flatten_rel, floor_rat_i64};
use super::sum::{linear_int_coeffs, sum_range_exact, update_var_range};

pub(super) fn verify_sum_ap_intersection(cond: &Expr, var: &SymbolId) -> Option<Int> {
    let (s1, s2) = match_set_in_inter(cond, var)?;
    let vals1 = eval_finite_ap_set(s1)?;
    let vals2 = eval_finite_ap_set(s2)?;
    let mut total = Int::zero();
    for v in vals1.intersection(&vals2) {
        total = total.checked_add(&Int::from_i64(*v)).ok()?;
    }
    Some(total)
}

fn eval_finite_ap_set(expr: &Expr) -> Option<BTreeSet<i64>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if name.as_str() != "set_builder" || args.len() != 2 {
        return None;
    }
    let syms = args[0].free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let k_var = syms.into_iter().next()?;
    let (a, b) = linear_int_coeffs(&args[0], &k_var)?;
    let mut flat = Vec::new();
    if !flatten_rel(&args[1], &mut flat) {
        return None;
    }
    let (mut lo, mut hi) = (None, None);
    for rel in flat {
        update_var_range(&rel, &k_var, &mut lo, &mut hi)?;
    }
    let (l, h) = (lo?, hi?);
    if l > h || h - l > 10_000 {
        return None;
    }
    let mut set = BTreeSet::new();
    for k in l..=h {
        set.insert(a.checked_mul(k)?.checked_add(b)?);
    }
    Some(set)
}

pub(super) fn verify_sum_quad_int_range(cond: &Expr, var: &SymbolId) -> Option<Int> {
    let (s1, s2) = match_set_in_inter(cond, var)?;
    let builder = if is_set_z(s1) {
        s2
    } else if is_set_z(s2) {
        s1
    } else {
        return None;
    };
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = builder
    else {
        return None;
    };
    if name.as_str() != "set_builder" || args.len() != 2 {
        return None;
    }
    let (x_var, x_lo, x_hi) = parse_interval_cc_in(&args[1])?;
    let (qa, qb, qc) = parse_surd_quad(&args[0], &x_var)?;
    let mut cands = vec![
        eval_surd_quad(&qa, &qb, &qc, &QuadSurd::from_rat(&x_lo))?,
        eval_surd_quad(&qa, &qb, &qc, &QuadSurd::from_rat(&x_hi))?,
    ];
    if !qa.is_zero() {
        let two_a = qa
            .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
            .ok()?;
        let vx = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&qb)
            .ok()?
            .checked_div(&two_a)
            .ok()?;
        if vx.cmp_real(&QuadSurd::from_rat(&x_lo)).ok()? != Ordering::Less
            && vx.cmp_real(&QuadSurd::from_rat(&x_hi)).ok()? != Ordering::Greater
        {
            cands.push(eval_surd_quad(&qa, &qb, &qc, &vx)?);
        }
    }
    let (mut min_v, mut max_v) = (cands[0].clone(), cands[0].clone());
    for v in &cands[1..] {
        if v.cmp_real(&min_v).ok()? == Ordering::Less {
            min_v = v.clone();
        }
        if v.cmp_real(&max_v).ok()? == Ordering::Greater {
            max_v = v.clone();
        }
    }
    sum_range_exact(ceil_surd_i64(&min_v)?, floor_surd_i64(&max_v)?, 1)
}

fn match_set_in_inter<'a>(cond: &'a Expr, var: &SymbolId) -> Option<(&'a Expr, &'a Expr)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = cond
    else {
        return None;
    };
    if name.as_str() != "set_in"
        || args.len() != 2
        || !matches!(&args[0], Expr::Symbol(s) if s == var)
    {
        return None;
    }
    let Expr::FuncCall {
        name: iname,
        order: 0,
        args: iargs,
    } = &args[1]
    else {
        return None;
    };
    (iname.as_str() == "set_inter" && iargs.len() == 2).then_some((&iargs[0], &iargs[1]))
}

fn is_set_z(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::FuncCall { name, order: 0, args } if name.as_str() == "set_Z" && args.len() == 1
    )
}

fn parse_interval_cc_in(expr: &Expr) -> Option<(SymbolId, Rat, Rat)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if name.as_str() != "set_in" || args.len() != 2 {
        return None;
    }
    let Expr::Symbol(var) = &args[0] else {
        return None;
    };
    let Expr::FuncCall {
        name: iv,
        order: 0,
        args: iv_args,
    } = &args[1]
    else {
        return None;
    };
    if iv.as_str() != "interval_cc" || iv_args.len() != 2 {
        return None;
    }
    let lo = const_rat(&iv_args[0])?;
    let hi = const_rat(&iv_args[1])?;
    (lo <= hi).then_some((var.clone(), lo, hi))
}

fn parse_surd_quad(expr: &Expr, x: &SymbolId) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let mut c = [zero.clone(), zero.clone(), zero];
    accum_surd_quad(expr, &QuadSurd::from_rat(&Rat::one()), x, &mut c)?;
    Some((c[2].clone(), c[1].clone(), c[0].clone()))
}

fn accum_surd_quad(
    expr: &Expr,
    scale: &QuadSurd,
    x: &SymbolId,
    c: &mut [QuadSurd; 3],
) -> Option<()> {
    match expr {
        Expr::Add(xs) => {
            for item in xs {
                accum_surd_quad(item, scale, x, c)?;
            }
            Some(())
        }
        Expr::Mul(xs) => {
            let (mut fac, mut deg) = (scale.clone(), 0usize);
            for item in xs {
                if let Some(v) = constant_expr_value(item) {
                    fac = fac.checked_mul(&v).ok()?;
                } else if matches!(item, Expr::Symbol(s) if s == x) {
                    deg += 1;
                } else if let Expr::Pow(b, e) = item
                    && matches!(b.as_ref(), Expr::Symbol(s) if s == x)
                    && let Some(p) = const_i64(e)
                    && (0..=2).contains(&p)
                {
                    deg += usize::try_from(p).ok()?;
                } else {
                    return None;
                }
            }
            if deg > 2 {
                return None;
            }
            c[deg] = c[deg].checked_add(&fac).ok()?;
            Some(())
        }
        Expr::Symbol(s) if s == x => {
            c[1] = c[1].checked_add(scale).ok()?;
            Some(())
        }
        Expr::Pow(b, e) if matches!(b.as_ref(), Expr::Symbol(s) if s == x) => {
            let p = usize::try_from(const_i64(e)?).ok()?;
            if p > 2 {
                return None;
            }
            c[p] = c[p].checked_add(scale).ok()?;
            Some(())
        }
        other => {
            let v = constant_expr_value(other)?;
            c[0] = c[0].checked_add(&scale.checked_mul(&v).ok()?).ok()?;
            Some(())
        }
    }
}

fn eval_surd_quad(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd, x: &QuadSurd) -> Option<QuadSurd> {
    a.checked_mul(x)
        .ok()?
        .checked_mul(x)
        .ok()?
        .checked_add(&b.checked_mul(x).ok()?)
        .ok()?
        .checked_add(c)
        .ok()
}

fn floor_surd_i64(v: &QuadSurd) -> Option<i64> {
    let base = floor_rat_i64(v.a())?;
    let mut lo = base.checked_sub(1_000_000)?;
    let mut hi = base.checked_add(1_000_000)?;
    while lo < hi {
        let mid = lo + (hi - lo + 1) / 2;
        let ms = QuadSurd::from_rat(&Rat::from_i64(mid));
        if v.cmp_real(&ms).ok()? != Ordering::Less {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    Some(lo)
}

fn ceil_surd_i64(v: &QuadSurd) -> Option<i64> {
    let fl = floor_surd_i64(v)?;
    if v.cmp_real(&QuadSurd::from_rat(&Rat::from_i64(fl))).ok()? == Ordering::Equal {
        Some(fl)
    } else {
        fl.checked_add(1)
    }
}
