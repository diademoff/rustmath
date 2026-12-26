//! Independent TCB trigonometric and exponential polynomial rewrites.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::num::{v_const_rat, v_rat_to_expr};

pub(super) fn v_rewrite_trig_poly(
    expr: &Expr,
    x: &SymbolId,
    t: &SymbolId,
    use_cos: bool,
) -> Option<Expr> {
    let t_e = Expr::Symbol(t.clone());
    match expr {
        Expr::Symbol(s) if s == x => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|i| v_rewrite_trig_poly(i, x, t, use_cos))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|i| v_rewrite_trig_poly(i, x, t, use_cos))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => {
            if v_const_rat(e) == Some(Rat::from_i64(2))
                && let Expr::Func(fk, a) = b.as_ref()
                && a.len() == 1
                && a[0] == Expr::Symbol(x.clone())
                && ((*fk == FuncKind::Sin && use_cos) || (*fk == FuncKind::Cos && !use_cos))
            {
                return Some(Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-1), Expr::pow(t_e, Expr::int(2))]),
                ]));
            }
            Some(Expr::pow(
                v_rewrite_trig_poly(b, x, t, use_cos)?,
                v_rewrite_trig_poly(e, x, t, use_cos)?,
            ))
        }
        Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 => Some(Expr::func(
            FuncKind::Abs,
            vec![v_rewrite_trig_poly(&xs[0], x, t, use_cos)?],
        )),
        Expr::Func(kind, args) if args.len() == 1 => {
            v_rewrite_trig_fn(*kind, &args[0], x, &t_e, use_cos)
        }
        other if !other.free_symbols().contains(x) => Some(other.clone()),
        _ => None,
    }
}

fn v_rewrite_trig_fn(
    kind: FuncKind,
    arg: &Expr,
    x: &SymbolId,
    t_e: &Expr,
    use_cos: bool,
) -> Option<Expr> {
    let u = UniPoly::from_expr(arg, x).ok()??;
    if u.degree() != Some(1) || !u.coeff(0).is_zero() {
        return None;
    }
    let k = u.coeff(1);
    if k == Rat::one() {
        return match (kind, use_cos) {
            (FuncKind::Cos, true) | (FuncKind::Sin, false) => Some(t_e.clone()),
            _ => None,
        };
    }
    if k == Rat::from_i64(2) && kind == FuncKind::Cos {
        return Some(if use_cos {
            Expr::add(vec![
                Expr::mul(vec![Expr::int(2), Expr::pow(t_e.clone(), Expr::int(2))]),
                Expr::int(-1),
            ])
        } else {
            Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-2), Expr::pow(t_e.clone(), Expr::int(2))]),
            ])
        });
    }
    if k == Rat::from_i64(3) && kind == FuncKind::Sin && !use_cos {
        return Some(Expr::add(vec![
            Expr::mul(vec![Expr::int(3), t_e.clone()]),
            Expr::mul(vec![Expr::int(-4), Expr::pow(t_e.clone(), Expr::int(3))]),
        ]));
    }
    None
}

pub(super) fn v_rewrite_exp_poly(
    expr: &Expr,
    x: &SymbolId,
    t: &SymbolId,
    base_val: Option<i64>,
    strip_ln: bool,
) -> Option<Expr> {
    match expr {
        Expr::Symbol(s) if s == x => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|i| v_rewrite_exp_poly(i, x, t, base_val, strip_ln))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|i| v_rewrite_exp_poly(i, x, t, base_val, strip_ln))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) if e.free_symbols().contains(x) => v_rewrite_exp_pow(b, e, x, t, base_val),
        Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 => Some(Expr::func(
            FuncKind::Abs,
            vec![v_rewrite_exp_poly(&xs[0], x, t, base_val, strip_ln)?],
        )),
        Expr::Func(FuncKind::Ln, args) if strip_ln && args.len() == 1 => Some(v_rat_to_expr(
            &Rat::from_i64(v_log_base_int(&v_const_rat(&args[0])?, base_val?)?),
        )),
        other if !other.free_symbols().contains(x) => Some(other.clone()),
        _ => None,
    }
}

fn v_rewrite_exp_pow(
    base: &Expr,
    exp: &Expr,
    x: &SymbolId,
    t: &SymbolId,
    base_val: Option<i64>,
) -> Option<Expr> {
    let scale = match base_val {
        None => matches!(base, Expr::Const(MathConst::E)).then_some(1i64)?,
        Some(b_int) => v_log_base_int(&v_const_rat(base)?, b_int)?,
    };
    let u = UniPoly::from_expr(exp, x).ok()??;
    if u.degree() != Some(1) {
        return None;
    }
    let k = u.coeff(1).checked_mul(&Rat::from_i64(scale)).ok()?;
    let c = u.coeff(0).checked_mul(&Rat::from_i64(scale)).ok()?;
    if !k.is_integer() {
        return None;
    }
    let t_pow = Expr::pow(Expr::Symbol(t.clone()), Expr::int(k.numer().to_i64()?));
    if c.is_zero() {
        return Some(t_pow);
    }
    let b_int = base_val?;
    if !c.is_integer() {
        return None;
    }
    let factor = Rat::from_i64(b_int)
        .checked_pow(i32::try_from(c.numer().to_i64()?).ok()?)
        .ok()?;
    Some(Expr::mul(vec![v_rat_to_expr(&factor), t_pow]))
}

pub(super) fn v_log_base_int(val: &Rat, base: i64) -> Option<i64> {
    if base <= 1 || !val.is_positive() {
        return None;
    }
    let (b, mut p) = (Rat::from_i64(base), Rat::one());
    for k in 0..=8i64 {
        if &p == val {
            return Some(k);
        }
        p = p.checked_mul(&b).ok()?;
    }
    let mut inv = Rat::one();
    for k in 1..=8i64 {
        inv = inv.checked_div(&b).ok()?;
        if &inv == val {
            return Some(-k);
        }
    }
    None
}
