//! Shared rational-function and domain-guard helpers for `ineq_varbase`.

#![forbid(unsafe_code)]

use crate::ast::{Constraint, Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::super::ineq_log_sum_parse::push_unique;

pub(in super::super) fn log_pair(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], &args[1])),
        _ => None,
    }
}

pub(in super::super) fn log_const_base(expr: &Expr) -> Option<(&Expr, Rat)> {
    match expr {
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Rat::from_i64(10))),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 && args[1].free_symbols().is_empty() => {
            let b = const_rat(&args[1])?;
            (b.is_positive() && !b.is_one()).then_some((&args[0], b))
        }
        _ => None,
    }
}

pub(in super::super) fn const_rat(expr: &Expr) -> Option<Rat> {
    match canon(expr).ok()? {
        Expr::Int(v) => Some(Rat::from_int(v)),
        Expr::Rat(r) => Some(r),
        _ => None,
    }
}

pub(super) fn const_int_i32(expr: &Expr) -> Option<i32> {
    let r = const_rat(expr)?;
    r.is_integer()
        .then(|| i32::try_from(r.numer().to_i64()?).ok())
        .flatten()
}

pub(in super::super) fn poly_pow(base: &UniPoly, exp: u32) -> Result<UniPoly, Unsupported> {
    let mut acc = UniPoly::one();
    for _ in 0..exp {
        acc = acc.checked_mul(base)?;
    }
    Ok(acc)
}

pub(in super::super) fn rat_parts(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<(UniPoly, UniPoly)>, Unsupported> {
    let Some(rf) = extract_rational(expr, var)? else {
        return Ok(None);
    };
    Ok(Some((rf.numer, rf.denom)))
}

pub(in super::super) fn push_rat_pos(
    num: &UniPoly,
    den: &UniPoly,
    raw: &Expr,
    var: &SymbolId,
    pos_clauses: &mut Vec<Vec<UniPoly>>,
    neq_polys: &mut Vec<UniPoly>,
    guards: &mut Vec<Constraint>,
) {
    push_unique(guards, Constraint::positive(raw.clone()));
    if den.degree().unwrap_or(0) > 0 {
        pos_clauses.push(vec![num.clone(), den.clone()]);
        neq_polys.push(den.clone());
        push_unique(guards, Constraint::non_zero(den.to_expr(var)));
    } else if den.leading_coeff().is_some_and(|c| c.is_negative()) {
        pos_clauses.push(vec![num.clone(), den.clone()]);
    } else {
        pos_clauses.push(vec![num.clone()]);
    }
}

pub(in super::super) fn push_base_guards(
    bn: &UniPoly,
    bd: &UniPoly,
    raw_base: &Expr,
    var: &SymbolId,
    pos_clauses: &mut Vec<Vec<UniPoly>>,
    neq_polys: &mut Vec<UniPoly>,
    guards: &mut Vec<Constraint>,
) -> Result<UniPoly, Unsupported> {
    push_rat_pos(bn, bd, raw_base, var, pos_clauses, neq_polys, guards);
    let b_m1 = bn.checked_sub(bd)?;
    neq_polys.push(b_m1.clone());
    let neq_expr = if bd.degree().unwrap_or(0) == 0 && bd.leading_coeff() == Some(&Rat::one()) {
        b_m1.to_expr(var)
    } else {
        Expr::add(vec![raw_base.clone(), Expr::int(-1)])
    };
    push_unique(guards, Constraint::non_zero(neq_expr));
    Ok(b_m1)
}

fn try_even_pow_minus_one(
    arg_e: &Expr,
    var: &SymbolId,
) -> Result<Option<Vec<UniPoly>>, Unsupported> {
    let Expr::Pow(inner, exp) = arg_e else {
        return Ok(None);
    };
    let Some(k) = const_int_i32(exp) else {
        return Ok(None);
    };
    if k != 2 && k != 4 {
        return Ok(None);
    }
    let Some((un, ud)) = rat_parts(inner, var)? else {
        return Ok(None);
    };
    if un.degree().unwrap_or(0) > 2 || ud.degree().unwrap_or(0) > 1 {
        return Ok(None);
    }
    let f_sub = un.checked_sub(&ud)?;
    let f_add = un.checked_add(&ud)?;
    Ok(Some(vec![f_sub, f_add]))
}

pub(super) fn log_const_factors(
    arg_e: &Expr,
    bn: &UniPoly,
    bd: &UniPoly,
    an: &UniPoly,
    ad: &UniPoly,
    c: i32,
    var: &SymbolId,
) -> Result<Vec<UniPoly>, Unsupported> {
    if c == 0 {
        if let Some(split) = try_even_pow_minus_one(arg_e, var)? {
            return Ok(split);
        }
        return Ok(vec![an.checked_sub(ad)?, ad.clone()]);
    }
    let cu = c.unsigned_abs();
    let (lhs_p, rhs_p, odd_f) = if c > 0 {
        (poly_pow(bd, cu)?, poly_pow(bn, cu)?, bd)
    } else {
        (poly_pow(bn, cu)?, poly_pow(bd, cu)?, bn)
    };
    let diff = an
        .checked_mul(&lhs_p)?
        .checked_sub(&ad.checked_mul(&rhs_p)?)?;
    let mut out = vec![diff, ad.clone()];
    if cu % 2 == 1 {
        out.push(odd_f.clone());
    }
    Ok(out)
}
