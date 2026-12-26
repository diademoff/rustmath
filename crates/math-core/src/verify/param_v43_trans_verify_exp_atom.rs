//! Independent TCB exponential atom discovery and rewriting helpers.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_cert::VExpAtom;
use super::util::{as_rat_tcb, exact_rat_log_tcb, rat_expr_tcb};

pub(super) fn find_exp_atom_tcb(expr: &Expr, var: &SymbolId) -> Option<VExpAtom> {
    let mut found = Vec::new();
    collect_pows_tcb(expr, var, &mut found);
    let first = found.first()?;
    if matches!(first.0, Expr::Const(MathConst::E)) {
        return Some(VExpAtom {
            base_e: Expr::constant(MathConst::E),
            base_gt1: true,
            slope: first.1.clone(),
            shift: first.2.clone(),
        });
    }
    let mut min_b = as_rat_tcb(&first.0)?;
    for (be, _, _) in &found {
        let br = as_rat_tcb(be)?;
        let rt = br.checked_exact_sqrt().ok().flatten().unwrap_or(br);
        if rt < min_b && rt > Rat::one() {
            min_b = rt;
        } else if min_b > Rat::one() {
            min_b = min_b.checked_exact_sqrt().ok().flatten().unwrap_or(min_b);
        }
    }
    Some(VExpAtom {
        base_e: rat_expr_tcb(&min_b),
        base_gt1: min_b > Rat::one(),
        slope: Rat::one(),
        shift: Rat::zero(),
    })
}

fn collect_pows_tcb(expr: &Expr, var: &SymbolId, out: &mut Vec<(Expr, Rat, Rat)>) {
    if let Expr::Pow(b, e) = expr
        && e.free_symbols().contains(var)
        && let Ok(Some(u)) = UniPoly::from_expr(e, var)
        && u.degree() == Some(1)
        && (matches!(b.as_ref(), Expr::Const(MathConst::E))
            || as_rat_tcb(b).is_some_and(|r| r.is_positive() && !r.is_one()))
    {
        out.push((b.as_ref().clone(), u.coeff(1), u.coeff(0)));
        return;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|c| collect_pows_tcb(c, var, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_pows_tcb(a, var, out);
            collect_pows_tcb(b, var, out);
        }
        _ => {}
    }
}

pub(super) fn replace_exp_tcb(
    expr: &Expr,
    var: &SymbolId,
    atom: &VExpAtom,
    t: &SymbolId,
) -> Option<Expr> {
    if let Expr::Pow(b, e) = expr
        && e.free_symbols().contains(var)
    {
        let u = UniPoly::from_expr(e, var).ok()??;
        if u.degree() != Some(1) {
            return None;
        }
        let mb = if b.as_ref() == &atom.base_e {
            Rat::one()
        } else {
            exact_rat_log_tcb(&as_rat_tcb(b)?, &as_rat_tcb(&atom.base_e)?)?
        };
        let ratio = u
            .coeff(1)
            .checked_div(&atom.slope)
            .ok()?
            .checked_mul(&mb)
            .ok()?;
        let k = ratio.is_integer().then(|| ratio.numer().to_i64())??;
        if k.unsigned_abs() > 4 {
            return None;
        }
        let rem = u
            .coeff(0)
            .checked_sub(&atom.shift.checked_mul(&ratio.checked_div(&mb).ok()?).ok()?)
            .ok()?;
        let tp = if k == 1 {
            Expr::Symbol(t.clone())
        } else {
            Expr::pow(Expr::Symbol(t.clone()), Expr::int(k))
        };
        if rem.is_zero() {
            return Some(tp);
        }
        let ki = rem.is_integer().then(|| rem.numer().to_i64())??;
        let sc = as_rat_tcb(b)?.checked_pow(i32::try_from(ki).ok()?).ok()?;
        return Some(Expr::mul(vec![rat_expr_tcb(&sc), tp]));
    }
    map_tcb(expr, |c| replace_exp_tcb(c, var, atom, t))
}

pub(super) fn collect_abs_bases_tcb(expr: &Expr, var: &SymbolId, out: &mut Vec<Rat>) {
    if let Expr::Pow(b, e) = expr
        && matches!(
            e.as_ref(),
            Expr::Func(FuncKind::Abs, a) if a.len() == 1 && a[0] == Expr::Symbol(var.clone())
        )
        && let Some(r) = as_rat_tcb(b)
        && r > Rat::one()
    {
        out.push(r);
        return;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|c| collect_abs_bases_tcb(c, var, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_abs_bases_tcb(a, var, out);
            collect_abs_bases_tcb(b, var, out);
        }
        _ => {}
    }
}

pub(super) fn replace_abs_tcb(
    expr: &Expr,
    var: &SymbolId,
    base: &Rat,
    t: &SymbolId,
) -> Option<Expr> {
    if let Expr::Pow(b, e) = expr
        && matches!(
            e.as_ref(),
            Expr::Func(FuncKind::Abs, a) if a.len() == 1 && a[0] == Expr::Symbol(var.clone())
        )
    {
        let k_rat = exact_rat_log_tcb(&as_rat_tcb(b)?, base)?;
        let k = k_rat.is_integer().then(|| k_rat.numer().to_i64())??;
        return Some(if k == 1 {
            Expr::Symbol(t.clone())
        } else {
            Expr::pow(Expr::Symbol(t.clone()), Expr::int(k))
        });
    }
    map_tcb(expr, |c| replace_abs_tcb(c, var, base, t))
}

fn map_tcb(expr: &Expr, mut f: impl FnMut(&Expr) -> Option<Expr>) -> Option<Expr> {
    match expr {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(f(a)?, f(b)?)),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        _ => Some(expr.clone()),
    }
}
