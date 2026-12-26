//! Independent TCB extractors for fixed-base linear log and linear-in-`log_b(x)` models.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::log_cert::VLogModel;
use super::util::{
    as_i64_tcb, as_rat_tcb, diff_expr_tcb, exact_rat_log_tcb, flip_op, mp_to_const_uni_tcb,
    mp_to_uni_tcb, rat_expr_tcb,
};

pub(super) fn extract_fixed_lin_log(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VLogModel> {
    let (eff_op, log_e, c_val) = match (as_rat_tcb(rhs), as_rat_tcb(lhs)) {
        (Some(c), _) => (op, lhs, c),
        (_, Some(c)) => (flip_op(op), rhs, c),
        _ => return None,
    };
    let (arg, base_r) = match log_e {
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => (&a[0], Rat::from_i64(10)),
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            let b = as_rat_tcb(&a[1])?;
            if !b.is_positive() || b.is_one() {
                return None;
            }
            (&a[0], b)
        }
        _ => return None,
    };
    let ki = c_val.is_integer().then(|| c_val.numer().to_i64())??;
    let rhs_lift = base_r.checked_pow(i32::try_from(ki).ok()?).ok()?;
    let mp = MultiPoly::from_expr(arg).ok()??;
    if mp.degree_in(var) > 1 {
        return None;
    }
    let cs = mp.coeffs_in(var);
    let to_u = |d: u32| -> Option<UniPoly> {
        let p = cs.get(&d).cloned().unwrap_or_else(MultiPoly::zero);
        match param {
            Some(sym) => mp_to_uni_tcb(&p, sym),
            None => mp_to_const_uni_tcb(&p),
        }
    };
    Some(VLogModel::FixedLin {
        op: eff_op,
        base_gt1: base_r > Rat::one(),
        rhs_lift,
        a: to_u(1)?,
        b: to_u(0)?,
    })
}

pub(super) fn extract_poly_log_x(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VLogModel> {
    let diff = diff_expr_tcb(lhs, rhs);
    let (base_e, base_gt1) = find_log_x_base_tcb(&diff, var)?;
    let t = SymbolId::new("__vlt");
    let rw = replace_log_x_tcb(&diff, var, &base_e, &t)?;
    if rw.free_symbols().contains(var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&rw).ok()??;
    if mp.degree_in(&t) > 1 {
        return None;
    }
    let cs = mp.coeffs_in(&t);
    let to_u = |d: u32| -> Option<UniPoly> {
        let p = cs.get(&d).cloned().unwrap_or_else(MultiPoly::zero);
        match param {
            Some(sym) => mp_to_uni_tcb(&p, sym),
            None => mp_to_const_uni_tcb(&p),
        }
    };
    Some(VLogModel::PolyLogX {
        op,
        base_e,
        base_gt1,
        a: to_u(1)?,
        b: to_u(0)?,
    })
}

fn find_log_x_base_tcb(expr: &Expr, var: &SymbolId) -> Option<(Expr, bool)> {
    match expr {
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 && a[0] == Expr::Symbol(var.clone()) => {
            Some((Expr::constant(MathConst::E), true))
        }
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 && a[0] == Expr::Symbol(var.clone()) => {
            Some((Expr::int(10), true))
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && a[0] == Expr::Symbol(var.clone()) => {
            let b = as_rat_tcb(&a[1])?;
            (b.is_positive() && !b.is_one()).then(|| (a[1].clone(), b > Rat::one()))
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|c| find_log_x_base_tcb(c, var))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            find_log_x_base_tcb(a, var).or_else(|| find_log_x_base_tcb(b, var))
        }
        _ => None,
    }
}

fn replace_log_x_tcb(expr: &Expr, var: &SymbolId, base_e: &Expr, t: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Ln, a)
            if a.len() == 1
                && a[0] == Expr::Symbol(var.clone())
                && matches!(base_e, Expr::Const(MathConst::E)) =>
        {
            Some(Expr::Symbol(t.clone()))
        }
        Expr::Func(FuncKind::Log10, a)
            if a.len() == 1
                && a[0] == Expr::Symbol(var.clone())
                && as_i64_tcb(base_e) == Some(10) =>
        {
            Some(Expr::Symbol(t.clone()))
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && a[0] == Expr::Symbol(var.clone()) => {
            let k = exact_rat_log_tcb(&as_rat_tcb(&a[1])?, &as_rat_tcb(base_e)?)?;
            let inv = k.checked_recip().ok()?;
            Some(if inv.is_one() {
                Expr::Symbol(t.clone())
            } else {
                Expr::mul(vec![rat_expr_tcb(&inv), Expr::Symbol(t.clone())])
            })
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| replace_log_x_tcb(c, var, base_e, t))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| replace_log_x_tcb(c, var, base_e, t))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(
            replace_log_x_tcb(a, var, base_e, t)?,
            replace_log_x_tcb(b, var, base_e, t)?,
        )),
        _ => Some(expr.clone()),
    }
}
