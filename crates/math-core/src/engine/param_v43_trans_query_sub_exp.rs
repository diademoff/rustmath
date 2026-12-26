//! Exponential and `log_b(x)` substitution model builders for Part B queries.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::exp_atom::{find_const_exp_atom, replace_exp_with_t};
use super::query::DomRange;
use super::query_sub::{TIv, TransModel, extract_poly_x_coeffs, map_opt};
use super::util::{as_exact_i64, as_exact_rat, diff_expr, exact_rat_log, rat_to_expr};

/// Builds a polynomial-in-`b^(slope*x + shift)` substitution model over `x_dom`.
pub(super) fn try_exp_sub_model(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    x_dom: &DomRange,
    param: &SymbolId,
) -> Option<TransModel> {
    if x_dom.pi_scaled || !x_dom.excl.is_empty() {
        return None;
    }
    let diff = diff_expr(lhs, rhs);
    let atom = find_const_exp_atom(&diff, x)?;
    let t_sym = SymbolId::new("__q_exp_t");
    let rw = replace_exp_with_t(&diff, x, &atom, &t_sym)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    let coeffs = extract_poly_x_coeffs(&rw, &t_sym, param, 4)?;
    let piece = map_exp_dom(&atom.base_expr, &atom.slope, &atom.shift, x_dom)?;
    Some(TransModel::PolySub {
        op,
        coeffs,
        pieces: vec![piece],
        inf_mult: false,
    })
}

fn map_exp_dom(base_e: &Expr, slope: &Rat, shift: &Rat, x_dom: &DomRange) -> Option<TIv> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    if x_dom.is_all_reals() {
        return Some(TIv {
            lo: Some((zero, false)),
            hi: None,
        });
    }
    let b_r = as_exact_rat(base_e)?;
    let eval_end = |e: &Option<(Rat, bool)>| -> Option<Option<(QuadSurd, bool)>> {
        match e {
            None => Some(None),
            Some((r, inc)) => {
                let exp = r.checked_mul(slope).ok()?.checked_add(shift).ok()?;
                let k = exp.is_integer().then(|| exp.numer().to_i64())??;
                let k32 = i32::try_from(k).ok()?;
                if k32.unsigned_abs() > 16 {
                    return None;
                }
                let val = b_r.checked_pow(k32).ok()?;
                Some(Some((QuadSurd::from_rat(&val), *inc)))
            }
        }
    };
    let (a, b) = (eval_end(&x_dom.lo)?, eval_end(&x_dom.hi)?);
    let inc_dir = (b_r > Rat::one()) ^ slope.is_negative();
    if inc_dir {
        Some(TIv {
            lo: a.or(Some((zero, false))),
            hi: b,
        })
    } else {
        Some(TIv {
            lo: b.or(Some((zero, false))),
            hi: a,
        })
    }
}

/// Builds a polynomial-in-`log_b(x)` substitution model over `x > 0` (`t in R`).
pub(super) fn try_log_x_sub_model(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    x_dom: &DomRange,
    param: &SymbolId,
) -> Option<TransModel> {
    if x_dom.pi_scaled || !x_dom.is_all_reals() {
        return None;
    }
    let diff = diff_expr(lhs, rhs);
    let base_e = find_log_atom(&diff, x)?;
    let t_sym = SymbolId::new("__q_log_t");
    let rw = replace_log_atom(&diff, x, &base_e, &t_sym)?;
    if rw.free_symbols().contains(x) {
        return None;
    }
    let coeffs = extract_poly_x_coeffs(&rw, &t_sym, param, 4)?;
    Some(TransModel::PolySub {
        op,
        coeffs,
        pieces: vec![TIv { lo: None, hi: None }],
        inf_mult: false,
    })
}

fn find_log_atom(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 && args[0] == Expr::Symbol(x.clone()) => {
            Some(Expr::constant(MathConst::E))
        }
        Expr::Func(FuncKind::Log10, args)
            if args.len() == 1 && args[0] == Expr::Symbol(x.clone()) =>
        {
            Some(Expr::int(10))
        }
        Expr::Func(FuncKind::Log, args)
            if args.len() == 2 && args[0] == Expr::Symbol(x.clone()) =>
        {
            let b = as_exact_rat(&args[1])?;
            (b.is_positive() && !b.is_one()).then(|| args[1].clone())
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|c| find_log_atom(c, x))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => find_log_atom(a, x).or_else(|| find_log_atom(b, x)),
        _ => None,
    }
}

fn replace_log_atom(expr: &Expr, x: &SymbolId, base_e: &Expr, t: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Ln, a)
            if a.len() == 1
                && a[0] == Expr::Symbol(x.clone())
                && matches!(base_e, Expr::Const(MathConst::E)) =>
        {
            Some(Expr::Symbol(t.clone()))
        }
        Expr::Func(FuncKind::Log10, a)
            if a.len() == 1
                && a[0] == Expr::Symbol(x.clone())
                && as_exact_i64(base_e) == Some(10) =>
        {
            Some(Expr::Symbol(t.clone()))
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && a[0] == Expr::Symbol(x.clone()) => {
            let k = exact_rat_log(&as_exact_rat(&a[1])?, &as_exact_rat(base_e)?)?;
            let inv = k.checked_recip().ok()?;
            Some(if inv.is_one() {
                Expr::Symbol(t.clone())
            } else {
                Expr::mul(vec![rat_to_expr(&inv), Expr::Symbol(t.clone())])
            })
        }
        _ => map_opt(expr, |c| replace_log_atom(c, x, base_e, t)),
    }
}
