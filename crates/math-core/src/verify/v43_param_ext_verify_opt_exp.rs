//! Independent verifier for Family D2 (exp): compact-interval exponential
//! optimization thresholds and shared exponential rewrite utilities.
#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_opt::v_verify_compact_poly;
use super::v43_param_ext_verify_util::{v_as_rat, v_rat_expr};

#[allow(clippy::too_many_arguments)]
pub(super) fn v_verify_compact_exp(
    ctx: &VerificationContext<'_>,
    step: &Step,
    is_min: bool,
    var: &SymbolId,
    param: &SymbolId,
    lo: &UniPoly,
    hi: &UniPoly,
    body: &Expr,
    op: RelOp,
    bound: &UniPoly,
) -> Option<Result<Confidence, VerifyFailure>> {
    if lo.degree().unwrap_or(0) > 0 || hi.degree().unwrap_or(0) > 0 {
        return None;
    }
    let (lr, hr) = (lo.coeff(0), hi.coeff(0));
    if !lr.is_integer() || !hr.is_integer() || lr > hr {
        return None;
    }
    let li = i32::try_from(lr.numer().to_i64()?).ok()?;
    let hi_i = i32::try_from(hr.numer().to_i64()?).ok()?;
    let t_sym = SymbolId::new("__vext_et");
    for base in [2_i64, 3, 5, 7] {
        for neg_dir in [false, true] {
            let Some(rw) = v_rewrite_exp_t(body, var, &t_sym, base, neg_dir) else {
                continue;
            };
            if rw.free_symbols().contains(var) {
                continue;
            }
            let b_r = Rat::from_i64(base);
            let (tl, th) = if neg_dir {
                (b_r.checked_pow(-hi_i).ok()?, b_r.checked_pow(-li).ok()?)
            } else {
                (b_r.checked_pow(li).ok()?, b_r.checked_pow(hi_i).ok()?)
            };
            if let Some(res) = v_verify_compact_poly(
                ctx,
                step,
                is_min,
                &t_sym,
                param,
                &UniPoly::constant(tl),
                &UniPoly::constant(th),
                &rw,
                op,
                bound,
            ) {
                return Some(res);
            }
        }
    }
    None
}

pub(super) fn v_rewrite_exp_t(
    expr: &Expr,
    var: &SymbolId,
    t_sym: &SymbolId,
    base: i64,
    neg_dir: bool,
) -> Option<Expr> {
    if !expr.free_symbols().contains(var) {
        return Some(expr.clone());
    }
    match expr {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| v_rewrite_exp_t(x, var, t_sym, base, neg_dir))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| v_rewrite_exp_t(x, var, t_sym, base, neg_dir))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => v_rewrite_exp_pow(b, e, var, t_sym, base, neg_dir),
        _ => None,
    }
}

fn v_rewrite_exp_pow(
    b: &Expr,
    e: &Expr,
    var: &SymbolId,
    t_sym: &SymbolId,
    base: i64,
    neg_dir: bool,
) -> Option<Expr> {
    let m = v_rat_log(&v_as_rat(b)?, base)?;
    let eu = UniPoly::from_expr(e, var).ok()??;
    if eu.degree() != Some(1) {
        return None;
    }
    let m_r = Rat::from_i64(m);
    let se = m_r.checked_mul(&eu.coeff(0)).ok()?;
    let te = m_r.checked_mul(&eu.coeff(1)).ok()?;
    if !se.is_integer() || !te.is_integer() {
        return None;
    }
    let si = i32::try_from(se.numer().to_i64()?).ok()?;
    let mut tp = te.numer().to_i64()?;
    if neg_dir {
        tp = -tp;
    }
    if !(0..=4).contains(&tp) {
        return None;
    }
    let sc = Rat::from_i64(base).checked_pow(si).ok()?;
    let tt = match tp {
        0 => Expr::int(1),
        1 => Expr::Symbol(t_sym.clone()),
        p => Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(p)),
    };
    Some(if sc.is_one() {
        tt
    } else {
        Expr::mul(vec![v_rat_expr(&sc), tt])
    })
}

pub(super) fn v_rat_log(val: &Rat, base: i64) -> Option<i64> {
    if !val.is_positive() || base <= 1 {
        return None;
    }
    let b = Rat::from_i64(base);
    let mut cur = Rat::one();
    for k in 0..=6_i64 {
        if *val == cur {
            return Some(k);
        }
        if k > 0 && val.checked_recip().ok()? == cur {
            return Some(-k);
        }
        cur = cur.checked_mul(&b).ok()?;
    }
    None
}
