//! Factored polynomial, split-quadratic, and rational AST extractor for Part B.
#![forbid(unsafe_code)]

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;

use super::cases::{FactoredParam, LinFactor};
use super::subst::{const_i64, flip_op};

pub(super) fn extract_factored(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
) -> Option<FactoredParam> {
    if rhs == &Expr::int(0)
        && let Some(fp) = extract_syntactic_product(op, lhs, var)
    {
        return Some(fp);
    }
    if lhs == &Expr::int(0)
        && let Some(fp) = extract_syntactic_product(flip_op(op), rhs, var)
    {
        return Some(fp);
    }
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let (num, den) = extract_multivar_rational(&diff).ok()??;
    let mut fp = FactoredParam {
        op,
        var: var.clone(),
        lead_scale: Rat::one(),
        lead_factors: Vec::new(),
        factors: Vec::new(),
    };
    decompose_poly(&num, 1, var, &mut fp)?;
    if den != MultiPoly::one() {
        decompose_poly(&den, -1, var, &mut fp)?;
    }
    Some(fp)
}

fn extract_syntactic_product(op: RelOp, expr: &Expr, var: &SymbolId) -> Option<FactoredParam> {
    let mut fp = FactoredParam {
        op,
        var: var.clone(),
        lead_scale: Rat::one(),
        lead_factors: Vec::new(),
        factors: Vec::new(),
    };
    walk_product(expr, 1, var, &mut fp)?;
    Some(fp)
}

fn walk_product(expr: &Expr, mult: i32, var: &SymbolId, fp: &mut FactoredParam) -> Option<()> {
    match expr {
        Expr::Mul(items) => {
            for it in items {
                walk_product(it, mult, var, fp)?;
            }
            Some(())
        }
        Expr::Pow(base, exp) => {
            let k = const_i64(exp).and_then(|v| i32::try_from(v).ok())?;
            if k == 0 || k.unsigned_abs() > 8 {
                return None;
            }
            walk_product(base, mult.checked_mul(k)?, var, fp)
        }
        other => {
            let mp = MultiPoly::from_expr(other).ok()??;
            decompose_poly(&mp, mult, var, fp)
        }
    }
}

fn decompose_poly(mp: &MultiPoly, mult: i32, var: &SymbolId, fp: &mut FactoredParam) -> Option<()> {
    if mp.is_zero() {
        return None;
    }
    if let Some(c) = mp.as_constant() {
        let p = c.checked_pow(mult).ok()?;
        fp.lead_scale = fp.lead_scale.checked_mul(&p).ok()?;
        return Some(());
    }
    match mp.degree_in(var) {
        0 => {
            fp.lead_factors.push((mp.clone(), mult));
            Some(())
        }
        1 => {
            let c = mp.coeffs_in(var);
            let c1 = c.get(&1)?.clone();
            let c0 = c.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
            fp.factors.push(LinFactor { c1, c0, mult });
            Some(())
        }
        2 => split_quadratic_factor(mp, mult, var, fp),
        _ => None,
    }
}

fn split_quadratic_factor(
    mp: &MultiPoly,
    mult: i32,
    var: &SymbolId,
    fp: &mut FactoredParam,
) -> Option<()> {
    let c = mp.coeffs_in(var);
    let a = c.get(&2)?.clone();
    let b = c.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let c0 = c.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &a.checked_mul(&c0)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let (q_sq, scale) = super::super::parametric_guards::perfect_square_poly(&disc)?;
    if !scale.is_positive() {
        return None;
    }
    let s_rt = scale.checked_exact_sqrt().ok()??;
    let q = q_sq.checked_scale(&s_rt).ok()?;
    let two_a = a.checked_scale(&Rat::from_i64(2)).ok()?;
    let f1_c0 = b.checked_sub(&q).ok()?;
    let f2_c0 = b.checked_add(&q).ok()?;
    let four_pow = Rat::from_i64(4).checked_pow(mult).ok()?;
    fp.lead_scale = fp.lead_scale.checked_div(&four_pow).ok()?;
    if let Some(ac) = a.as_constant() {
        let a_pow = ac.checked_pow(mult).ok()?;
        fp.lead_scale = fp.lead_scale.checked_div(&a_pow).ok()?;
    } else {
        fp.lead_factors.push((a, -mult));
    }
    fp.factors.push(LinFactor {
        c1: two_a.clone(),
        c0: f1_c0,
        mult,
    });
    fp.factors.push(LinFactor {
        c1: two_a,
        c0: f2_c0,
        mult,
    });
    Some(())
}
