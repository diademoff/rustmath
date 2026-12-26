//! Independent TCB inverse-trig product, shift-sum, and linear-angle lifting helpers.
#![forbid(unsafe_code)]

use crate::ast::{Answer, Expr, FuncKind, MathConst, PeriodicFamily, PeriodicInterval, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::region::{VParamRegion, periodic_sets_match_tcb};
use super::trig_cert::{VLinAngle, VTrigModel};
use super::util::{
    as_rat_tcb, expr_equiv_tcb, mp_const_rat_tcb, mp_to_uni_tcb, neg_expr_tcb, pi_expr_tcb,
    pi_multiple_rat_tcb, rat_expr_tcb,
};

pub(super) fn verify_sin_shift_branch(
    sign: i8,
    reg: &VParamRegion,
    var: &SymbolId,
    param: &SymbolId,
    claimed: &Answer,
) -> bool {
    let half_a = Expr::mul(vec![Expr::rat(1, 2), Expr::Symbol(param.clone())]);
    let want_g = Expr::func(FuncKind::Sin, vec![half_a]);
    match reg {
        VParamRegion::TrigZero(g) if expr_equiv_tcb(g, &want_g) => {
            matches!(claimed, Answer::Identity(_))
        }
        VParamRegion::TrigNonZero(g) if expr_equiv_tcb(g, &want_g) => {
            let Answer::PeriodicSet {
                var: cv, families, ..
            } = claimed
            else {
                return false;
            };
            cv == var
                && periodic_sets_match_tcb(families, &sin_shift_expected_fams(sign, param), None)
        }
        _ => false,
    }
}

fn sin_shift_expected_fams(sign: i8, param: &SymbolId) -> Vec<PeriodicFamily> {
    let two_pi = pi_expr_tcb(&Rat::from_i64(2));
    let k = SymbolId::new("k");
    if sign < 0 {
        let pi = Expr::constant(MathConst::Pi);
        vec![
            PeriodicFamily {
                base: pi.clone(),
                period: two_pi.clone(),
                param: k.clone(),
            },
            PeriodicFamily {
                base: Expr::add(vec![Expr::Symbol(param.clone()), pi]),
                period: two_pi,
                param: k,
            },
        ]
    } else {
        vec![
            PeriodicFamily {
                base: Expr::int(0),
                period: two_pi.clone(),
                param: k.clone(),
            },
            PeriodicFamily {
                base: neg_expr_tcb(Expr::Symbol(param.clone())),
                period: two_pi,
                param: k,
            },
        ]
    }
}

pub(super) fn extract_inv_prod(
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VTrigModel> {
    let prod = if rhs == &Expr::int(0) {
        lhs
    } else if lhs == &Expr::int(0) {
        rhs
    } else {
        return None;
    };
    let Expr::Mul(fs) = prod else {
        return None;
    };
    if fs.len() != 2 {
        return None;
    }
    match_inv_pair(&fs[0], &fs[1], var, param)
        .or_else(|| match_inv_pair(&fs[1], &fs[0], var, param))
}

fn match_inv_pair(
    lin_e: &Expr,
    inv_e: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VTrigModel> {
    let Expr::Func(kind @ (FuncKind::Acos | FuncKind::Asin), args) = inv_e else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    let mp = MultiPoly::from_expr(lin_e).ok()??;
    if mp.degree_in(var) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(var);
    let c1 = cs.get(&1)?.as_constant()?;
    let c0_mp = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    match param {
        None => match_inv_0param(*kind, arg, c1, &c0_mp, var),
        Some(p) => match_inv_1param(*kind, arg, c1, &c0_mp, var, p),
    }
}

fn match_inv_0param(
    kind: FuncKind,
    arg: &Expr,
    c1: &Rat,
    c0_mp: &MultiPoly,
    var: &SymbolId,
) -> Option<VTrigModel> {
    let root_val = mp_const_rat_tcb(c0_mp)?.neg_val().checked_div(c1).ok()?;
    if let Some(a_val) = as_rat_tcb(arg) {
        return Some(VTrigModel::InvProdParam {
            kind,
            root_val,
            fixed_a: Some(a_val),
        });
    }
    let au = UniPoly::from_expr(arg, var).ok()??;
    (au.degree() == Some(1) && au.coeff(1).is_one()).then(|| VTrigModel::InvProdX {
        kind,
        shift: au.coeff(0),
        fixed_a: Some(root_val),
    })
}

fn match_inv_1param(
    kind: FuncKind,
    arg: &Expr,
    c1: &Rat,
    c0_mp: &MultiPoly,
    var: &SymbolId,
    p: &SymbolId,
) -> Option<VTrigModel> {
    let ru = mp_to_uni_tcb(c0_mp, p)?
        .checked_neg()
        .ok()?
        .checked_scale(&c1.checked_recip().ok()?)
        .ok()?;
    if arg == &Expr::Symbol(p.clone()) && ru.degree().unwrap_or(0) == 0 {
        return Some(VTrigModel::InvProdParam {
            kind,
            root_val: ru.coeff(0),
            fixed_a: None,
        });
    }
    let au = UniPoly::from_expr(arg, var).ok()??;
    (au.degree() == Some(1)
        && au.coeff(1).is_one()
        && ru.degree() == Some(1)
        && ru.coeff(1).is_one()
        && ru.coeff(0).is_zero())
    .then(|| VTrigModel::InvProdX {
        kind,
        shift: au.coeff(0),
        fixed_a: None,
    })
}

pub(super) fn match_sin_shift_tcb(
    l: &Expr,
    r: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<i8> {
    let Expr::Func(FuncKind::Sin, a) = l else {
        return None;
    };
    let [arg] = a.as_slice() else {
        return None;
    };
    let mp = MultiPoly::from_expr(arg).ok()??;
    let (xp, ap) = (MultiPoly::var(var.clone()), MultiPoly::var(param.clone()));
    let sign = if mp == xp.checked_sub(&ap).ok()? {
        -1_i8
    } else if mp == xp.checked_add(&ap).ok()? {
        1_i8
    } else {
        return None;
    };
    let Expr::Add(ts) = r else {
        return None;
    };
    let sx = Expr::func(FuncKind::Sin, vec![Expr::Symbol(var.clone())]);
    let sa = Expr::func(FuncKind::Sin, vec![Expr::Symbol(param.clone())]);
    (ts.len() == 2 && ts.contains(&sx) && ts.contains(&sa)).then_some(sign)
}

pub(super) fn unwrap_trig_lin_tcb(expr: &Expr, var: &SymbolId) -> Option<(FuncKind, VLinAngle)> {
    let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot), args) =
        expr
    else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    Some((*k, parse_lin_angle_tcb(arg, var)?))
}

fn parse_lin_angle_tcb(arg: &Expr, var: &SymbolId) -> Option<VLinAngle> {
    let syms = arg.free_symbols();
    if syms.len() != 1 || !syms.contains(var) {
        return None;
    }
    if arg == &Expr::Symbol(var.clone()) {
        return Some(VLinAngle {
            k: Rat::one(),
            d_pi: Rat::zero(),
        });
    }
    if let Ok(Some(u)) = UniPoly::from_expr(arg, var)
        && u.degree() == Some(1)
        && u.coeff(0).is_zero()
    {
        return Some(VLinAngle {
            k: u.coeff(1),
            d_pi: Rat::zero(),
        });
    }
    let Expr::Add(ts) = arg else {
        return None;
    };
    let (mut k, mut d_pi) = (Rat::zero(), Rat::zero());
    for t in ts {
        if t.free_symbols().contains(var) {
            let u = UniPoly::from_expr(t, var).ok()??;
            if u.degree() != Some(1) || !u.coeff(0).is_zero() {
                return None;
            }
            k = k.checked_add(&u.coeff(1)).ok()?;
        } else {
            d_pi = d_pi.checked_add(&pi_multiple_rat_tcb(t)?).ok()?;
        }
    }
    (!k.is_zero()).then_some(VLinAngle { k, d_pi })
}

fn shift_u_tcb(u: Expr, angle: &VLinAngle) -> Option<Expr> {
    let sub = if angle.d_pi.is_zero() {
        u
    } else {
        Expr::add(vec![u, pi_expr_tcb(&angle.d_pi.neg_val())])
    };
    if angle.k.is_one() {
        return Some(sub);
    }
    Some(Expr::mul(vec![
        rat_expr_tcb(&angle.k.checked_recip().ok()?),
        sub,
    ]))
}

pub(super) fn lift_fam_tcb(
    u: Expr,
    per: &Rat,
    angle: &VLinAngle,
    k: &SymbolId,
) -> Option<PeriodicFamily> {
    Some(PeriodicFamily {
        base: shift_u_tcb(u, angle)?,
        period: pi_expr_tcb(&per.checked_div(&angle.k.abs()).ok()?),
        param: k.clone(),
    })
}

pub(super) fn lift_piv_tcb(
    lo: Expr,
    hi: Expr,
    lc: bool,
    hc: bool,
    per: &Rat,
    angle: &VLinAngle,
    k: &SymbolId,
) -> Option<PeriodicInterval> {
    let (xl, xh) = (shift_u_tcb(lo, angle)?, shift_u_tcb(hi, angle)?);
    let period = pi_expr_tcb(&per.checked_div(&angle.k.abs()).ok()?);
    let (lower, upper, lower_closed, upper_closed) = if angle.k.is_negative() {
        (xh, xl, hc, lc)
    } else {
        (xl, xh, lc, hc)
    };
    Some(PeriodicInterval {
        lower,
        upper,
        lower_closed,
        upper_closed,
        period,
        param: k.clone(),
    })
}
