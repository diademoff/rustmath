//! Independent TCB product, change-of-base, reciprocal, and variable-base log extractors.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::log_cert::VLogModel;
use super::util::{
    as_i64_tcb, as_rat_tcb, diff_expr_tcb, exact_rat_log_tcb, flip_op, mp_const_rat_tcb,
    mp_to_uni_tcb, rat_expr_tcb,
};

pub(super) fn extract_prod_log(
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VLogModel> {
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
    match_prod_pair(&fs[0], &fs[1], var, param)
        .or_else(|| match_prod_pair(&fs[1], &fs[0], var, param))
}

fn match_prod_pair(
    lin_e: &Expr,
    log_e: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VLogModel> {
    let arg = unwrap_const_log_arg(log_e)?;
    let lin_mp = MultiPoly::from_expr(lin_e).ok()??;
    if lin_mp.degree_in(var) != 1 {
        return None;
    }
    let cs = lin_mp.coeffs_in(var);
    let c1 = cs.get(&1)?.as_constant()?;
    let c0_mp = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let Some(p) = param else {
        let root_val = mp_const_rat_tcb(&c0_mp)?.neg_val().checked_div(c1).ok()?;
        if let Some(a_val) = as_rat_tcb(arg) {
            return a_val.is_positive().then_some(VLogModel::ProdConstLogParam {
                root_val,
                fixed_a: Some(a_val),
            });
        }
        let arg_u = UniPoly::from_expr(arg, var).ok()??;
        return (arg_u.degree() == Some(1) && arg_u.coeff(1).is_one()).then(|| {
            VLogModel::ProdXLog {
                shift: arg_u.coeff(0),
                fixed_a: Some(root_val),
            }
        });
    };
    let root_u = mp_to_uni_tcb(&c0_mp, p)?
        .checked_neg()
        .ok()?
        .checked_scale(&c1.checked_recip().ok()?)
        .ok()?;
    if arg == &Expr::Symbol(p.clone()) && root_u.degree().unwrap_or(0) == 0 {
        return Some(VLogModel::ProdConstLogParam {
            root_val: root_u.coeff(0),
            fixed_a: None,
        });
    }
    let arg_u = UniPoly::from_expr(arg, var).ok()??;
    (arg_u.degree() == Some(1)
        && arg_u.coeff(1).is_one()
        && root_u.degree() == Some(1)
        && root_u.coeff(1).is_one()
        && root_u.coeff(0).is_zero())
    .then(|| VLogModel::ProdXLog {
        shift: arg_u.coeff(0),
        fixed_a: None,
    })
}

pub(super) fn extract_change_base(
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VLogModel> {
    let diff = diff_expr_tcb(lhs, rhs);
    let mut const_terms = Vec::new();
    let mut p_coeff = Rat::zero();
    let mut const_sum = Rat::zero();
    collect_cb_terms(
        &diff,
        var,
        param,
        &Rat::one(),
        &mut const_terms,
        &mut p_coeff,
        &mut const_sum,
    )?;
    if const_terms.is_empty() || (param.is_some() && p_coeff.is_zero()) {
        return None;
    }
    let ref_base = const_terms.iter().map(|(_, b)| b.clone()).min()?;
    let mut c_const = Rat::zero();
    for (coef, b) in &const_terms {
        let k = exact_rat_log_tcb(b, &ref_base)?;
        c_const = c_const.checked_add(&coef.checked_div(&k).ok()?).ok()?;
    }
    let rhs_val = const_sum.neg_val();
    if param.is_none() {
        return Some(VLogModel::ChangeBase {
            ref_base,
            c_const,
            p_coeff: Rat::zero(),
            rhs_val,
            crit_a: Rat::zero(),
            fixed_a: Some(Rat::zero()),
        });
    }
    if c_const.is_zero() {
        return None;
    }
    let crit_exp = p_coeff.neg_val().checked_div(&c_const).ok()?;
    let ki = crit_exp.is_integer().then(|| crit_exp.numer().to_i64())??;
    let crit_a = ref_base.checked_pow(i32::try_from(ki).ok()?).ok()?;
    Some(VLogModel::ChangeBase {
        ref_base,
        c_const,
        p_coeff,
        rhs_val,
        crit_a,
        fixed_a: None,
    })
}

fn collect_cb_terms(
    expr: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
    scale: &Rat,
    const_terms: &mut Vec<(Rat, Rat)>,
    p_coeff: &mut Rat,
    const_sum: &mut Rat,
) -> Option<()> {
    if let Some(r) = as_rat_tcb(expr) {
        *const_sum = const_sum.checked_add(&scale.checked_mul(&r).ok()?).ok()?;
        return Some(());
    }
    match expr {
        Expr::Add(xs) => {
            for x in xs {
                collect_cb_terms(x, var, param, scale, const_terms, p_coeff, const_sum)?;
            }
            Some(())
        }
        Expr::Mul(xs) => collect_cb_mul(xs, var, param, scale, const_terms, p_coeff, const_sum),
        Expr::Func(FuncKind::Log, args)
            if args.len() == 2 && args[0] == Expr::Symbol(var.clone()) =>
        {
            if param.is_some_and(|p| args[1] == Expr::Symbol(p.clone())) {
                *p_coeff = p_coeff.checked_add(scale).ok()?;
                Some(())
            } else if let Some(b) = as_rat_tcb(&args[1])
                && b.is_positive()
                && !b.is_one()
            {
                const_terms.push((scale.clone(), b));
                Some(())
            } else {
                None
            }
        }
        _ => None,
    }
}

fn collect_cb_mul(
    xs: &[Expr],
    var: &SymbolId,
    param: Option<&SymbolId>,
    scale: &Rat,
    const_terms: &mut Vec<(Rat, Rat)>,
    p_coeff: &mut Rat,
    const_sum: &mut Rat,
) -> Option<()> {
    let mut s = scale.clone();
    let mut item = None;
    for x in xs {
        if let Some(r) = as_rat_tcb(x) {
            s = s.checked_mul(&r).ok()?;
        } else if item.is_none() {
            item = Some(x);
        } else {
            return None;
        }
    }
    match item {
        Some(it) => collect_cb_terms(it, var, param, &s, const_terms, p_coeff, const_sum),
        None => {
            *const_sum = const_sum.checked_add(&s).ok()?;
            Some(())
        }
    }
}

pub(super) fn matches_recip_tcb(lhs: &Expr, rhs: &Expr, var: &SymbolId, param: &SymbolId) -> bool {
    matches_recip_with_a(lhs, rhs, var, &Expr::Symbol(param.clone()))
}

pub(super) fn matches_recip_0param_tcb(lhs: &Expr, rhs: &Expr, var: &SymbolId) -> Option<Rat> {
    let Expr::Mul(xs) = rhs else {
        return None;
    };
    let a_val = xs.iter().find_map(|e| match e {
        Expr::Pow(b, p) if as_i64_tcb(p) == Some(-1) => match b.as_ref() {
            Expr::Func(FuncKind::Log, args)
                if args.len() == 2 && args[0] == Expr::Symbol(var.clone()) =>
            {
                as_rat_tcb(&args[1])
            }
            _ => None,
        },
        _ => None,
    })?;
    if !a_val.is_positive() || a_val.is_one() {
        return None;
    }
    let ae = rat_expr_tcb(&a_val);
    matches_recip_with_a(lhs, rhs, var, &ae).then_some(a_val)
}

fn matches_recip_with_a(lhs: &Expr, rhs: &Expr, var: &SymbolId, ae: &Expr) -> bool {
    let xe = Expr::Symbol(var.clone());
    let rhs_ok = matches!(
        rhs,
        Expr::Mul(xs) if xs.len() == 2
            && xs.iter().any(|e| as_i64_tcb(e) == Some(2))
            && xs.iter().any(|e| matches!(
                e,
                Expr::Pow(b, p) if as_i64_tcb(p) == Some(-1)
                    && b.as_ref() == &Expr::log(xe.clone(), ae.clone())
            ))
    );
    let Expr::Add(terms) = lhs else {
        return false;
    };
    rhs_ok
        && terms.len() == 2
        && terms.iter().any(|e| as_i64_tcb(e) == Some(1))
        && terms.iter().any(|e| {
            matches!(
                e,
                Expr::Mul(fs) if fs.len() == 2
                    && fs.iter().any(|f| f == &Expr::log(ae.clone(), xe.clone()))
                    && fs.iter().any(|f| matches!(
                        f,
                        Expr::Func(FuncKind::Log, args) if args.len() == 2 && &args[1] == ae
                            && UniPoly::from_expr(&args[0], var).ok().flatten().is_some_and(|u| {
                                u.degree() == Some(1) && u.coeff(0).is_one() && u.coeff(1) == Rat::from_i64(-1)
                            })
                    ))
            )
        })
}

pub(super) fn extract_var_base_log(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VLogModel> {
    let p = param?;
    let (eff_op, log_s, k) = match (as_i64_tcb(rhs), as_i64_tcb(lhs)) {
        (Some(k), _) => (op, lhs, k),
        (_, Some(k)) => (flip_op(op), rhs, k),
        _ => return None,
    };
    if k.unsigned_abs() > 4 {
        return None;
    }
    if let Expr::Add(xs) = log_s
        && xs.len() == 2
    {
        let mut ds = Vec::with_capacity(2);
        for it in xs {
            ds.push(unwrap_varbase_shift(it, var, p)?);
        }
        let (d1, d2) = if ds[0] >= ds[1] {
            (ds[0].clone(), ds[1].clone())
        } else {
            (ds[1].clone(), ds[0].clone())
        };
        return Some(VLogModel::VarBaseSumTwo {
            op: eff_op,
            d1,
            d2,
            k,
            fixed_a: None,
        });
    }
    Some(VLogModel::VarBaseLin {
        op: eff_op,
        d: unwrap_varbase_shift(log_s, var, p)?,
        k,
        fixed_a: None,
    })
}

fn unwrap_varbase_shift(expr: &Expr, var: &SymbolId, param: &SymbolId) -> Option<Rat> {
    let Expr::Func(FuncKind::Log, args) = expr else {
        return None;
    };
    if args.len() != 2 || args[1] != Expr::Symbol(param.clone()) {
        return None;
    }
    let u = UniPoly::from_expr(&args[0], var).ok()??;
    (u.degree() == Some(1) && u.coeff(1).is_one()).then(|| u.coeff(0).neg_val())
}

fn unwrap_const_log_arg(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Ln | FuncKind::Log10, a) if a.len() == 1 => Some(&a[0]),
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => as_rat_tcb(&a[1])
            .filter(|b| b.is_positive() && !b.is_one())
            .map(|_| &a[0]),
        _ => None,
    }
}
