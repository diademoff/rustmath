//! Transcendental substitution model dispatch and log/exp-poly builders for Part B queries.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::query::{DomRange, QKind};
use super::query_parse::fc_args;
use super::query_sub_exp::{try_exp_sub_model, try_log_x_sub_model};
use super::query_sub_trig::{try_harmonic_abs, try_harmonic_lin, try_trig_sub_model};
use super::util::{
    as_exact_i64, as_exact_rat, diff_expr, exact_rat_log, flip_op, mp_to_uni, rat_to_expr,
};

/// One exact `QuadSurd` interval in `t`-space (representing one monotone branch).
#[derive(Clone, Debug)]
pub(super) struct TIv {
    pub(super) lo: Option<(QuadSurd, bool)>,
    pub(super) hi: Option<(QuadSurd, bool)>,
}

/// Reduced transcendental query model over one parameter `param`.
pub(super) enum TransModel {
    PolySub {
        op: RelOp,
        coeffs: Vec<UniPoly>,
        pieces: Vec<TIv>,
        inf_mult: bool,
    },
    LogArgRel {
        op: RelOp,
        base_num: UniPoly,
        base_den: UniPoly,
        exp_k: i32,
        p_coeffs: Vec<UniPoly>,
        q_coeffs: Option<Vec<UniPoly>>,
        x_dom: DomRange,
    },
    HarmonicAbs {
        op: RelOp,
        center: UniPoly,
        cos_c: UniPoly,
        sin_c: UniPoly,
        bound: Rat,
    },
    HarmonicLin {
        op: RelOp,
        c0: UniPoly,
        c1: UniPoly,
        c2: UniPoly,
    },
}

/// Builds an exact `TransModel` for a Part B query body over `(x, x_dom, param)`.
pub(super) fn build_trans_model(
    body: &Expr,
    x: &SymbolId,
    x_dom: &DomRange,
    param: &SymbolId,
    kind: QKind,
) -> Option<TransModel> {
    if let Some(m) = try_log_domain_set_in(body, x, x_dom, param) {
        return Some(m);
    }
    let Expr::Rel(op, lhs, rhs) = body else {
        return None;
    };
    try_harmonic_abs(*op, lhs, rhs, x, x_dom, param, kind)
        .or_else(|| try_harmonic_lin(*op, lhs, rhs, x, x_dom, param, kind))
        .or_else(|| try_log_arg_rel(*op, lhs, rhs, x, x_dom, param, kind))
        .or_else(|| try_exp_poly_rel(*op, lhs, rhs, x, x_dom, param))
        .or_else(|| try_trig_sub_model(*op, lhs, rhs, x, x_dom, param, kind))
        .or_else(|| try_exp_sub_model(*op, lhs, rhs, x, x_dom, param))
        .or_else(|| try_log_x_sub_model(*op, lhs, rhs, x, x_dom, param))
}

fn try_log_domain_set_in(
    body: &Expr,
    x: &SymbolId,
    x_dom: &DomRange,
    param: &SymbolId,
) -> Option<TransModel> {
    let [val, dom] = fc_args(body, "set_in", 2)? else {
        return None;
    };
    fc_args(dom, "set_R", 1)?;
    let arg = match val {
        Expr::Func(FuncKind::Ln | FuncKind::Log10, a) if a.len() == 1 => &a[0],
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => &a[0],
        _ => return None,
    };
    let p_coeffs = extract_poly_x_coeffs(arg, x, param, 2)?;
    Some(TransModel::PolySub {
        op: RelOp::Gt,
        coeffs: p_coeffs,
        pieces: vec![dom_to_tiv(x_dom)?],
        inf_mult: false,
    })
}

fn try_exp_poly_rel(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    x_dom: &DomRange,
    param: &SymbolId,
) -> Option<TransModel> {
    if x_dom.pi_scaled {
        return None;
    }
    let (eff_op, base_e, exp_e, rhs_r) = match (lhs, as_exact_rat(rhs)) {
        (Expr::Pow(b, e), Some(c)) if e.free_symbols().contains(x) => {
            (op, b.as_ref(), e.as_ref(), c)
        }
        _ => match (as_exact_rat(lhs), rhs) {
            (Some(c), Expr::Pow(b, e)) if e.free_symbols().contains(x) => {
                (flip_op(op), b.as_ref(), e.as_ref(), c)
            }
            _ => return None,
        },
    };
    let b_r = as_exact_rat(base_e)?;
    if !b_r.is_positive() || b_r.is_one() || !rhs_r.is_positive() {
        return None;
    }
    let k = exact_rat_log(&rhs_r, &b_r)?;
    let lifted_op = if b_r > Rat::one() {
        eff_op
    } else {
        flip_op(eff_op)
    };
    let diff = diff_expr(exp_e, &rat_to_expr(&k));
    Some(TransModel::PolySub {
        op: lifted_op,
        coeffs: extract_poly_x_coeffs(&diff, x, param, 2)?,
        pieces: vec![dom_to_tiv(x_dom)?],
        inf_mult: false,
    })
}

fn try_log_arg_rel(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    x_dom: &DomRange,
    param: &SymbolId,
    kind: QKind,
) -> Option<TransModel> {
    if x_dom.pi_scaled || matches!(kind, QKind::Card(..) | QKind::ExistsUnique) {
        return None;
    }
    match_single_log_rel(op, lhs, rhs, x, x_dom, param)
        .or_else(|| match_single_log_rel(flip_op(op), rhs, lhs, x, x_dom, param))
        .or_else(|| match_two_log_rel(op, lhs, rhs, x, x_dom, param))
}

fn match_single_log_rel(
    op: RelOp,
    log_e: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    x_dom: &DomRange,
    param: &SymbolId,
) -> Option<TransModel> {
    let k = as_exact_i64(rhs).and_then(|v| i32::try_from(v).ok())?;
    if k.unsigned_abs() > 4 {
        return None;
    }
    let (arg, base_num, base_den) = unwrap_log_with_param_base(log_e, param)?;
    Some(TransModel::LogArgRel {
        op,
        base_num,
        base_den,
        exp_k: k,
        p_coeffs: extract_poly_x_coeffs(arg, x, param, 2)?,
        q_coeffs: None,
        x_dom: x_dom.clone(),
    })
}

fn match_two_log_rel(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    x_dom: &DomRange,
    param: &SymbolId,
) -> Option<TransModel> {
    let (c_int, p_arg, b1) = peel_const_plus_log(lhs)?;
    let (c2_int, q_arg, b2) = peel_const_plus_log(rhs)?;
    if b1 != b2 {
        return None;
    }
    let exp_k = i32::try_from(c2_int - c_int).ok()?;
    if exp_k.unsigned_abs() > 4 {
        return None;
    }
    Some(TransModel::LogArgRel {
        op,
        base_num: UniPoly::constant(b1),
        base_den: UniPoly::one(),
        exp_k,
        p_coeffs: extract_poly_x_coeffs(p_arg, x, param, 2)?,
        q_coeffs: Some(extract_poly_x_coeffs(q_arg, x, param, 2)?),
        x_dom: x_dom.clone(),
    })
}

fn peel_const_plus_log(expr: &Expr) -> Option<(i64, &Expr, Rat)> {
    if let Expr::Func(FuncKind::Log, args) = expr
        && args.len() == 2
        && let Some(b) = as_exact_rat(&args[1])
        && b.is_positive()
        && !b.is_one()
    {
        return Some((0, &args[0], b));
    }
    let Expr::Add(xs) = expr else {
        return None;
    };
    if xs.len() != 2 {
        return None;
    }
    let (c, lg) = match (as_exact_i64(&xs[0]), as_exact_i64(&xs[1])) {
        (Some(c), _) => (c, &xs[1]),
        (_, Some(c)) => (c, &xs[0]),
        _ => return None,
    };
    let (_, arg, b) = peel_const_plus_log(lg)?;
    Some((c, arg, b))
}

fn unwrap_log_with_param_base<'a>(
    expr: &'a Expr,
    param: &SymbolId,
) -> Option<(&'a Expr, UniPoly, UniPoly)> {
    match expr {
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((
            &args[0],
            UniPoly::constant(Rat::from_i64(10)),
            UniPoly::one(),
        )),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let (n, d) = extract_multivar_rational(&args[1]).ok()??;
            Some((&args[0], mp_to_uni(&n, param)?, mp_to_uni(&d, param)?))
        }
        _ => None,
    }
}

/// Extracts polynomial coefficients in `x` up to `max_deg` as univariate polynomials in `param`.
pub(super) fn extract_poly_x_coeffs(
    expr: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    max_deg: u32,
) -> Option<Vec<UniPoly>> {
    let mp = MultiPoly::from_expr(expr).ok()??;
    let deg = mp.degree_in(x);
    if deg == 0 || deg > max_deg {
        return None;
    }
    let cs = mp.coeffs_in(x);
    let mut out = Vec::with_capacity(usize::try_from(deg + 1).ok()?);
    for d in 0..=deg {
        let p = cs.get(&d).cloned().unwrap_or_else(MultiPoly::zero);
        out.push(mp_to_uni(&p, param)?);
    }
    Some(out)
}

fn dom_to_tiv(dom: &DomRange) -> Option<TIv> {
    if dom.pi_scaled || !dom.excl.is_empty() {
        return None;
    }
    Some(TIv {
        lo: dom.lo.as_ref().map(|(r, i)| (QuadSurd::from_rat(r), *i)),
        hi: dom.hi.as_ref().map(|(r, i)| (QuadSurd::from_rat(r), *i)),
    })
}

/// Maps `f` over immediate algebraic/function children of `expr`.
pub(super) fn map_opt(expr: &Expr, mut f: impl FnMut(&Expr) -> Option<Expr>) -> Option<Expr> {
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
