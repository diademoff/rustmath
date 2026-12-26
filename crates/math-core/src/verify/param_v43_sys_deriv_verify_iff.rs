//! Independent TCB verifier for Part B3: 1D parametric equivalences `iff_rel`.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::cad::{VPred1D, VQuery1D, v_eval_pred_1d, v_verify_query_1d};
use super::num::{VRad, v_const_rat, v_int_to_rat};
use super::parse::{VDomIv, VEndSpec, VVarDom, v_func_args, v_pick_param};
use super::pred::{v_parse_body_pred, v_parse_rat_pred};
use super::setop::{VCard, VRBound, VRealSet};
use super::trans::{v_log_base_int, v_rewrite_exp_poly, v_rewrite_trig_poly};

pub(super) fn try_verify(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let inner = match v_func_args(ctx.original_problem, "forall_rel", 2) {
        Some([Expr::Symbol(_), body]) => body,
        _ => ctx.original_problem,
    };
    let [lhs, rhs] = v_func_args(inner, "iff_rel", 2)? else {
        return None;
    };
    if let Some(res) = super::iff2d::try_verify_2d(ctx, step, lhs, rhs) {
        return Some(res);
    }
    let x = SymbolId::new("x");
    let combined = Expr::system(vec![lhs.clone(), rhs.clone()]);
    let param = v_pick_param(&combined, &x, None, ctx.target_var)?;
    let query = build_v_iff_1d_query(lhs, rhs, &x, &param)?;
    Some(v_verify_query_1d(
        ctx,
        step,
        &param,
        &VVarDom::all_reals(),
        &query,
    ))
}

fn build_v_iff_1d_query(
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<VQuery1D> {
    if let (Some(p1), Some(p2)) = (
        v_parse_body_pred(lhs, x, param),
        v_parse_body_pred(rhs, x, param),
    ) {
        return Some(VQuery1D::SetEq {
            dom1: VVarDom::all_reals(),
            pred1: p1,
            dom2: VVarDom::all_reals(),
            pred2: p2,
        });
    }
    v_iff_log_const_q(lhs, rhs, x, param)
        .or_else(|| v_iff_sin_sqrt_q(lhs, rhs, x, param))
        .or_else(|| v_iff_trig_poly_q(lhs, rhs, x, param))
        .or_else(|| v_iff_const_exp_q(lhs, rhs, x, param))
        .or_else(|| v_iff_const_exp_q(rhs, lhs, x, param))
}

fn v_iff_log_const_q(lhs: &Expr, rhs: &Expr, x: &SymbolId, param: &SymbolId) -> Option<VQuery1D> {
    let (log_side, other) = if has_param_log(lhs, x) {
        (lhs, rhs)
    } else if has_param_log(rhs, x) {
        (rhs, lhs)
    } else {
        return None;
    };
    let Expr::Rel(RelOp::Eq, l, r) = log_side else {
        return None;
    };
    if v_const_rat(r) != Some(Rat::zero()) {
        return None;
    }
    let Expr::Mul(facs) = l.as_ref() else {
        return None;
    };
    if facs.len() != 2 {
        return None;
    }
    let (x_fac, arg) = match (const_log_arg(&facs[0], x), const_log_arg(&facs[1], x)) {
        (None, Some(a)) => (&facs[0], a),
        (Some(a), None) => (&facs[1], a),
        _ => return None,
    };
    let p_log = build_v_log_pred(x_fac, &arg, x, param)?;
    Some(VQuery1D::And(vec![
        VQuery1D::ForAll {
            dom: VVarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
            pred: v_parse_rat_pred(
                RelOp::Gt,
                &arg,
                &Expr::int(0),
                &SymbolId::new("__vd"),
                param,
            )?,
        },
        VQuery1D::SetEq {
            dom1: VVarDom::all_reals(),
            pred1: p_log,
            dom2: VVarDom::all_reals(),
            pred2: v_parse_body_pred(other, x, param)?,
        },
    ]))
}

fn build_v_log_pred(x_fac: &Expr, arg: &Expr, x: &SymbolId, param: &SymbolId) -> Option<VPred1D> {
    let p_eq = v_parse_body_pred(&Expr::rel(RelOp::Eq, x_fac.clone(), Expr::int(0)), x, param)?;
    let p_dom = v_parse_body_pred(
        &Expr::rel(RelOp::Eq, x_fac.clone(), x_fac.clone()),
        x,
        param,
    )?;
    Some(VPred1D::And(vec![
        v_parse_rat_pred(RelOp::Gt, arg, &Expr::int(0), x, param)?,
        VPred1D::Or(vec![
            VPred1D::And(vec![
                v_parse_rat_pred(RelOp::Eq, arg, &Expr::int(1), x, param)?,
                p_dom,
            ]),
            VPred1D::And(vec![
                v_parse_rat_pred(RelOp::Neq, arg, &Expr::int(1), x, param)?,
                p_eq,
            ]),
        ]),
    ]))
}

fn has_param_log(expr: &Expr, x: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Log | FuncKind::Ln, a) => {
            !a.is_empty() && !a[0].free_symbols().contains(x)
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            xs.iter().any(|i| has_param_log(i, x))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => has_param_log(a, x) || has_param_log(b, x),
        _ => false,
    }
}

fn const_log_arg(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    let Expr::Func(FuncKind::Log | FuncKind::Ln, a) = expr else {
        return None;
    };
    (!a.is_empty() && !a[0].free_symbols().contains(x)).then(|| a[0].clone())
}

fn v_iff_sin_sqrt_q(lhs: &Expr, rhs: &Expr, x: &SymbolId, param: &SymbolId) -> Option<VQuery1D> {
    let (sin_rhs, sq_side) = if let Some(sr) = is_v_sin_eq(lhs, x) {
        (sr, rhs)
    } else {
        (is_v_sin_eq(rhs, x)?, lhs)
    };
    let dx = SymbolId::new("__vdx");
    Some(VQuery1D::And(vec![
        VQuery1D::ForAll {
            dom: VVarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
            pred: VPred1D::Or(vec![
                v_parse_rat_pred(RelOp::Gt, &sin_rhs, &Expr::int(1), &dx, param)?,
                v_parse_rat_pred(RelOp::Lt, &sin_rhs, &Expr::int(-1), &dx, param)?,
            ]),
        },
        VQuery1D::CardCmp {
            dom: VVarDom::all_reals(),
            pred: v_parse_body_pred(sq_side, x, param)?,
            op: RelOp::Eq,
            target: 0,
        },
    ]))
}

fn is_v_sin_eq(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    let sx = Expr::func(FuncKind::Sin, vec![Expr::Symbol(x.clone())]);
    if l.as_ref() == &sx && !r.free_symbols().contains(x) {
        return Some(r.as_ref().clone());
    }
    if r.as_ref() == &sx && !l.free_symbols().contains(x) {
        return Some(l.as_ref().clone());
    }
    None
}

fn v_iff_trig_poly_q(lhs: &Expr, rhs: &Expr, x: &SymbolId, param: &SymbolId) -> Option<VQuery1D> {
    let (Expr::Rel(o1, l1, r1), Expr::Rel(o2, l2, r2)) = (lhs, rhs) else {
        return None;
    };
    let d1 = Expr::add(vec![
        l1.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r1.as_ref().clone()]),
    ]);
    let d2 = Expr::add(vec![
        l2.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r2.as_ref().clone()]),
    ]);
    let t_sym = SymbolId::new("__vtt");
    let dom = VVarDom::const_iv(Some((v_int_to_rat(-1), true)), Some((Rat::one(), true)));
    for use_cos in [true, false] {
        let (Some(rw1), Some(rw2)) = (
            v_rewrite_trig_poly(&d1, x, &t_sym, use_cos),
            v_rewrite_trig_poly(&d2, x, &t_sym, use_cos),
        ) else {
            continue;
        };
        if let (Some(p1), Some(p2)) = (
            v_parse_rat_pred(*o1, &rw1, &Expr::int(0), &t_sym, param),
            v_parse_rat_pred(*o2, &rw2, &Expr::int(0), &t_sym, param),
        ) {
            return Some(VQuery1D::SetEq {
                dom1: dom.clone(),
                pred1: p1,
                dom2: dom,
                pred2: p2,
            });
        }
    }
    None
}

fn v_iff_const_exp_q(
    const_side: &Expr,
    param_side: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<VQuery1D> {
    if const_side.free_symbols().contains(param) {
        return None;
    }
    let lhs_set = solve_v_const_x_set(const_side, x)?;
    let Expr::Rel(op, rl, rr) = param_side else {
        return None;
    };
    let rdiff = Expr::add(vec![
        rl.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), rr.as_ref().clone()]),
    ]);
    let t_sym = SymbolId::new("__vte");
    for base in [2i64, 3, 5, 7] {
        let Some(rw) = v_rewrite_exp_poly(&rdiff, x, &t_sym, Some(base), false) else {
            continue;
        };
        let Some(pred_t) = v_parse_rat_pred(*op, &rw, &Expr::int(0), &t_sym, param) else {
            continue;
        };
        return Some(VQuery1D::SetEq {
            dom1: map_v_x_to_exp_dom(&lhs_set, base)?,
            pred1: VPred1D::True,
            dom2: VVarDom::const_iv(Some((Rat::zero(), false)), None),
            pred2: pred_t,
        });
    }
    None
}

fn solve_v_const_x_set(expr: &Expr, x: &SymbolId) -> Option<VRealSet> {
    let dummy = SymbolId::new("__vdp");
    let z = QuadSurd::from_rat(&Rat::zero());
    if let Some(p) = v_parse_body_pred(expr, x, &dummy) {
        return v_eval_pred_1d(&p, &z);
    }
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let t_sym = SymbolId::new("__vtl");
    for base in [2i64, 3, 5, 7] {
        let Some(rw) = v_rewrite_exp_poly(&diff, x, &t_sym, Some(base), false) else {
            continue;
        };
        let Some(p_t) = v_parse_rat_pred(*op, &rw, &Expr::int(0), &t_sym, &dummy) else {
            continue;
        };
        let pos =
            VVarDom::const_iv(Some((Rat::zero(), false)), None).eval_at(&z, VRad::from_surd)?;
        let t_set = v_eval_pred_1d(&p_t, &z)?.intersect(&pos)?;
        if t_set.card()? == VCard::Finite(1)
            && let VRBound::Finite { val, .. } = &t_set.ivs[0].lo
            && let Some(surd) = val.as_surd()
            && surd.b().is_zero()
            && let Some(k) = v_log_base_int(surd.a(), base)
        {
            return Some(VRealSet::point(VRad::from_rat(&v_int_to_rat(k))));
        }
    }
    None
}

fn map_v_x_to_exp_dom(x_set: &VRealSet, base: i64) -> Option<VVarDom> {
    let mut ivs = Vec::with_capacity(x_set.ivs.len());
    for iv in &x_set.ivs {
        let map_b = |b: &VRBound| -> Option<(VEndSpec, bool)> {
            match b {
                VRBound::NegInf => Some((VEndSpec::Poly(UniPoly::zero()), false)),
                VRBound::PosInf => Some((VEndSpec::PosInf, false)),
                VRBound::Finite { val, incl } => {
                    let s = val.as_surd()?;
                    if !s.b().is_zero() || !s.a().is_integer() {
                        return None;
                    }
                    let k = i32::try_from(s.a().numer().to_i64()?).ok()?;
                    Some((
                        VEndSpec::Poly(UniPoly::constant(Rat::from_i64(base).checked_pow(k).ok()?)),
                        *incl,
                    ))
                }
            }
        };
        let ((lo, lo_incl), (hi, hi_incl)) = (map_b(&iv.lo)?, map_b(&iv.hi)?);
        ivs.push(VDomIv {
            lo,
            lo_incl,
            hi,
            hi_incl,
        });
    }
    Some(VVarDom {
        ivs,
        excl: Vec::new(),
        is_int: false,
    })
}
