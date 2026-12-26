//! Part B3: Parametric equivalence `iff_rel(P1, P2)` over 1D & 2D algebraic,
//! radical, abs, exponential, logarithmic-factor, and trigonometric families.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, Interval, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::cad::{Pred1D, Query1D, eval_pred_1d, solve_query_1d};
use super::deriv::pick_param;
use super::finalize_param_set;
use super::num::{RadNum, const_rat, int_to_rat};
use super::parse::{DomIv, EndSpec, VarDom, func_call_args};
use super::pred::{parse_body_pred, parse_rat_pred};
use super::setop::{Card, RBound, RealSet};
use super::subst::{log_base_int, rewrite_exp_poly, rewrite_trig_poly};

pub(super) fn try_solve(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let inner = match func_call_args(input, "forall_rel", 2) {
        Some([Expr::Symbol(_), body]) => body,
        _ => input,
    };
    let Some([lhs, rhs]) = func_call_args(inner, "iff_rel", 2) else {
        return Ok(None);
    };
    if let Some((param, ivs)) = super::iff2d::try_iff_2d_circle_sin(lhs, rhs, opt_target)
        .or_else(|| super::iff2d::try_iff_2d_linear_vs_poly(lhs, rhs, opt_target))
        .or_else(|| try_iff_1d_general(lhs, rhs, opt_target))
    {
        return Ok(finalize_param_set(input, &param, ivs));
    }
    Ok(None)
}

fn try_iff_1d_general(
    lhs: &Expr,
    rhs: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let x = SymbolId::new("x");
    let combined = Expr::system(vec![lhs.clone(), rhs.clone()]);
    let param = pick_param(&combined, &x, None, opt_target)?;
    if let (Some(p1), Some(p2)) = (
        parse_body_pred(lhs, &x, &param),
        parse_body_pred(rhs, &x, &param),
    ) {
        return Some((
            param,
            solve_query_1d(
                &VarDom::all_reals(),
                &Query1D::SetEq {
                    dom1: VarDom::all_reals(),
                    pred1: p1,
                    dom2: VarDom::all_reals(),
                    pred2: p2,
                },
            )?,
        ));
    }
    if let Some(ivs) = try_iff_log_const_factor(lhs, rhs, &x, &param)
        .or_else(|| try_iff_sin_vs_sqrt(lhs, rhs, &x, &param))
        .or_else(|| try_iff_trig_poly(lhs, rhs, &x, &param))
        .or_else(|| try_iff_const_lhs_exp_rhs(lhs, rhs, &x, &param))
        .or_else(|| try_iff_const_lhs_exp_rhs(rhs, lhs, &x, &param))
    {
        return Some((param, ivs));
    }
    None
}

fn try_iff_log_const_factor(
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Interval>> {
    let (log_side, other) = if contains_log_of_param(lhs, x) {
        (lhs, rhs)
    } else if contains_log_of_param(rhs, x) {
        (rhs, lhs)
    } else {
        return None;
    };
    let (x_fac, log_arg) = split_const_log_product(log_side, x)?;
    let p_x_eq = parse_body_pred(&Expr::rel(RelOp::Eq, x_fac.clone(), Expr::int(0)), x, param)?;
    let p_x_dom = parse_body_pred(
        &Expr::rel(RelOp::Eq, x_fac.clone(), x_fac.clone()),
        x,
        param,
    )?;
    let p_other = parse_body_pred(other, x, param)?;
    let p_log_side = Pred1D::And(vec![
        parse_rat_pred(RelOp::Gt, &log_arg, &Expr::int(0), x, param)?,
        Pred1D::Or(vec![
            Pred1D::And(vec![
                parse_rat_pred(RelOp::Eq, &log_arg, &Expr::int(1), x, param)?,
                p_x_dom,
            ]),
            Pred1D::And(vec![
                parse_rat_pred(RelOp::Neq, &log_arg, &Expr::int(1), x, param)?,
                p_x_eq,
            ]),
        ]),
    ]);
    let log_dom_p = parse_rat_pred(
        RelOp::Gt,
        &log_arg,
        &Expr::int(0),
        &SymbolId::new("__d"),
        param,
    )?;
    let q = Query1D::And(vec![
        Query1D::ForAll {
            dom: VarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
            pred: log_dom_p,
        },
        Query1D::SetEq {
            dom1: VarDom::all_reals(),
            pred1: p_log_side,
            dom2: VarDom::all_reals(),
            pred2: p_other,
        },
    ]);
    solve_query_1d(&VarDom::all_reals(), &q)
}

fn split_const_log_product<'a>(log_side: &'a Expr, x: &SymbolId) -> Option<(&'a Expr, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = log_side else {
        return None;
    };
    if const_rat(r) != Some(Rat::zero()) {
        return None;
    }
    let Expr::Mul(facs) = l.as_ref() else {
        return None;
    };
    if facs.len() != 2 {
        return None;
    }
    match (
        extract_const_log_arg(&facs[0], x),
        extract_const_log_arg(&facs[1], x),
    ) {
        (None, Some(arg)) => Some((&facs[0], arg)),
        (Some(arg), None) => Some((&facs[1], arg)),
        _ => None,
    }
}

fn contains_log_of_param(expr: &Expr, x: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Log | FuncKind::Ln, args) => {
            !args.is_empty() && !args[0].free_symbols().contains(x)
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            xs.iter().any(|i| contains_log_of_param(i, x))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            contains_log_of_param(a, x) || contains_log_of_param(b, x)
        }
        _ => false,
    }
}

fn extract_const_log_arg(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    let Expr::Func(FuncKind::Log | FuncKind::Ln, args) = expr else {
        return None;
    };
    (!args[0].free_symbols().contains(x)).then(|| args[0].clone())
}

fn try_iff_sin_vs_sqrt(
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Interval>> {
    let (sin_rhs, sq_side) = if let Some(sr) = is_sin_x_eq(lhs, x) {
        (sr, rhs)
    } else {
        (is_sin_x_eq(rhs, x)?, lhs)
    };
    let sq_pred = parse_body_pred(sq_side, x, param)?;
    let dx = SymbolId::new("__dx");
    let sin_empty = Pred1D::Or(vec![
        parse_rat_pred(RelOp::Gt, &sin_rhs, &Expr::int(1), &dx, param)?,
        parse_rat_pred(RelOp::Lt, &sin_rhs, &Expr::int(-1), &dx, param)?,
    ]);
    let q = Query1D::And(vec![
        Query1D::ForAll {
            dom: VarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
            pred: sin_empty,
        },
        Query1D::CardCmp {
            dom: VarDom::all_reals(),
            pred: sq_pred,
            op: RelOp::Eq,
            target: 0,
        },
    ]);
    solve_query_1d(&VarDom::all_reals(), &q)
}

fn is_sin_x_eq(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    let sin_x = Expr::func(FuncKind::Sin, vec![Expr::Symbol(x.clone())]);
    if l.as_ref() == &sin_x && !r.free_symbols().contains(x) {
        return Some(r.as_ref().clone());
    }
    if r.as_ref() == &sin_x && !l.free_symbols().contains(x) {
        return Some(l.as_ref().clone());
    }
    None
}

fn try_iff_trig_poly(
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Interval>> {
    let (Expr::Rel(op1, l1, r1), Expr::Rel(op2, l2, r2)) = (lhs, rhs) else {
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
    let t_sym = SymbolId::new("__tt");
    let dom = VarDom::const_iv(Some((int_to_rat(-1), true)), Some((Rat::one(), true)));
    for use_cos in [true, false] {
        let Some(rw1) = rewrite_trig_poly(&d1, x, &t_sym, use_cos) else {
            continue;
        };
        let Some(rw2) = rewrite_trig_poly(&d2, x, &t_sym, use_cos) else {
            continue;
        };
        if let (Some(p1), Some(p2)) = (
            parse_rat_pred(*op1, &rw1, &Expr::int(0), &t_sym, param),
            parse_rat_pred(*op2, &rw2, &Expr::int(0), &t_sym, param),
        ) {
            return solve_query_1d(
                &VarDom::all_reals(),
                &Query1D::SetEq {
                    dom1: dom.clone(),
                    pred1: p1,
                    dom2: dom,
                    pred2: p2,
                },
            );
        }
    }
    None
}

fn try_iff_const_lhs_exp_rhs(
    const_side: &Expr,
    param_side: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Interval>> {
    if const_side.free_symbols().contains(param) {
        return None;
    }
    let lhs_x_set = solve_const_1d_x_set(const_side, x)?;
    let Expr::Rel(op, rl, rr) = param_side else {
        return None;
    };
    let rdiff = Expr::add(vec![
        rl.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), rr.as_ref().clone()]),
    ]);
    let t_sym = SymbolId::new("__te");
    for base in [2i64, 3, 5, 7] {
        let Some(rw) = rewrite_exp_poly(&rdiff, x, &t_sym, Some(base), false) else {
            continue;
        };
        let Some(pred_t) = parse_rat_pred(*op, &rw, &Expr::int(0), &t_sym, param) else {
            continue;
        };
        let target_t_dom = map_x_set_to_exp_dom(&lhs_x_set, base)?;
        return solve_query_1d(
            &VarDom::all_reals(),
            &Query1D::SetEq {
                dom1: target_t_dom,
                pred1: Pred1D::True,
                dom2: VarDom::const_iv(Some((Rat::zero(), false)), None),
                pred2: pred_t,
            },
        );
    }
    None
}

fn solve_const_1d_x_set(expr: &Expr, x: &SymbolId) -> Option<RealSet> {
    let dummy = SymbolId::new("__dp");
    let z = QuadSurd::from_rat(&Rat::zero());
    if let Some(p) = parse_body_pred(expr, x, &dummy) {
        return eval_pred_1d(&p, &z);
    }
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let t_sym = SymbolId::new("__tl");
    for base in [2i64, 3, 5, 7] {
        let Some(rw) = rewrite_exp_poly(&diff, x, &t_sym, Some(base), false) else {
            continue;
        };
        let Some(p_t) = parse_rat_pred(*op, &rw, &Expr::int(0), &t_sym, &dummy) else {
            continue;
        };
        let pos =
            VarDom::const_iv(Some((Rat::zero(), false)), None).eval_at(&z, RadNum::from_surd)?;
        let t_set = eval_pred_1d(&p_t, &z)?.intersect(&pos)?;
        if t_set.card()? == Card::Finite(1)
            && let RBound::Finite { val, .. } = &t_set.ivs[0].lo
            && let Some(surd) = val.as_surd()
            && surd.b().is_zero()
            && let Some(k) = log_base_int(surd.a(), base)
        {
            return Some(RealSet::point(RadNum::from_rat(&int_to_rat(k))));
        }
    }
    None
}

fn map_x_set_to_exp_dom(x_set: &RealSet, base: i64) -> Option<VarDom> {
    let mut ivs = Vec::with_capacity(x_set.ivs.len());
    for iv in &x_set.ivs {
        let map_b = |b: &RBound| -> Option<(EndSpec, bool)> {
            match b {
                RBound::NegInf => Some((EndSpec::Poly(UniPoly::zero()), false)),
                RBound::PosInf => Some((EndSpec::PosInf, false)),
                RBound::Finite { val, incl } => {
                    let s = val.as_surd()?;
                    if !s.b().is_zero() || !s.a().is_integer() {
                        return None;
                    }
                    let k = i32::try_from(s.a().numer().to_i64()?).ok()?;
                    let v = Rat::from_i64(base).checked_pow(k).ok()?;
                    Some((EndSpec::Poly(UniPoly::constant(v)), *incl))
                }
            }
        };
        let (lo, lo_incl) = map_b(&iv.lo)?;
        let (hi, hi_incl) = map_b(&iv.hi)?;
        ivs.push(DomIv {
            lo,
            lo_incl,
            hi,
            hi_incl,
        });
    }
    Some(VarDom {
        ivs,
        excl: Vec::new(),
        is_int: false,
    })
}
