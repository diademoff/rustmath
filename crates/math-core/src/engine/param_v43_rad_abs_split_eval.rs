//! Part A symbolic `x`-curve reconstruction (`SymX`) and per-cell / boundary-point
//! answer synthesis.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Expr, FuncKind, Interval, Root, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::bipoly::{bipoly_disc_quad, bipoly_sub};
use super::eval_x::eval_rel_atom;
use super::ir::{BiPoly, Card, RBound, RadAbsExpr, RadNum, RealSet, SplitTask, VarDom};
use super::query::eval_var_dom;

/// Symbolic `x`-curve over one parameter `param`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum SymX {
    Rat {
        num: UniPoly,
        den: UniPoly,
    },
    Quad {
        neg_b: UniPoly,
        disc: UniPoly,
        sign: i8,
        two_a: UniPoly,
    },
}

/// Builds all symbolic `SymX` curves from degree `<= 2` `BiPoly`s and domain endpoints.
pub(super) fn build_sym_candidates(x_polys: &[BiPoly], x_dom: &VarDom) -> Vec<SymX> {
    let mut out = Vec::new();
    for p in x_dom.finite_polys() {
        out.push(SymX::Rat {
            num: p.clone(),
            den: UniPoly::one(),
        });
    }
    for bp in x_polys {
        match bp.deg_x() {
            Some(1) => {
                if let Ok(neg_c) = bp.coeff(0).checked_neg() {
                    out.push(SymX::Rat {
                        num: neg_c,
                        den: bp.coeff(1),
                    });
                }
            }
            Some(2) => push_quad_sym_candidates(bp, &mut out),
            _ => {}
        }
    }
    out
}

fn push_quad_sym_candidates(bp: &BiPoly, out: &mut Vec<SymX>) {
    if let (Some(disc), Ok(neg_b), Ok(two_a)) = (
        bipoly_disc_quad(bp),
        bp.coeff(1).checked_neg(),
        bp.coeff(2).checked_scale(&Rat::from_i64(2)),
    ) {
        out.push(SymX::Quad {
            neg_b: neg_b.clone(),
            disc: disc.clone(),
            sign: -1,
            two_a: two_a.clone(),
        });
        out.push(SymX::Quad {
            neg_b,
            disc,
            sign: 1,
            two_a,
        });
    }
}

fn eval_sym_x_at_rat(sym: &SymX, p: &Rat) -> Option<QuadSurd> {
    match sym {
        SymX::Rat { num, den } => {
            let dv = den.eval_rat(p).ok()?;
            if dv.is_zero() {
                return None;
            }
            let nv = num.eval_rat(p).ok()?;
            Some(QuadSurd::from_rat(&nv.checked_div(&dv).ok()?))
        }
        SymX::Quad {
            neg_b,
            disc,
            sign,
            two_a,
        } => {
            let dv = two_a.eval_rat(p).ok()?;
            let disc_v = disc.eval_rat(p).ok()?;
            if dv.is_zero() || disc_v.is_negative() {
                return None;
            }
            let mut root = QuadSurd::from_sqrt_rat(&disc_v).ok()?;
            if *sign < 0 {
                root = root
                    .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
                    .ok()?;
            }
            let num = QuadSurd::from_rat(&neg_b.eval_rat(p).ok()?)
                .checked_add(&root)
                .ok()?;
            num.checked_div(&QuadSurd::from_rat(&dv)).ok()
        }
    }
}

fn sym_x_to_expr(sym: &SymX, param: &SymbolId) -> Result<Expr, Unsupported> {
    match sym {
        SymX::Rat { num, den } => {
            if let Ok((q, r)) = num.checked_div_rem(den)
                && r.is_zero()
            {
                return canon(&q.to_expr(param));
            }
            let raw = Expr::mul(vec![
                num.to_expr(param),
                Expr::pow(den.to_expr(param), Expr::int(-1)),
            ]);
            canon(&raw)
        }
        SymX::Quad {
            neg_b,
            disc,
            sign,
            two_a,
        } => {
            let sq = Expr::func(FuncKind::Sqrt, vec![disc.to_expr(param)]);
            let signed_sq = if *sign < 0 {
                Expr::mul(vec![Expr::int(-1), sq])
            } else {
                sq
            };
            let num = if neg_b.is_zero() {
                signed_sq
            } else {
                Expr::add(vec![neg_b.to_expr(param), signed_sq])
            };
            let raw = Expr::mul(vec![num, Expr::pow(two_a.to_expr(param), Expr::int(-1))]);
            canon(&raw)
        }
    }
}

/// Solves an open parameter cell using one exact rational sample `p_rat`.
pub(super) fn solve_open_cell(
    task: &SplitTask,
    candidates: &[SymX],
    p_rat: &Rat,
) -> Result<Option<Answer>, Unsupported> {
    let p_surd = QuadSurd::from_rat(p_rat);
    let Some(sol) = eval_task_set(task, &p_surd) else {
        return Ok(None);
    };
    if sol.is_empty() {
        return Ok(Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }));
    }
    let evaluated = eval_candidates_at(candidates, p_rat);
    let mut map_pt = |target: &RadNum| match_candidate(&evaluated, target, &task.param);
    real_set_to_branch_answer(task, &sol, &p_surd, &mut map_pt)
}

/// Solves a single exact boundary parameter value `p_val: QuadSurd`.
pub(super) fn solve_boundary_point(
    task: &SplitTask,
    p_val: &QuadSurd,
) -> Result<Option<(Answer, RealSet)>, Unsupported> {
    let Some(sol) = eval_task_set(task, p_val) else {
        return Ok(None);
    };
    if sol.is_empty() {
        return Ok(Some((
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            sol,
        )));
    }
    let mut map_pt = |target: &RadNum| {
        let Some(s) = target.as_surd() else {
            return Ok(None);
        };
        Ok(Some(canon(&s.to_expr())?))
    };
    let Some(ans) = real_set_to_branch_answer(task, &sol, p_val, &mut map_pt)? else {
        return Ok(None);
    };
    Ok(Some((ans, sol)))
}

fn eval_task_set(task: &SplitTask, p_val: &QuadSurd) -> Option<RealSet> {
    let x_dom_set = eval_var_dom(&task.x_dom, p_val)?;
    let exact_sol = eval_rel_atom(&task.rel, p_val)?;
    exact_sol.intersect(&x_dom_set)
}

fn eval_candidates_at<'a>(candidates: &'a [SymX], p_rat: &Rat) -> Vec<(QuadSurd, &'a SymX)> {
    let mut out: Vec<(QuadSurd, &'a SymX)> = Vec::new();
    for cand in candidates {
        if let Some(val) = eval_sym_x_at_rat(cand, p_rat)
            && !out
                .iter()
                .any(|(prev, _)| prev.cmp_real(&val).ok() == Some(Ordering::Equal))
        {
            out.push((val, cand));
        }
    }
    out
}

fn match_candidate(
    evaluated: &[(QuadSurd, &SymX)],
    target: &RadNum,
    param: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let Some(ts) = target.as_surd() else {
        return Ok(None);
    };
    for (val, sym) in evaluated {
        if val.cmp_real(ts).ok() == Some(Ordering::Equal) {
            return Ok(Some(sym_x_to_expr(sym, param)?));
        }
    }
    Ok(None)
}

/// Clipping a polynomial by a bound removes roots, never their multiplicities.
fn multiplicity(task: &SplitTask, point: &QuadSurd) -> Option<u8> {
    let (RadAbsExpr::Poly(l), RadAbsExpr::Poly(r)) = (&task.rel.lhs, &task.rel.rhs) else {
        return Some(1);
    };
    let p = bipoly_sub(l, r)?;
    if p.deg_x()? > 2 {
        return None;
    }
    if p.coeff(2).eval_surd(point).ok()?.is_zero() {
        return Some(1);
    }
    let double = bipoly_disc_quad(&p)?.eval_surd(point).ok()?.is_zero();
    Some(if double { 2 } else { 1 })
}

fn real_set_to_branch_answer<F>(
    task: &SplitTask,
    sol: &RealSet,
    point: &QuadSurd,
    map_pt: &mut F,
) -> Result<Option<Answer>, Unsupported>
where
    F: FnMut(&RadNum) -> Result<Option<Expr>, Unsupported>,
{
    let Some(card) = sol.card() else {
        return Ok(None);
    };
    if task.is_eq && matches!(card, Card::Finite(_)) {
        let Some(multiplicity) = multiplicity(task, point) else {
            return Ok(None);
        };
        let mut roots = Vec::with_capacity(sol.ivs.len());
        for iv in &sol.ivs {
            let RBound::Finite { val, .. } = &iv.lo else {
                return Ok(None);
            };
            let Some(expr) = map_pt(val)? else {
                return Ok(None);
            };
            roots.push(Root { expr, multiplicity });
        }
        return Ok(Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }));
    }
    let mut intervals = Vec::with_capacity(sol.ivs.len());
    for iv in &sol.ivs {
        let Some(lo) = map_rbound(&iv.lo, map_pt)? else {
            return Ok(None);
        };
        let Some(hi) = map_rbound(&iv.hi, map_pt)? else {
            return Ok(None);
        };
        intervals.push(Interval::new(lo, hi)?);
    }
    Ok(Some(Answer::IntervalSet {
        var: task.var.clone(),
        intervals,
    }))
}

fn map_rbound<F>(bound: &RBound, map_pt: &mut F) -> Result<Option<Bound>, Unsupported>
where
    F: FnMut(&RadNum) -> Result<Option<Expr>, Unsupported>,
{
    match bound {
        RBound::NegInf => Ok(Some(Bound::neg_inf())),
        RBound::PosInf => Ok(Some(Bound::pos_inf())),
        RBound::Finite { val, incl } => {
            let Some(e) = map_pt(val)? else {
                return Ok(None);
            };
            Ok(Some(if *incl {
                Bound::closed(e)
            } else {
                Bound::open(e)
            }))
        }
    }
}
