//! Part A quadratic & biquadratic parametric trigonometric case-split solver (`target_var = x`).
#![forbid(unsafe_code)]

use crate::ast::{Answer, Domain, Expr, FuncKind, MethodId, RelOp, Report, Solution, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::build::{finalize_conditional, finalize_uniform};
use super::exp_cells::{merge_exp_cells, no_sol, sample_in_rat_cell};
use super::roots::{certified_poly_roots, exact_poly_sqrt};
use super::trig_angle::{LinAngle, fresh_k};
use super::trig_quad_lift::{
    find_primary_trig_atom, lift_trig_roots, replace_trig_linear, replace_trig_sq,
};
use super::util::{clean_expr, diff_expr, mp_to_uni, poly_ratio_expr, rat_to_expr};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TrigAtomKind {
    Sin,
    Cos,
    Tan,
    Cot,
    SinSq,
    CosSq,
}

pub(super) struct TrigQuadModel {
    pub(super) kind: TrigAtomKind,
    pub(super) angle: LinAngle,
    pub(super) a: UniPoly,
    pub(super) b: UniPoly,
    pub(super) c: UniPoly,
}

/// Attempts Part A quadratic/biquadratic trig equation case-split solving.
pub(super) fn try_trig_quad_split(
    problem: &Expr,
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    if op != RelOp::Eq {
        return None;
    }
    let diff = diff_expr(lhs, rhs);
    let model = extract_trig_quad(&diff, var, param)?;
    let disc = model
        .b
        .checked_mul(&model.b)
        .ok()?
        .checked_sub(
            &model
                .a
                .checked_mul(&model.c)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let sqrt_d = exact_poly_sqrt(&disc);
    let crit = collect_trig_quad_crit(&model, &disc)?;
    if crit.len() > 6 {
        return None;
    }
    solve_trig_quad_cells(problem, &model, &disc, sqrt_d.as_ref(), &crit, var, param)
}

fn solve_trig_quad_cells(
    problem: &Expr,
    model: &TrigQuadModel,
    disc: &UniPoly,
    sqrt_d: Option<&UniPoly>,
    crit: &[Rat],
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let k_sym = fresh_k(var, &Expr::Symbol(param.clone()));
    if crit.is_empty() {
        let ans =
            eval_trig_quad_cell(model, disc, sqrt_d, var, param, &k_sym, &Rat::zero(), false)?;
        return finalize_uniform(problem, var, ans, MethodId::TrigEquation);
    }
    let mut open_ans = Vec::with_capacity(crit.len() + 1);
    let mut pt_ans = Vec::with_capacity(crit.len());
    for i in 0..=crit.len() {
        let s = sample_in_rat_cell(crit, i)?;
        open_ans.push(eval_trig_quad_cell(
            model, disc, sqrt_d, var, param, &k_sym, &s, false,
        )?);
    }
    for c in crit {
        pt_ans.push(eval_trig_quad_cell(
            model, disc, sqrt_d, var, param, &k_sym, c, true,
        )?);
    }
    let branches = merge_exp_cells(param, crit, &open_ans, &pt_ans);
    finalize_conditional(problem, var, true, branches)
}

fn extract_trig_quad(diff: &Expr, var: &SymbolId, param: &SymbolId) -> Option<TrigQuadModel> {
    let (fk, angle) = find_primary_trig_atom(diff, var)?;
    let t_sym = SymbolId::new("__trig_t");
    if matches!(fk, FuncKind::Sin | FuncKind::Cos)
        && let Some(rw) = replace_trig_sq(diff, var, fk, &angle, &t_sym)
        && !rw.free_symbols().contains(var)
        && let Some(m) = build_model_from_poly(
            &rw,
            &t_sym,
            param,
            if fk == FuncKind::Sin {
                TrigAtomKind::SinSq
            } else {
                TrigAtomKind::CosSq
            },
            angle.clone(),
        )
    {
        return Some(m);
    }
    let rw = replace_trig_linear(diff, var, fk, &angle, &t_sym)?;
    if rw.free_symbols().contains(var) {
        return None;
    }
    let kind = match fk {
        FuncKind::Sin => TrigAtomKind::Sin,
        FuncKind::Cos => TrigAtomKind::Cos,
        FuncKind::Tan => TrigAtomKind::Tan,
        FuncKind::Cot => TrigAtomKind::Cot,
        _ => return None,
    };
    build_model_from_poly(&rw, &t_sym, param, kind, angle)
}

fn build_model_from_poly(
    rw: &Expr,
    t_sym: &SymbolId,
    param: &SymbolId,
    kind: TrigAtomKind,
    angle: LinAngle,
) -> Option<TrigQuadModel> {
    let mp = MultiPoly::from_expr(rw).ok()??;
    let deg = mp.degree_in(t_sym);
    if !(1..=2).contains(&deg) {
        return None;
    }
    let cs = mp.coeffs_in(t_sym);
    Some(TrigQuadModel {
        kind,
        angle,
        a: mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), param)?,
        b: mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?,
        c: mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?,
    })
}

fn collect_trig_quad_crit(m: &TrigQuadModel, disc: &UniPoly) -> Option<Vec<Rat>> {
    let mut polys = vec![m.a.clone(), m.b.clone(), m.c.clone(), disc.clone()];
    let bounds: &[i64] = match m.kind {
        TrigAtomKind::Sin | TrigAtomKind::Cos => &[-1, 0, 1],
        TrigAtomKind::SinSq | TrigAtomKind::CosSq => &[0, 1],
        TrigAtomKind::Tan | TrigAtomKind::Cot => &[],
    };
    for &bval in bounds {
        let bv = Rat::from_i64(bval);
        let bv2 = bv.checked_mul(&bv).ok()?;
        let at_b =
            m.a.checked_scale(&bv2)
                .ok()?
                .checked_add(&m.b.checked_scale(&bv).ok()?)
                .ok()?
                .checked_add(&m.c)
                .ok()?;
        polys.push(at_b);
    }
    let mut crit = Vec::new();
    for p in &polys {
        for r in certified_poly_roots(p)? {
            if !r.b().is_zero() {
                return None;
            }
            crit.push(r.a().clone());
        }
    }
    crit.sort();
    crit.dedup();
    Some(crit)
}

#[allow(clippy::too_many_arguments)]
fn eval_trig_quad_cell(
    m: &TrigQuadModel,
    disc: &UniPoly,
    sqrt_d: Option<&UniPoly>,
    var: &SymbolId,
    param: &SymbolId,
    k_sym: &SymbolId,
    sample: &Rat,
    at_point: bool,
) -> Option<Answer> {
    let av = m.a.eval_rat(sample).ok()?;
    let bv = m.b.eval_rat(sample).ok()?;
    let cv = m.c.eval_rat(sample).ok()?;
    if av.is_zero() {
        if bv.is_zero() {
            return Some(if cv.is_zero() {
                Answer::Identity(Domain::real())
            } else {
                no_sol()
            });
        }
        let tv = cv.neg_val().checked_div(&bv).ok()?;
        let te = if at_point {
            rat_to_expr(&tv)
        } else {
            poly_ratio_expr(&m.c.checked_neg().ok()?, &m.b, param)?
        };
        return lift_trig_roots(m, &[(QuadSurd::from_rat(&tv), te)], var, k_sym);
    }
    let dv = disc.eval_rat(sample).ok()?;
    if dv.is_negative() {
        return Some(no_sol());
    }
    let roots = trig_t_roots(m, disc, sqrt_d, param, sample, &av, &bv, &dv, at_point)?;
    lift_trig_roots(m, &roots, var, k_sym)
}

#[allow(clippy::too_many_arguments)]
fn trig_t_roots(
    m: &TrigQuadModel,
    disc: &UniPoly,
    sqrt_d: Option<&UniPoly>,
    param: &SymbolId,
    sample: &Rat,
    av: &Rat,
    bv: &Rat,
    dv: &Rat,
    at_point: bool,
) -> Option<Vec<(QuadSurd, Expr)>> {
    let two = Rat::from_i64(2);
    let two_a = av.checked_mul(&two).ok()?;
    let mid = bv.neg_val().checked_div(&two_a).ok()?;
    if dv.is_zero() {
        let e = if at_point {
            rat_to_expr(&mid)
        } else {
            poly_ratio_expr(
                &m.b.checked_neg().ok()?,
                &m.a.checked_scale(&two).ok()?,
                param,
            )?
        };
        return Some(vec![(QuadSurd::from_rat(&mid), e)]);
    }
    let sd = QuadSurd::from_sqrt_rat(dv).ok()?;
    let delta = sd.checked_div(&QuadSurd::from_rat(&two_a)).ok()?;
    let mid_s = QuadSurd::from_rat(&mid);
    let (v1, v2) = (
        mid_s.checked_sub(&delta).ok()?,
        mid_s.checked_add(&delta).ok()?,
    );
    let (e1, e2) = if at_point {
        (clean_expr(v1.to_expr()), clean_expr(v2.to_expr()))
    } else {
        sym_trig_t_roots(m, disc, sqrt_d, param, sample)?
    };
    Some(vec![(v1, e1), (v2, e2)])
}

fn sym_trig_t_roots(
    m: &TrigQuadModel,
    disc: &UniPoly,
    sqrt_d: Option<&UniPoly>,
    param: &SymbolId,
    sample: &Rat,
) -> Option<(Expr, Expr)> {
    let two = Rat::from_i64(2);
    let den = m.a.checked_scale(&two).ok()?;
    if let Some(q) = sqrt_d {
        let qv = q.eval_rat(sample).ok()?;
        let em = poly_ratio_expr(&m.b.checked_neg().ok()?.checked_sub(q).ok()?, &den, param)?;
        let ep = poly_ratio_expr(&m.b.checked_neg().ok()?.checked_add(q).ok()?, &den, param)?;
        return Some(if qv.is_negative() { (ep, em) } else { (em, ep) });
    }
    let sd_e = Expr::func(FuncKind::Sqrt, vec![disc.to_expr(param)]);
    let neg_b = m.b.checked_neg().ok()?.to_expr(param);
    let den_e = den.to_expr(param);
    let mk = |s: i64| {
        let n = Expr::add(vec![
            neg_b.clone(),
            Expr::mul(vec![Expr::int(s), sd_e.clone()]),
        ]);
        clean_expr(Expr::mul(vec![n, Expr::pow(den_e.clone(), Expr::int(-1))]))
    };
    Some((mk(-1), mk(1)))
}
