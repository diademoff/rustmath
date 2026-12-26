//! Quadratic, rational, and `b^{|x|}` Part A parametric exponential solvers (`target_var = x`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Answer, Expr, FuncKind, MethodId, RelOp, Report, Solution, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::build::{finalize_conditional, finalize_uniform};
use super::exp_atom::{
    extract_const_t_poles, find_abs_exp_base, find_const_exp_atom, replace_abs_exp,
    replace_exp_with_t,
};
use super::exp_cells::{
    all_reals_or_id, answer_from_x_rel, lift_t_to_x, merge_exp_cells, no_sol, sample_in_rat_cell,
};
use super::exp_lift::{lift_eq_roots, lift_ineq_roots};
use super::exp_split::ExpAtom;
use super::roots::{certified_poly_roots, exact_poly_sqrt};
use super::util::{
    clean_expr, diff_expr, flip_op, mp_to_uni, poly_ratio_expr, rat_to_expr, rel_holds,
};

pub(super) struct QuadExpModel {
    pub(super) op: RelOp,
    pub(super) atom: ExpAtom,
    pub(super) a: UniPoly,
    pub(super) b: UniPoly,
    pub(super) c: UniPoly,
    pub(super) poles: Vec<Rat>,
    pub(super) abs_x: bool,
}

/// Attempts quadratic/rational exponential or `b^{|x|}` Part A case-split solving.
pub(super) fn try_quad_or_rat_exp(
    problem: &Expr,
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let diff = diff_expr(lhs, rhs);
    if let Some(res) = try_abs_exp_quad(problem, op, &diff, var, param) {
        return Some(res);
    }
    let atom = find_const_exp_atom(&diff, var)?;
    let t_sym = SymbolId::new("__exp_t");
    let replaced = replace_exp_with_t(&diff, var, &atom, &t_sym)?;
    if replaced.free_symbols().contains(var) {
        return None;
    }
    let (num_mp, den_mp) = extract_multivar_rational(&replaced).ok()??;
    if num_mp.degree_in(&t_sym) > 2 || den_mp.degree_in(&t_sym) > 2 || num_mp.degree_in(&t_sym) < 1
    {
        return None;
    }
    let poles = extract_const_t_poles(&den_mp, &t_sym)?;
    if !poles.is_empty() && op != RelOp::Eq {
        return None;
    }
    let cs = num_mp.coeffs_in(&t_sym);
    let model = QuadExpModel {
        op,
        atom,
        a: mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), param)?,
        b: mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?,
        c: mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?,
        poles,
        abs_x: false,
    };
    solve_quad_model(problem, &model, var, param)
}

fn try_abs_exp_quad(
    problem: &Expr,
    op: RelOp,
    diff: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    if op != RelOp::Eq {
        return None;
    }
    let base = find_abs_exp_base(diff, var)?;
    let t_sym = SymbolId::new("__exp_t");
    let replaced = replace_abs_exp(diff, var, &base, &t_sym)?;
    if replaced.free_symbols().contains(var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&replaced).ok()??;
    if mp.degree_in(&t_sym) != 2 {
        return None;
    }
    let cs = mp.coeffs_in(&t_sym);
    let atom = ExpAtom {
        base_expr: rat_to_expr(&base),
        base_gt_one: base > Rat::one(),
        slope: Rat::one(),
        shift: Rat::zero(),
    };
    let model = QuadExpModel {
        op,
        atom,
        a: mp_to_uni(cs.get(&2)?, param)?,
        b: mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?,
        c: mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?,
        poles: Vec::new(),
        abs_x: true,
    };
    solve_quad_model(problem, &model, var, param)
}

fn solve_quad_model(
    problem: &Expr,
    m: &QuadExpModel,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let disc = quad_disc_uni(&m.a, &m.b, &m.c)?;
    let sqrt_disc = exact_poly_sqrt(&disc);
    let crit = collect_quad_crit(m, &disc)?;
    if crit.len() > 6 {
        return None;
    }
    if crit.is_empty() {
        let ans = eval_quad_cell(
            m,
            &disc,
            sqrt_disc.as_ref(),
            var,
            param,
            &Rat::zero(),
            false,
        )?;
        let method = if m.op == RelOp::Eq {
            MethodId::ParametricStandard
        } else {
            MethodId::InequalityParametric
        };
        return finalize_uniform(problem, var, ans, method);
    }
    solve_quad_cells(problem, m, &disc, sqrt_disc.as_ref(), &crit, var, param)
}

fn solve_quad_cells(
    problem: &Expr,
    m: &QuadExpModel,
    disc: &UniPoly,
    sqrt_disc: Option<&UniPoly>,
    crit: &[Rat],
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let mut open_ans = Vec::with_capacity(crit.len() + 1);
    let mut pt_ans = Vec::with_capacity(crit.len());
    for i in 0..=crit.len() {
        let s = sample_in_rat_cell(crit, i)?;
        open_ans.push(eval_quad_cell(m, disc, sqrt_disc, var, param, &s, false)?);
    }
    for c in crit {
        pt_ans.push(eval_quad_cell(m, disc, sqrt_disc, var, param, c, true)?);
    }
    let branches = merge_exp_cells(param, crit, &open_ans, &pt_ans);
    finalize_conditional(problem, var, m.op == RelOp::Eq, branches)
}

fn quad_disc_uni(a: &UniPoly, b: &UniPoly, c: &UniPoly) -> Option<UniPoly> {
    let four_ac = a
        .checked_mul(c)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    b.checked_mul(b).ok()?.checked_sub(&four_ac).ok()
}

fn collect_quad_crit(m: &QuadExpModel, disc: &UniPoly) -> Option<Vec<Rat>> {
    let mut polys = vec![m.a.clone(), m.b.clone(), m.c.clone(), disc.clone()];
    if m.abs_x {
        polys.push(m.a.checked_add(&m.b).ok()?.checked_add(&m.c).ok()?);
    }
    for p in &m.poles {
        let p2 = p.checked_mul(p).ok()?;
        let at_p =
            m.a.checked_scale(&p2)
                .ok()?
                .checked_add(&m.b.checked_scale(p).ok()?)
                .ok()?
                .checked_add(&m.c)
                .ok()?;
        polys.push(at_p);
    }
    let mut crit = Vec::new();
    for poly in &polys {
        for r in certified_poly_roots(poly)? {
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

fn eval_quad_cell(
    m: &QuadExpModel,
    disc: &UniPoly,
    sqrt_disc: Option<&UniPoly>,
    var: &SymbolId,
    param: &SymbolId,
    sample: &Rat,
    at_point: bool,
) -> Option<Answer> {
    let av = m.a.eval_rat(sample).ok()?;
    let bv = m.b.eval_rat(sample).ok()?;
    let cv = m.c.eval_rat(sample).ok()?;
    if av.is_zero() {
        return eval_degen_linear(m, &bv, &cv, var, param, at_point);
    }
    let dv = disc.eval_rat(sample).ok()?;
    if dv.is_negative() {
        return Some(if rel_holds(m.op, av.cmp(&Rat::zero())) {
            all_reals_or_id(m.op, var)
        } else {
            no_sol()
        });
    }
    let roots = compute_t_roots(m, disc, sqrt_disc, param, sample, &av, &bv, &dv, at_point)?;
    if m.op == RelOp::Eq {
        return lift_eq_roots(m, &roots);
    }
    lift_ineq_roots(m, &av, &roots, var)
}

fn eval_degen_linear(
    m: &QuadExpModel,
    bv: &Rat,
    cv: &Rat,
    var: &SymbolId,
    param: &SymbolId,
    at_point: bool,
) -> Option<Answer> {
    if bv.is_zero() {
        return Some(if rel_holds(m.op, cv.cmp(&Rat::zero())) {
            all_reals_or_id(m.op, var)
        } else {
            no_sol()
        });
    }
    let t_val = cv.neg_val().checked_div(bv).ok()?;
    let valid_t = if m.abs_x {
        t_val >= Rat::one()
    } else {
        t_val.is_positive()
    };
    let t_expr = if at_point {
        rat_to_expr(&t_val)
    } else {
        poly_ratio_expr(&m.c.checked_neg().ok()?, &m.b, param)?
    };
    if m.op == RelOp::Eq {
        if !valid_t || m.poles.contains(&t_val) {
            return Some(no_sol());
        }
        return lift_eq_roots(m, &[(QuadSurd::from_rat(&t_val), t_expr)]);
    }
    let t_op = if bv.is_negative() {
        flip_op(m.op)
    } else {
        m.op
    };
    if !t_val.is_positive() {
        return Some(if rel_holds(t_op, Ordering::Greater) {
            all_reals_or_id(m.op, var)
        } else {
            no_sol()
        });
    }
    let (x_op, x_expr) = lift_t_to_x(t_op, t_expr, &m.atom)?;
    answer_from_x_rel(x_op, var, x_expr)
}

#[allow(clippy::too_many_arguments)]
fn compute_t_roots(
    m: &QuadExpModel,
    disc: &UniPoly,
    sqrt_disc: Option<&UniPoly>,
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
        let expr = if at_point {
            rat_to_expr(&mid)
        } else {
            poly_ratio_expr(
                &m.b.checked_neg().ok()?,
                &m.a.checked_scale(&two).ok()?,
                param,
            )?
        };
        return Some(vec![(QuadSurd::from_rat(&mid), expr)]);
    }
    let sd_val = QuadSurd::from_sqrt_rat(dv).ok()?;
    let delta = sd_val.checked_div(&QuadSurd::from_rat(&two_a)).ok()?;
    let mid_s = QuadSurd::from_rat(&mid);
    let (v_lo, v_hi) = if two_a.is_positive() {
        (
            mid_s.checked_sub(&delta).ok()?,
            mid_s.checked_add(&delta).ok()?,
        )
    } else {
        (
            mid_s.checked_add(&delta).ok()?,
            mid_s.checked_sub(&delta).ok()?,
        )
    };
    let (e_lo, e_hi) = if at_point {
        (clean_expr(v_lo.to_expr()), clean_expr(v_hi.to_expr()))
    } else {
        symbolic_quad_t_roots(m, disc, sqrt_disc, param, sample, av)?
    };
    Some(vec![(v_lo, e_lo), (v_hi, e_hi)])
}

fn symbolic_quad_t_roots(
    m: &QuadExpModel,
    disc: &UniPoly,
    sqrt_disc: Option<&UniPoly>,
    param: &SymbolId,
    sample: &Rat,
    av: &Rat,
) -> Option<(Expr, Expr)> {
    let two = Rat::from_i64(2);
    let den = m.a.checked_scale(&two).ok()?;
    if let Some(q) = sqrt_disc {
        let qv = q.eval_rat(sample).ok()?;
        let sign_flip = qv.is_negative() ^ av.is_negative();
        let em = poly_ratio_expr(&m.b.checked_neg().ok()?.checked_sub(q).ok()?, &den, param)?;
        let ep = poly_ratio_expr(&m.b.checked_neg().ok()?.checked_add(q).ok()?, &den, param)?;
        return Some(if sign_flip { (ep, em) } else { (em, ep) });
    }
    let sd_e = Expr::func(FuncKind::Sqrt, vec![disc.to_expr(param)]);
    let neg_b = m.b.checked_neg().ok()?.to_expr(param);
    let den_e = den.to_expr(param);
    let mk = |sgn: i64| {
        let num = Expr::add(vec![
            neg_b.clone(),
            Expr::mul(vec![Expr::int(sgn), sd_e.clone()]),
        ]);
        clean_expr(Expr::mul(vec![
            num,
            Expr::pow(den_e.clone(), Expr::int(-1)),
        ]))
    };
    Some(if av.is_positive() {
        (mk(-1), mk(1))
    } else {
        (mk(1), mk(-1))
    })
}
