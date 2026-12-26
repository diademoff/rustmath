//! Part A parametric exponential equations & inequalities (`target_var = x`).
//!
//! Handles linear in `t = b^{c*x + d}`, product `(x - f(a))*b^{c*x + d} = 0`,
//! variable parameter base `a^x op c(a)`, and delegates quadratic/rational/`b^{|x|}`
//! cases to `exp_quad`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, Completeness, Expr, MathConst, MethodId, RelOp, Report, Root, Solution, SymbolId,
    Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::build::{
    RawBranch, finalize_conditional, finalize_uniform, interval_condition, linear_guard,
    point_condition,
};
use super::exp_atom::{find_const_exp_atom, replace_exp_with_t};
use super::exp_cells::{
    all_reals_or_id, answer_from_x_rel, lift_t_to_x, merge_exp_cells, no_sol, sample_in_rat_cell,
};
use super::exp_quad;
use super::roots::{certified_poly_roots, collect_rat_roots};
use super::util::{
    as_exact_rat, diff_expr, flip_op, make_log_expr, mp_to_uni, poly_ratio_expr, rat_to_expr,
    rel_holds,
};

/// Base specification for an exponential atom `base^(slope*x + shift)`.
#[derive(Clone, Debug)]
pub(super) struct ExpAtom {
    pub(super) base_expr: Expr,
    pub(super) base_gt_one: bool,
    pub(super) slope: Rat,
    pub(super) shift: Rat,
}

/// Attempts Part A parametric exponential solving for `target_var = var`.
pub(super) fn try_solve_exp(
    input: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::Rel(op, lhs, rhs) = input else {
        return Ok(None);
    };
    if let Some(res) = try_var_base_exp(input, *op, lhs, rhs, var, param) {
        return Ok(Some(res));
    }
    if *op == RelOp::Eq
        && let Some(res) = try_prod_with_exp(input, lhs, rhs, var, param)
    {
        return Ok(Some(res));
    }
    if let Some(res) = try_linear_exp(input, *op, lhs, rhs, var, param) {
        return Ok(Some(res));
    }
    Ok(exp_quad::try_quad_or_rat_exp(
        input, *op, lhs, rhs, var, param,
    ))
}

fn try_prod_with_exp(
    problem: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let prod = if rhs == &Expr::int(0) {
        lhs
    } else if lhs == &Expr::int(0) {
        rhs
    } else {
        return None;
    };
    let Expr::Mul(factors) = prod else {
        return None;
    };
    let mut alg_factors = Vec::new();
    let mut saw_exp = false;
    for f in factors {
        if is_positive_exp_factor(f, var) {
            saw_exp = true;
        } else {
            alg_factors.push(f.clone());
        }
    }
    if !saw_exp || alg_factors.is_empty() {
        return None;
    }
    let alg_expr = if alg_factors.len() == 1 {
        alg_factors.remove(0)
    } else {
        Expr::mul(alg_factors)
    };
    let mp = MultiPoly::from_expr(&alg_expr).ok()??;
    if mp.degree_in(var) != 1 {
        return None;
    }
    let coeffs = mp.coeffs_in(var);
    let c1 = mp_to_uni(coeffs.get(&1)?, param)?;
    let c0 = mp_to_uni(coeffs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    if c1.degree() != Some(0) {
        return None;
    }
    let root_e = poly_ratio_expr(&c0.checked_neg().ok()?, &c1, param)?;
    let ans = Answer::RootSet {
        roots: vec![Root {
            expr: root_e,
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    };
    finalize_uniform(problem, var, ans, MethodId::ParametricStandard)
}

fn is_positive_exp_factor(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Pow(b, e) = expr else {
        return false;
    };
    if !e.free_symbols().contains(var) {
        return false;
    }
    matches!(b.as_ref(), Expr::Const(MathConst::E))
        || as_exact_rat(b).is_some_and(|r| r.is_positive() && !r.is_one())
}

fn try_var_base_exp(
    problem: &Expr,
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let (eff_op, rhs_expr) =
        if matches_var_base_pow(lhs, param, var) && !rhs.free_symbols().contains(var) {
            (op, rhs)
        } else if matches_var_base_pow(rhs, param, var) && !lhs.free_symbols().contains(var) {
            (flip_op(op), lhs)
        } else {
            return None;
        };
    let (c_num_mp, c_den_mp) = extract_multivar_rational(rhs_expr).ok()??;
    let c_num = mp_to_uni(&c_num_mp, param)?;
    let c_den = mp_to_uni(&c_den_mp, param)?;
    let crit = collect_pos_var_base_crit(&c_num, &c_den)?;
    if crit.len() > 6 {
        return None;
    }
    let branches = build_var_base_branches(eff_op, &c_num, &c_den, &crit, var, param)?;
    finalize_conditional(problem, var, op == RelOp::Eq, branches)
}

fn collect_pos_var_base_crit(c_num: &UniPoly, c_den: &UniPoly) -> Option<Vec<Rat>> {
    let mut crit = vec![Rat::one()];
    for poly in [c_num, c_den] {
        for r in certified_poly_roots(poly)? {
            if !r.b().is_zero() {
                return None;
            }
            if r.a().is_positive() {
                crit.push(r.a().clone());
            }
        }
    }
    crit.sort();
    crit.dedup();
    Some(crit)
}

fn build_var_base_branches(
    eff_op: RelOp,
    c_num: &UniPoly,
    c_den: &UniPoly,
    crit: &[Rat],
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<RawBranch>> {
    let pos_guard = [linear_guard(param, RelOp::Gt, &Rat::zero())];
    let mut branches = Vec::new();
    for i in 0..=crit.len() {
        let (lo, hi, sample) = open_pos_cell(crit, i)?;
        let extra: &[_] = if i == 0 { &pos_guard } else { &[] };
        let cond = interval_condition(param, lo.map(|r| (r, false)), hi.map(|r| (r, false)), extra);
        let ans = eval_var_base_cell(eff_op, c_num, c_den, var, param, &sample, false)?;
        branches.push(RawBranch {
            condition: cond,
            answer: ans,
        });
        if i < crit.len() {
            let p_cond = point_condition(param, &crit[i], &[]);
            let p_ans = eval_var_base_cell(eff_op, c_num, c_den, var, param, &crit[i], true)?;
            branches.push(RawBranch {
                condition: p_cond,
                answer: p_ans,
            });
        }
    }
    Some(branches)
}

fn matches_var_base_pow(expr: &Expr, param: &SymbolId, var: &SymbolId) -> bool {
    matches!(
        expr,
        Expr::Pow(b, e) if b.as_ref() == &Expr::Symbol(param.clone())
            && e.as_ref() == &Expr::Symbol(var.clone())
    )
}

fn open_pos_cell(crit: &[Rat], i: usize) -> Option<(Option<&Rat>, Option<&Rat>, Rat)> {
    let two = Rat::from_i64(2);
    if i == 0 {
        let hi = &crit[0];
        let sample = hi.checked_div(&two).ok()?;
        return Some((None, Some(hi), sample));
    }
    if i == crit.len() {
        let lo = &crit[crit.len() - 1];
        let sample = lo.checked_add(&Rat::one()).ok()?;
        return Some((Some(lo), None, sample));
    }
    let (lo, hi) = (&crit[i - 1], &crit[i]);
    let sample = lo.checked_add(hi).ok()?.checked_div(&two).ok()?;
    Some((Some(lo), Some(hi), sample))
}

fn eval_var_base_cell(
    op: RelOp,
    c_num: &UniPoly,
    c_den: &UniPoly,
    var: &SymbolId,
    param: &SymbolId,
    sample: &Rat,
    at_point: bool,
) -> Option<Answer> {
    let den_v = c_den.eval_rat(sample).ok()?;
    if den_v.is_zero() {
        return Some(no_sol());
    }
    let c_val = c_num.eval_rat(sample).ok()?.checked_div(&den_v).ok()?;
    if sample.is_one() {
        let holds = rel_holds(op, Rat::one().cmp(&c_val));
        return Some(if holds {
            all_reals_or_id(op, var)
        } else {
            no_sol()
        });
    }
    if !c_val.is_positive() {
        return Some(if rel_holds(op, Ordering::Greater) {
            all_reals_or_id(op, var)
        } else {
            no_sol()
        });
    }
    let rhs_expr = if at_point {
        rat_to_expr(&c_val)
    } else {
        poly_ratio_expr(c_num, c_den, param)?
    };
    let base_expr = if at_point {
        rat_to_expr(sample)
    } else {
        Expr::Symbol(param.clone())
    };
    let log_val = make_log_expr(rhs_expr, &base_expr);
    let x_op = if *sample < Rat::one() {
        flip_op(op)
    } else {
        op
    };
    answer_from_x_rel(x_op, var, log_val)
}

fn try_linear_exp(
    problem: &Expr,
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    let diff = diff_expr(lhs, rhs);
    let atom = find_const_exp_atom(&diff, var)?;
    let t_sym = SymbolId::new("__exp_t");
    let replaced = replace_exp_with_t(&diff, var, &atom, &t_sym)?;
    if replaced.free_symbols().contains(var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&replaced).ok()??;
    if mp.degree_in(&t_sym) != 1 {
        return None;
    }
    let coeffs = mp.coeffs_in(&t_sym);
    let a_poly = mp_to_uni(coeffs.get(&1)?, param)?;
    let b_poly = mp_to_uni(coeffs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    let crit = collect_rat_roots(&[&a_poly, &b_poly])?;
    if crit.len() > 6 {
        return None;
    }
    solve_linear_exp_cells(problem, op, &atom, &a_poly, &b_poly, &crit, var, param)
}

#[allow(clippy::too_many_arguments)]
fn solve_linear_exp_cells(
    problem: &Expr,
    op: RelOp,
    atom: &ExpAtom,
    a_poly: &UniPoly,
    b_poly: &UniPoly,
    crit: &[Rat],
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(Solution, Report)> {
    if crit.is_empty() {
        let ans = eval_linear_exp_cell(op, atom, a_poly, b_poly, var, param, &Rat::zero(), false)?;
        let method = if op == RelOp::Eq {
            MethodId::ParametricStandard
        } else {
            MethodId::InequalityParametric
        };
        return finalize_uniform(problem, var, ans, method);
    }
    let mut open_ans = Vec::with_capacity(crit.len() + 1);
    let mut pt_ans = Vec::with_capacity(crit.len());
    for i in 0..=crit.len() {
        let s = sample_in_rat_cell(crit, i)?;
        open_ans.push(eval_linear_exp_cell(
            op, atom, a_poly, b_poly, var, param, &s, false,
        )?);
    }
    for c in crit {
        pt_ans.push(eval_linear_exp_cell(
            op, atom, a_poly, b_poly, var, param, c, true,
        )?);
    }
    let branches = merge_exp_cells(param, crit, &open_ans, &pt_ans);
    finalize_conditional(problem, var, op == RelOp::Eq, branches)
}

#[allow(clippy::too_many_arguments)]
fn eval_linear_exp_cell(
    op: RelOp,
    atom: &ExpAtom,
    a_poly: &UniPoly,
    b_poly: &UniPoly,
    var: &SymbolId,
    param: &SymbolId,
    sample: &Rat,
    at_point: bool,
) -> Option<Answer> {
    let av = a_poly.eval_rat(sample).ok()?;
    let bv = b_poly.eval_rat(sample).ok()?;
    if av.is_zero() {
        let holds = rel_holds(op, bv.cmp(&Rat::zero()));
        return Some(if holds {
            all_reals_or_id(op, var)
        } else {
            no_sol()
        });
    }
    let t_op = if av.is_negative() { flip_op(op) } else { op };
    let t_val = bv.neg_val().checked_div(&av).ok()?;
    if !t_val.is_positive() {
        return Some(if rel_holds(t_op, Ordering::Greater) {
            all_reals_or_id(op, var)
        } else {
            no_sol()
        });
    }
    let t_expr = if at_point {
        rat_to_expr(&t_val)
    } else {
        poly_ratio_expr(&b_poly.checked_neg().ok()?, a_poly, param)?
    };
    let (x_op, x_expr) = lift_t_to_x(t_op, t_expr, atom)?;
    answer_from_x_rel(x_op, var, x_expr)
}
