//! Family D1: Parametric 2x2 linear systems (Cramer + exact RREF at singular roots).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Condition, Expr, Guard, MethodId, Opts, RelOp, Report, Solution,
    SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;
use crate::verify::sturm_real_root_count;

use super::v43_param_ext_build::{RawBranch, finalize_conditional, finalize_uniform, linear_guard};
use super::v43_param_ext_sys_quad::try_solve_quad_sys2;
use super::v43_param_ext_util::{
    certified_uni_roots, clean_expr, diff_expr, mp_to_uni, poly_ratio_expr, rat_expr,
};

struct LinSys2 {
    vars: [SymbolId; 2],
    param: SymbolId,
    a: [[UniPoly; 2]; 2],
    b: [UniPoly; 2],
}

pub(super) fn try_solve_sys(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::System(eqs) = input else {
        return Ok(None);
    };
    if eqs.len() != 2 || !eqs.iter().all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _))) {
        return Ok(None);
    }
    let Some((vars, param)) = detect_sys_vars_and_param(input, opts) else {
        return Ok(None);
    };
    if let Some(sys) = extract_lin_sys2(eqs, &vars, &param)
        && let Some(res) = solve_lin_sys2(input, &sys)
    {
        return Ok(Some(res));
    }
    Ok(try_solve_quad_sys2(input, eqs, &vars, &param))
}

fn detect_sys_vars_and_param(input: &Expr, opts: &Opts) -> Option<([SymbolId; 2], SymbolId)> {
    let syms = input.free_symbols();
    if syms.len() != 3 {
        return None;
    }
    if let Some(sv) = opts.system_vars() {
        if sv.len() != 2 || sv[0] == sv[1] || !syms.contains(&sv[0]) || !syms.contains(&sv[1]) {
            return None;
        }
        let mut vars = [sv[0].clone(), sv[1].clone()];
        vars.sort();
        let param = syms.into_iter().find(|s| s != &vars[0] && s != &vars[1])?;
        return Some((vars, param));
    }
    if opts.target_var().is_some() {
        return None;
    }
    let (x, y) = (SymbolId::new("x"), SymbolId::new("y"));
    if !syms.contains(&x) || !syms.contains(&y) {
        return None;
    }
    let param = syms.into_iter().find(|s| s != &x && s != &y)?;
    if matches!(param.as_str(), "z" | "w") {
        return None;
    }
    Some(([x, y], param))
}

fn extract_lin_sys2(eqs: &[Expr], vars: &[SymbolId; 2], param: &SymbolId) -> Option<LinSys2> {
    let mut rows = Vec::with_capacity(2);
    let mut rhs = Vec::with_capacity(2);
    let mut has_param = false;
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let poly = eq_poly_clearing_param_den(l, r, vars)?;
        let (r_vec, b_u) = lin_row_polys(&poly, vars, param)?;
        if r_vec
            .iter()
            .chain(core::iter::once(&b_u))
            .any(|u| u.degree().is_some_and(|d| d >= 1))
        {
            has_param = true;
        }
        rows.push(r_vec);
        rhs.push(b_u);
    }
    if !has_param {
        return None;
    }
    Some(LinSys2 {
        vars: vars.clone(),
        param: param.clone(),
        a: [rows.remove(0), rows.remove(0)],
        b: [rhs.remove(0), rhs.remove(0)],
    })
}

fn eq_poly_clearing_param_den(l: &Expr, r: &Expr, vars: &[SymbolId; 2]) -> Option<MultiPoly> {
    let diff = diff_expr(l, r);
    if let Ok(Some(mp)) = MultiPoly::from_expr(&diff) {
        return Some(mp);
    }
    let (num, den) = extract_multivar_rational(&diff).ok()??;
    if den.degree_in(&vars[0]) == 0 && den.degree_in(&vars[1]) == 0 {
        Some(num)
    } else {
        None
    }
}

fn lin_row_polys(
    poly: &MultiPoly,
    vars: &[SymbolId; 2],
    param: &SymbolId,
) -> Option<([UniPoly; 2], UniPoly)> {
    let (v0, v1) = (&vars[0], &vars[1]);
    if poly.degree_in(v0) > 1 || poly.degree_in(v1) > 1 {
        return None;
    }
    for mon in poly.terms().keys() {
        if mon.get(v0).copied().unwrap_or(0) > 0 && mon.get(v1).copied().unwrap_or(0) > 0 {
            return None;
        }
    }
    let c0_map = poly.coeffs_in(v0);
    let a0 = mp_to_uni(c0_map.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
    let rem = c0_map.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let c1_map = rem.coeffs_in(v1);
    let a1 = mp_to_uni(c1_map.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
    let cst = mp_to_uni(c1_map.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    Some(([a0, a1], cst.checked_neg().ok()?))
}

fn solve_lin_sys2(problem: &Expr, sys: &LinSys2) -> Option<(Solution, Report)> {
    let det = sys.a[0][0]
        .checked_mul(&sys.a[1][1])
        .ok()?
        .checked_sub(&sys.a[0][1].checked_mul(&sys.a[1][0]).ok()?)
        .ok()?;
    let dx = sys.b[0]
        .checked_mul(&sys.a[1][1])
        .ok()?
        .checked_sub(&sys.a[0][1].checked_mul(&sys.b[1]).ok()?)
        .ok()?;
    let dy = sys.a[0][0]
        .checked_mul(&sys.b[1])
        .ok()?
        .checked_sub(&sys.b[0].checked_mul(&sys.a[1][0]).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let unique_ans = build_unique_sys_ans(&sys.vars, &sys.param, &det, &dx, &dy)?;
    if sturm_real_root_count(&det).ok()? == 0 {
        return finalize_uniform(
            problem,
            sys.vars.to_vec(),
            unique_ans,
            MethodId::SystemParametric,
        );
    }
    let roots = certified_uni_roots(&det)?;
    if roots.is_empty() || roots.len() > 6 {
        return None;
    }
    if roots.iter().all(|r| r.b().is_zero()) {
        return build_rat_det_branches(problem, sys, &roots, unique_ans);
    }
    build_irrat_det_branches(problem, sys, &det, &dx, &dy, &roots, unique_ans)
}

fn build_unique_sys_ans(
    vars: &[SymbolId; 2],
    param: &SymbolId,
    det: &UniPoly,
    dx: &UniPoly,
    dy: &UniPoly,
) -> Option<Answer> {
    let mut assignments = BTreeMap::new();
    assignments.insert(vars[0].clone(), poly_ratio_expr(dx, det, param)?);
    assignments.insert(vars[1].clone(), poly_ratio_expr(dy, det, param)?);
    Some(Answer::SystemSolution {
        assignments,
        free_vars: Vec::new(),
        completeness: Completeness::Complete,
    })
}

fn build_rat_det_branches(
    problem: &Expr,
    sys: &LinSys2,
    roots: &[QuadSurd],
    unique_ans: Answer,
) -> Option<(Solution, Report)> {
    let mut branches = Vec::with_capacity(roots.len() + 1);
    let neq_guards: Vec<Guard> = roots
        .iter()
        .map(|r| linear_guard(&sys.param, RelOp::Neq, r.a()))
        .collect();
    branches.push(RawBranch {
        condition: Condition::from_guards(neq_guards),
        answer: unique_ans,
        rule: "param_v43_quad_case",
    });
    for r in roots {
        let pt_ans = solve_numeric_2x2(sys, r.a())?;
        branches.push(RawBranch {
            condition: Condition::from_guards([linear_guard(&sys.param, RelOp::Eq, r.a())]),
            answer: pt_ans,
            rule: "param_v43_quad_case",
        });
    }
    finalize_conditional(
        problem,
        sys.vars.to_vec(),
        MethodId::SystemParametric,
        branches,
    )
}

fn build_irrat_det_branches(
    problem: &Expr,
    sys: &LinSys2,
    det: &UniPoly,
    dx: &UniPoly,
    dy: &UniPoly,
    roots: &[QuadSurd],
    unique_ans: Answer,
) -> Option<(Solution, Report)> {
    let all_inconsistent = roots.iter().all(|r| {
        let vx = dx.eval_surd(r).ok();
        let vy = dy.eval_surd(r).ok();
        vx.is_some_and(|v| !v.is_zero()) || vy.is_some_and(|v| !v.is_zero())
    });
    if !all_inconsistent {
        return None;
    }
    let det_e = clean_expr(det.monic().ok()?.to_expr(&sys.param));
    let branches = vec![
        RawBranch {
            condition: Condition::from_guards([Guard::non_zero(det_e.clone())]),
            answer: unique_ans,
            rule: "param_v43_quad_case",
        },
        RawBranch {
            condition: Condition::from_guards([Guard::zero(det_e)]),
            answer: Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            rule: "param_v43_quad_case",
        },
    ];
    finalize_conditional(
        problem,
        sys.vars.to_vec(),
        MethodId::SystemParametric,
        branches,
    )
}

fn solve_numeric_2x2(sys: &LinSys2, p_val: &Rat) -> Option<Answer> {
    let mut rows = [
        [
            sys.a[0][0].eval_rat(p_val).ok()?,
            sys.a[0][1].eval_rat(p_val).ok()?,
            sys.b[0].eval_rat(p_val).ok()?,
        ],
        [
            sys.a[1][0].eval_rat(p_val).ok()?,
            sys.a[1][1].eval_rat(p_val).ok()?,
            sys.b[1].eval_rat(p_val).ok()?,
        ],
    ];
    let pivots = rref_2x2(&mut rows)?;
    if rows
        .iter()
        .any(|row| row[0].is_zero() && row[1].is_zero() && !row[2].is_zero())
    {
        return Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    }
    build_rref_ans(&sys.vars, &rows, &pivots)
}

fn rref_2x2(rows: &mut [[Rat; 3]; 2]) -> Option<Vec<usize>> {
    let mut pivots = Vec::new();
    let mut rank = 0usize;
    for col in 0..2 {
        let Some(piv) = (rank..2).find(|&row| !rows[row][col].is_zero()) else {
            continue;
        };
        rows.swap(rank, piv);
        let div = rows[rank][col].clone();
        for cell in rows[rank].iter_mut().skip(col) {
            *cell = cell.checked_div(&div).ok()?;
        }
        for row in 0..2 {
            if row == rank || rows[row][col].is_zero() {
                continue;
            }
            let fac = rows[row][col].clone();
            for j in col..3 {
                let prod = fac.checked_mul(&rows[rank][j]).ok()?;
                rows[row][j] = rows[row][j].checked_sub(&prod).ok()?;
            }
        }
        pivots.push(col);
        rank += 1;
    }
    Some(pivots)
}

fn build_rref_ans(vars: &[SymbolId; 2], rows: &[[Rat; 3]; 2], pivots: &[usize]) -> Option<Answer> {
    let mut assignments = BTreeMap::new();
    let mut free_vars = Vec::new();
    for (col, v) in vars.iter().enumerate() {
        if !pivots.contains(&col) {
            free_vars.push(v.clone());
        }
    }
    for (row_idx, &pcol) in pivots.iter().enumerate() {
        let mut terms = Vec::new();
        if !rows[row_idx][2].is_zero() {
            terms.push(rat_expr(&rows[row_idx][2]));
        }
        for (other_col, ov) in vars.iter().enumerate() {
            if other_col != pcol && !rows[row_idx][other_col].is_zero() {
                let coeff = rows[row_idx][other_col].neg_val();
                terms.push(Expr::mul(vec![rat_expr(&coeff), Expr::Symbol(ov.clone())]));
            }
        }
        let rhs = match terms.len() {
            0 => Expr::int(0),
            1 => terms.remove(0),
            _ => Expr::add(terms),
        };
        assignments.insert(vars[pcol].clone(), clean_expr(rhs));
    }
    Some(Answer::SystemSolution {
        assignments,
        free_vars,
        completeness: Completeness::Complete,
    })
}
