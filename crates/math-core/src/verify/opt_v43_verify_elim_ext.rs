//! Independent TCB verifier for factored-branch and linear-ratio progression
//! constrained elimination problems.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::poly::multivar::MultiPoly;

use super::super::{domain_check, exact_eval, rational_eval, trig_v43_interval_verify};
use super::elim_cert::{
    collect_1d_bounds, extract_linear_def, is_tuple_assignment, solve_affine_for,
};
use super::parse::{MultivarOpt, OptBounds, OptDomain, UnivarOpt};
use super::sturm_cert::{rational_bound_surd_on, rational_bounds};

/// Verifies factored zero-product constraint `(2-c)(b-c) = 0` systems.
pub(super) fn verify_branch_factor_elim(
    mv: &MultivarOpt,
    val: &Expr,
    env: &BTreeMap<SymbolId, Expr>,
) -> bool {
    let non_tuple: Vec<&Expr> = mv.eqs.iter().filter(|e| !is_tuple_assignment(e)).collect();
    if non_tuple.len() != 2 {
        return false;
    }
    let (mut s_def, mut factor_eq) = (None, None);
    for eq in non_tuple {
        if let Expr::Rel(RelOp::Eq, l, r) = eq
            && **l == mv.obj
        {
            s_def = Some(r.as_ref().clone());
        } else if let Expr::Rel(RelOp::Eq, l, r) = eq
            && **r == Expr::int(0)
            && let Expr::Mul(fs) = l.as_ref()
            && fs.len() == 2
        {
            factor_eq = Some((fs[0].clone(), fs[1].clone()));
        }
    }
    let (Some(obj_expr), Some((f1, f2))) = (s_def, factor_eq) else {
        return false;
    };
    [f1, f2].into_iter().all(|branch| {
        let mut sub_mv = mv.clone();
        sub_mv.obj = obj_expr.clone();
        sub_mv.eqs = vec![Expr::rel(RelOp::Eq, branch, Expr::int(0))];
        verify_branch_bound(&sub_mv, val, env)
    })
}

fn verify_branch_bound(mv: &MultivarOpt, val: &Expr, env: &BTreeMap<SymbolId, Expr>) -> bool {
    let Expr::Rel(RelOp::Eq, branch, _) = &mv.eqs[0] else {
        return false;
    };
    let Some(sym) = branch.free_symbols().into_iter().next() else {
        return false;
    };
    let Some(repl) = solve_affine_for(branch, &sym) else {
        return false;
    };
    let reduced = domain_check::substitute_expr(&mv.obj, &sym, &repl);
    if reduced.free_symbols().is_empty() {
        return const_respects_opt(&reduced, val, mv.kind.is_min());
    }
    let Some(var) = reduced.free_symbols().into_iter().next() else {
        return false;
    };
    let Some(bounds) = collect_1d_bounds(&mv.ineqs, &var) else {
        return false;
    };
    let opt = UnivarOpt {
        kind: mv.kind,
        var: var.clone(),
        domain: OptDomain::Interval(bounds.clone()),
        obj: reduced,
    };
    if env
        .get(&var)
        .is_some_and(|w| super::verify_univar_any(&opt, val, w, None))
    {
        return true;
    }
    verify_branch_unattained_bound(&opt, val, &bounds)
}

fn const_respects_opt(lhs: &Expr, val: &Expr, is_min: bool) -> bool {
    trig_v43_interval_verify::cmp_const_real(lhs, val).is_some_and(|o| {
        if is_min {
            o != core::cmp::Ordering::Less
        } else {
            o != core::cmp::Ordering::Greater
        }
    })
}

fn verify_branch_unattained_bound(opt: &UnivarOpt, val: &Expr, bounds: &OptBounds) -> bool {
    let (Some(surd), Some((lo, hi))) = (
        exact_eval::constant_expr_value(val),
        rational_bounds(bounds),
    ) else {
        return false;
    };
    rational_eval::univariate_fraction(&opt.obj, &Expr::int(0), &opt.var).is_some_and(|(n, d)| {
        rational_bound_surd_on(&n, &d, &surd, opt.kind.is_min(), lo.as_ref(), hi.as_ref())
    })
}

/// Verifies linear-ratio elimination under non-zero side guard.
pub(super) fn verify_arith_geom_elim(
    mv: &MultivarOpt,
    val: &Expr,
    env: &BTreeMap<SymbolId, Expr>,
) -> bool {
    if mv.vars.len() != 3 || mv.eqs.len() != 2 || mv.neqs.len() != 1 {
        return false;
    }
    let Some((mid_v, mid_repl)) = extract_linear_def(&mv.eqs[0], &[]) else {
        return false;
    };
    let Some((u, v, rem_lin)) = factor_prog_quadratic(&mv.eqs[1], &mv.neqs[0], &mid_v, &mid_repl)
    else {
        return false;
    };
    let Some(v_repl) = solve_affine_for(&rem_lin, &v) else {
        return false;
    };
    let obj_2 = domain_check::substitute_expr(
        &domain_check::substitute_expr(&mv.obj, &mid_v, &mid_repl),
        &v,
        &v_repl,
    );
    let Some(w_pt) = env.get(&u) else {
        return false;
    };
    let opt = UnivarOpt {
        kind: mv.kind,
        var: u,
        domain: OptDomain::Interval(OptBounds::default()),
        obj: obj_2,
    };
    super::verify_univar_any(&opt, val, w_pt, None)
}

fn factor_prog_quadratic(
    quad_eq: &Expr,
    neq_guard: &Expr,
    mid_v: &SymbolId,
    mid_repl: &Expr,
) -> Option<(SymbolId, SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, ql, qr) = domain_check::substitute_expr(quad_eq, mid_v, mid_repl)
    else {
        return None;
    };
    let q_res = Expr::add(vec![
        ql.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), qr.as_ref().clone()]),
    ]);
    let syms: Vec<SymbolId> = q_res.free_symbols().into_iter().collect();
    if syms.len() != 2 {
        return None;
    }
    let (u, v) = (syms[0].clone(), syms[1].clone());
    let qp = MultiPoly::from_expr(&q_res).ok()??;
    let factor = MultiPoly::var(u.clone())
        .checked_sub(&MultiPoly::var(v.clone()))
        .ok()?;
    let rem_lin = qp.exact_div(&factor).ok()??;
    let Expr::Rel(RelOp::Neq, nl, nr) = neq_guard else {
        return None;
    };
    if **nr != Expr::int(0) {
        return None;
    }
    let n_sub = domain_check::substitute_expr(nl, mid_v, mid_repl);
    let np = MultiPoly::from_expr(&n_sub).ok()??;
    np.exact_div(&factor)
        .ok()
        .flatten()
        .map(|_| (u, v, rem_lin.to_expr()))
}
