//! Constrained elimination solvers for `opt_v43`:
//! explicit/derivative-tangent substitution, linear-`y` elimination,
//! factored zero-product branches, and progression-ratio elimination.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;
use crate::verify::{domain_check_substitute, trig_v43_interval_verify};

use super::super::deriv_rules::differentiate;
use super::super::eval_point::substitute_many;
use super::helpers::{eval_clean, poly_roots_in_bounds, rat_to_expr};
use super::parse::{MultivarOpt, OptBounds, OptDomain, UnivarOpt, flip_rel};
use super::parse_mv::encode_mv_result;
use super::univar::solve_univar;

/// Solves elimination-reduced multivariable optimization problems.
pub(super) fn solve_multivar_elim(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    let expanded = expand_eval_where_derivs(mv);
    solve_direct_subst(&expanded)
        .or_else(|| solve_linear_y_elim(&expanded))
        .or_else(|| solve_branch_factor(&expanded))
        .or_else(|| solve_arith_geom_elim(&expanded))
}

fn expand_eval_where_derivs(mv: &MultivarOpt) -> MultivarOpt {
    MultivarOpt {
        kind: mv.kind,
        vars: mv.vars.clone(),
        eqs: mv.eqs.iter().map(expand_derivs_in).collect(),
        ineqs: mv.ineqs.iter().map(expand_derivs_in).collect(),
        neqs: mv.neqs.iter().map(expand_derivs_in).collect(),
        obj: expand_derivs_in(&mv.obj),
    }
}

fn expand_derivs_in(expr: &Expr) -> Expr {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && name.as_str() == "eval_where"
        && let [
            Expr::Deriv {
                body,
                var: Some(v),
                order: 1,
            },
            Expr::Rel(RelOp::Eq, l, r),
        ] = args.as_slice()
        && **l == Expr::Symbol(v.clone())
        && let Ok((df, _)) = differentiate(body, v)
    {
        return domain_check_substitute(&df, v, r);
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(expand_derivs_in).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(expand_derivs_in).collect()),
        Expr::Pow(b, e) => Expr::pow(expand_derivs_in(b), expand_derivs_in(e)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(expand_derivs_in).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, expand_derivs_in(l), expand_derivs_in(r)),
        Expr::System(xs) => Expr::system(xs.iter().map(expand_derivs_in).collect()),
        other => other.clone(),
    }
}

fn solve_direct_subst(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    let mut eqs: Vec<Expr> = mv
        .eqs
        .iter()
        .filter(|e| !is_tuple_assign(e))
        .cloned()
        .collect();
    if eqs.is_empty() {
        return None;
    }
    let (mut obj, mut ineqs, mut chain) = (mv.obj.clone(), mv.ineqs.clone(), Vec::new());
    for _ in 0..8 {
        let Some((idx, sym, repl)) = (0..eqs.len())
            .find_map(|i| extract_linear_def(&eqs[i], &mv.vars).map(|(s, r)| (i, s, r)))
        else {
            break;
        };
        eqs.remove(idx);
        chain.push((sym.clone(), repl.clone()));
        obj = domain_check_substitute(&obj, &sym, &repl);
        eqs = eqs
            .into_iter()
            .map(|e| domain_check_substitute(&e, &sym, &repl))
            .collect();
        ineqs = ineqs
            .into_iter()
            .map(|e| domain_check_substitute(&e, &sym, &repl))
            .collect();
    }
    if !eqs.is_empty() || obj.free_symbols().len() != 1 {
        return None;
    }
    let var = obj.free_symbols().into_iter().next()?;
    let bounds = collect_1d_bounds(&ineqs, &var)?;
    let solved = solve_univar(&UnivarOpt {
        kind: mv.kind,
        var: var.clone(),
        domain: OptDomain::Interval(bounds),
        obj,
    })?;
    let mut env = BTreeMap::new();
    env.insert(var, solved.pts.first()?.clone());
    for (sym, repl) in chain.into_iter().rev() {
        let v = eval_clean(&substitute_many(&repl, &env));
        env.insert(sym, v);
    }
    encode_mv_result(mv, solved.val, &env, Vec::new())
}

fn is_tuple_assign(rel: &Expr) -> bool {
    matches!(
        rel,
        Expr::Rel(RelOp::Eq, l, r)
            if matches!(l.as_ref(), Expr::Symbol(_))
                && matches!(r.as_ref(), Expr::FuncCall { name, .. } if name.as_str() == "tuple_expr")
    )
}

fn extract_linear_def(eq: &Expr, opt_vars: &[SymbolId]) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Expr::Symbol(s) = l.as_ref()
        && !r.free_symbols().contains(s)
        && (!opt_vars.contains(s) || opt_vars.len() > 1)
    {
        return Some((s.clone(), r.as_ref().clone()));
    }
    if let Expr::Symbol(s) = r.as_ref()
        && !l.free_symbols().contains(s)
        && (!opt_vars.contains(s) || opt_vars.len() > 1)
    {
        return Some((s.clone(), l.as_ref().clone()));
    }
    let res = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    for sym in res.free_symbols() {
        if !opt_vars.contains(&sym)
            && let Some(sol) = solve_affine_for(&res, &sym)
        {
            return Some((sym, sol));
        }
    }
    None
}

fn solve_affine_for(res: &Expr, sym: &SymbolId) -> Option<Expr> {
    let f0 = domain_check_substitute(res, sym, &Expr::int(0));
    let f1 = domain_check_substitute(res, sym, &Expr::int(1));
    let slope = Expr::add(vec![f1, Expr::mul(vec![Expr::int(-1), f0.clone()])]);
    if slope.free_symbols().contains(sym) || f0.free_symbols().contains(sym) {
        return None;
    }
    Some(Expr::mul(vec![
        Expr::int(-1),
        f0,
        Expr::pow(slope, Expr::int(-1)),
    ]))
}

fn solve_linear_y_elim(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if mv.vars.len() != 2 || !mv.eqs.is_empty() || mv.ineqs.len() != 2 || !mv.neqs.is_empty() {
        return None;
    }
    for (elim, keep) in [(&mv.vars[1], &mv.vars[0]), (&mv.vars[0], &mv.vars[1])] {
        let Some(c) = linear_coeff_indep(&mv.obj, elim).filter(|v| !v.is_zero()) else {
            continue;
        };
        let Some((lo_fn, hi_fn)) = extract_y_sandwich(&mv.ineqs, elim) else {
            continue;
        };
        let Some(bounds) = feasible_quad_interval(&lo_fn, &hi_fn, keep) else {
            continue;
        };
        let chosen = if mv.kind.is_min() != c.is_positive() {
            hi_fn
        } else {
            lo_fn
        };
        let reduced = domain_check_substitute(&mv.obj, elim, &chosen);
        let Some(solved) = solve_univar(&UnivarOpt {
            kind: mv.kind,
            var: keep.clone(),
            domain: OptDomain::Interval(bounds),
            obj: reduced,
        }) else {
            continue;
        };
        let x_star = solved.pts.first()?.clone();
        let y_star = eval_clean(&domain_check_substitute(&chosen, keep, &x_star));
        let mut env = BTreeMap::new();
        env.insert(keep.clone(), x_star);
        env.insert(elim.clone(), y_star);
        return encode_mv_result(mv, solved.val, &env, Vec::new());
    }
    None
}

fn linear_coeff_indep(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    let p = MultiPoly::from_expr(expr).ok()??;
    let mut c = Rat::zero();
    for (m, coeff) in p.terms() {
        let d = m.get(var).copied().unwrap_or(0);
        if d > 1 || (d == 1 && m.len() > 1) {
            return None;
        }
        if d == 1 {
            c = c.checked_add(coeff).ok()?;
        }
    }
    Some(c)
}

fn extract_y_sandwich(ineqs: &[Expr], y: &SymbolId) -> Option<(Expr, Expr)> {
    let (mut lo, mut hi) = (None, None);
    for r in ineqs {
        let Expr::Rel(op, l, rhs) = r else {
            return None;
        };
        let diff = Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()]),
        ]);
        let c = linear_coeff_indep(&diff, y).filter(|v| !v.is_zero())?;
        let d0 = domain_check_substitute(&diff, y, &Expr::int(0));
        let bound = Expr::mul(vec![rat_to_expr(&c.neg_val().checked_recip().ok()?), d0]);
        if matches!(op, RelOp::Le | RelOp::Lt) == c.is_positive() {
            hi = Some(bound);
        } else {
            lo = Some(bound);
        }
    }
    Some((lo?, hi?))
}

/// Extracts exact closed `[r1, r2]` where concave quadratic `hi_fn - lo_fn >= 0`.
pub(super) fn feasible_quad_interval(
    lo_fn: &Expr,
    hi_fn: &Expr,
    x: &SymbolId,
) -> Option<OptBounds> {
    let gap = Expr::add(vec![
        hi_fn.clone(),
        Expr::mul(vec![Expr::int(-1), lo_fn.clone()]),
    ]);
    let poly = UniPoly::from_expr(&gap, x).ok()??;
    if poly.degree() != Some(2) || !poly.leading_coeff()?.is_negative() {
        return None;
    }
    let mut roots = poly_roots_in_bounds(&poly, &OptBounds::default())?;
    if roots.len() != 2 {
        return None;
    }
    if trig_v43_interval_verify::cmp_const_real(&roots[0], &roots[1]) == Some(Ordering::Greater) {
        roots.swap(0, 1);
    }
    Some(OptBounds {
        lo: Some((roots[0].clone(), true)),
        hi: Some((roots[1].clone(), true)),
    })
}

fn solve_branch_factor(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    let non_tuple: Vec<&Expr> = mv.eqs.iter().filter(|e| !is_tuple_assign(e)).collect();
    if non_tuple.len() != 2 {
        return None;
    }
    let (mut s_def, mut factors) = (None, None);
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
            factors = Some((fs[0].clone(), fs[1].clone()));
        }
    }
    let (obj_expr, (f1, f2)) = (s_def?, factors?);
    let mut best: Option<(Expr, BTreeMap<SymbolId, Expr>)> = None;
    for branch in [f1, f2] {
        let Some((val, env)) = solve_one_branch(mv, &obj_expr, &branch) else {
            continue;
        };
        let better = best.as_ref().is_none_or(|(bv, _)| {
            let ord = trig_v43_interval_verify::cmp_const_real(&val, bv);
            if mv.kind.is_min() {
                ord == Some(Ordering::Less)
            } else {
                ord == Some(Ordering::Greater)
            }
        });
        if better {
            best = Some((val, env));
        }
    }
    let (val, env) = best?;
    encode_mv_result(mv, val, &env, Vec::new())
}

fn solve_one_branch(
    mv: &MultivarOpt,
    obj_expr: &Expr,
    branch: &Expr,
) -> Option<(Expr, BTreeMap<SymbolId, Expr>)> {
    let sym = branch.free_symbols().into_iter().next()?;
    let repl = solve_affine_for(branch, &sym)?;
    let reduced = domain_check_substitute(obj_expr, &sym, &repl);
    let var = reduced.free_symbols().into_iter().next()?;
    let bounds = collect_1d_bounds(&mv.ineqs, &var)?;
    let solved = solve_univar(&UnivarOpt {
        kind: mv.kind,
        var: var.clone(),
        domain: OptDomain::Interval(bounds),
        obj: reduced,
    })?;
    let mut env = BTreeMap::new();
    env.insert(var, solved.pts.first()?.clone());
    env.insert(sym, eval_clean(&substitute_many(&repl, &env)));
    if let Expr::Symbol(obj_sym) = &mv.obj {
        env.insert(obj_sym.clone(), solved.val.clone());
    }
    Some((solved.val, env))
}

fn solve_arith_geom_elim(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if mv.vars.len() != 3 || mv.eqs.len() != 2 || mv.neqs.len() != 1 {
        return None;
    }
    let (mid_v, mid_repl) = extract_linear_def(&mv.eqs[0], &[])?;
    let Expr::Rel(RelOp::Eq, ql, qr) = domain_check_substitute(&mv.eqs[1], &mid_v, &mid_repl)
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
    let (u, v) = (&syms[0], &syms[1]);
    let qp = MultiPoly::from_expr(&q_res).ok()??;
    let factor = MultiPoly::var(u.clone())
        .checked_sub(&MultiPoly::var(v.clone()))
        .ok()?;
    let rem_lin = qp.exact_div(&factor).ok()??;
    let v_repl = solve_affine_for(&rem_lin.to_expr(), v)?;
    let obj_2 = domain_check_substitute(
        &domain_check_substitute(&mv.obj, &mid_v, &mid_repl),
        v,
        &v_repl,
    );
    let solved = solve_univar(&UnivarOpt {
        kind: mv.kind,
        var: u.clone(),
        domain: OptDomain::Interval(OptBounds::default()),
        obj: obj_2,
    })?;
    let mut env = BTreeMap::new();
    env.insert(u.clone(), solved.pts.first()?.clone());
    env.insert(v.clone(), eval_clean(&substitute_many(&v_repl, &env)));
    env.insert(mid_v, eval_clean(&substitute_many(&mid_repl, &env)));
    encode_mv_result(mv, solved.val, &env, Vec::new())
}

fn collect_1d_bounds(ineqs: &[Expr], var: &SymbolId) -> Option<OptBounds> {
    let mut bounds = OptBounds::default();
    for rel in ineqs {
        let Expr::Rel(op, l, r) = rel else {
            return None;
        };
        let (val, eff) = match (l.as_ref(), r.as_ref()) {
            (Expr::Symbol(s), c) if s == var && c.free_symbols().is_empty() => (c, *op),
            (c, Expr::Symbol(s)) if s == var && c.free_symbols().is_empty() => (c, flip_rel(*op)),
            _ => return None,
        };
        let closed = matches!(eff, RelOp::Ge | RelOp::Le);
        match eff {
            RelOp::Gt | RelOp::Ge => bounds.lo = Some((val.clone(), closed)),
            RelOp::Lt | RelOp::Le => bounds.hi = Some((val.clone(), closed)),
            _ => return None,
        }
    }
    Some(bounds)
}
