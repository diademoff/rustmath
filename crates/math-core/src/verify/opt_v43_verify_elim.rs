//! Independent TCB verifier for direct-substitution and linear-`y` elimination
//! constrained optimization.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::{diff, domain_check, eval, exact_eval, interval_roots};
use super::elim_ext::{verify_arith_geom_elim, verify_branch_factor_elim};
use super::multivar_cert::{decode_multivar_claim, witness_feasible};
use super::parse::{MultivarOpt, OptBounds, OptDomain, UnivarOpt, flip_rel};
use super::parse_mv::rat_to_expr;

/// Verifies elimination-based constrained multivariable optimization problems.
pub(super) fn verify_multivar_elim(mv: &MultivarOpt, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Some((val, env)) = decode_multivar_claim(mv, claimed, step_args) else {
        return false;
    };
    let expanded = expand_eval_where_derivs_mv(mv);
    if !witness_feasible(&expanded, &env, &val) {
        return false;
    }
    verify_direct_subst_elim(&expanded, &val, &env)
        || verify_linear_y_elim(&expanded, &val, &env)
        || verify_branch_factor_elim(&expanded, &val, &env)
        || verify_arith_geom_elim(&expanded, &val, &env)
}

fn expand_eval_where_derivs_mv(mv: &MultivarOpt) -> MultivarOpt {
    let eqs_raw: Vec<Expr> = mv.eqs.iter().map(expand_derivs_in).collect();
    let ineqs: Vec<Expr> = mv.ineqs.iter().map(expand_derivs_in).collect();
    let neqs: Vec<Expr> = mv.neqs.iter().map(expand_derivs_in).collect();
    let obj = expand_derivs_in(&mv.obj);
    let eqs = eqs_raw
        .iter()
        .enumerate()
        .filter(|(i, e)| !is_unused_tuple_label(e, *i, &eqs_raw, &ineqs, &neqs, &obj))
        .map(|(_, e)| e.clone())
        .collect();
    MultivarOpt {
        kind: mv.kind,
        vars: mv.vars.clone(),
        eqs,
        ineqs,
        neqs,
        obj,
    }
}

fn is_unused_tuple_label(
    eq: &Expr,
    idx: usize,
    eqs: &[Expr],
    ineqs: &[Expr],
    neqs: &[Expr],
    obj: &Expr,
) -> bool {
    if !is_tuple_assignment(eq) {
        return false;
    }
    let Expr::Rel(RelOp::Eq, l, _) = eq else {
        return false;
    };
    let Expr::Symbol(sym) = l.as_ref() else {
        return false;
    };
    !obj.free_symbols().contains(sym)
        && ineqs.iter().all(|e| !e.free_symbols().contains(sym))
        && neqs.iter().all(|e| !e.free_symbols().contains(sym))
        && eqs
            .iter()
            .enumerate()
            .all(|(j, e)| j == idx || !e.free_symbols().contains(sym))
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
        && let Ok(df) = diff::differentiate(body, v)
    {
        return domain_check::substitute_expr(&df, v, r);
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

/// Eliminates triangular equations `v = expr(...)` down to 1 variable, then calls `verify_univar_any`.
fn verify_direct_subst_elim(mv: &MultivarOpt, val: &Expr, env: &BTreeMap<SymbolId, Expr>) -> bool {
    let mut eqs: Vec<Expr> = mv
        .eqs
        .iter()
        .filter(|e| !is_tuple_assignment(e))
        .cloned()
        .collect();
    if eqs.is_empty() {
        return false;
    }
    let mut obj = mv.obj.clone();
    let mut ineqs = mv.ineqs.clone();
    eliminate_triangular(&mut eqs, &mut obj, &mut ineqs, &mv.vars);
    if !eqs.is_empty() {
        return false;
    }
    let syms = obj.free_symbols();
    if syms.len() != 1 {
        return false;
    }
    let Some(var) = syms.into_iter().next() else {
        return false;
    };
    let (Some(bounds), Some(w_pt)) = (collect_1d_bounds(&ineqs, &var), env.get(&var)) else {
        return false;
    };
    let opt = UnivarOpt {
        kind: mv.kind,
        var,
        domain: OptDomain::Interval(bounds),
        obj,
    };
    let arg_pts = mv.kind.is_arg().then(|| vec![w_pt.clone()]);
    super::verify_univar_any(&opt, val, w_pt, arg_pts.as_deref())
}

fn eliminate_triangular(
    eqs: &mut Vec<Expr>,
    obj: &mut Expr,
    ineqs: &mut [Expr],
    opt_vars: &[SymbolId],
) {
    for _ in 0..8 {
        let Some(pos) = (0..eqs.len())
            .find_map(|idx| extract_linear_def(&eqs[idx], opt_vars).map(|(s, r)| (idx, s, r)))
        else {
            break;
        };
        let (idx, sym, repl) = pos;
        eqs.remove(idx);
        *obj = domain_check::substitute_expr(obj, &sym, &repl);
        for e in eqs.iter_mut() {
            *e = domain_check::substitute_expr(e, &sym, &repl);
        }
        for r in ineqs.iter_mut() {
            *r = domain_check::substitute_expr(r, &sym, &repl);
        }
    }
}

pub(super) fn is_tuple_assignment(rel: &Expr) -> bool {
    matches!(
        rel,
        Expr::Rel(RelOp::Eq, l, r)
            if matches!(l.as_ref(), Expr::Symbol(_))
                && matches!(r.as_ref(), Expr::FuncCall { name, .. } if name.as_str() == "tuple_expr")
    )
}

pub(super) fn extract_linear_def(eq: &Expr, opt_vars: &[SymbolId]) -> Option<(SymbolId, Expr)> {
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

pub(super) fn solve_affine_for(res: &Expr, sym: &SymbolId) -> Option<Expr> {
    let f0 = domain_check::substitute_expr(res, sym, &Expr::int(0));
    let f1 = domain_check::substitute_expr(res, sym, &Expr::int(1));
    let slope = Expr::add(vec![f1, Expr::mul(vec![Expr::int(-1), f0.clone()])]);
    let check = Expr::add(vec![
        f0.clone(),
        Expr::mul(vec![slope.clone(), Expr::Symbol(sym.clone())]),
    ]);
    if !eval::eval_diff_is_zero(res, &check) || eval::eval_diff_is_zero(&slope, &Expr::int(0)) {
        return None;
    }
    Some(Expr::mul(vec![
        Expr::int(-1),
        f0,
        Expr::pow(slope, Expr::int(-1)),
    ]))
}

/// Verifies `max/min {g(x) + c*y | y <= u(x), y >= l(x)}` via exact elimination of `y`.
fn verify_linear_y_elim(mv: &MultivarOpt, val: &Expr, env: &BTreeMap<SymbolId, Expr>) -> bool {
    if mv.vars.len() != 2 || !mv.eqs.is_empty() || mv.ineqs.len() != 2 || !mv.neqs.is_empty() {
        return false;
    }
    for (elim, keep) in [(&mv.vars[1], &mv.vars[0]), (&mv.vars[0], &mv.vars[1])] {
        let Some(c_elim) = linear_coeff_independent(&mv.obj, elim).filter(|c| !c.is_zero()) else {
            continue;
        };
        let Some((lo_fn, hi_fn)) = extract_y_sandwich(&mv.ineqs, elim) else {
            continue;
        };
        let Some(bounds) = feasible_interval_from_le(&lo_fn, &hi_fn, keep) else {
            continue;
        };
        let chosen_y = if mv.kind.is_min() != c_elim.is_positive() {
            hi_fn
        } else {
            lo_fn
        };
        let reduced = domain_check::substitute_expr(&mv.obj, elim, &chosen_y);
        let Some(w_pt) = env.get(keep) else {
            continue;
        };
        let opt = UnivarOpt {
            kind: mv.kind,
            var: keep.clone(),
            domain: OptDomain::Interval(bounds),
            obj: reduced,
        };
        if super::verify_univar_any(&opt, val, w_pt, None) {
            return true;
        }
    }
    false
}

fn linear_coeff_independent(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    let f0 = domain_check::substitute_expr(expr, var, &Expr::int(0));
    let f1 = domain_check::substitute_expr(expr, var, &Expr::int(1));
    let diff = Expr::add(vec![f1, Expr::mul(vec![Expr::int(-1), f0.clone()])]);
    let c = exact_eval::constant_rational(&diff)?;
    let rebuilt = Expr::add(vec![
        f0,
        Expr::mul(vec![rat_to_expr(&c), Expr::Symbol(var.clone())]),
    ]);
    eval::eval_diff_is_zero(expr, &rebuilt).then_some(c)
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
        let c = linear_coeff_independent(&diff, y).filter(|v| !v.is_zero())?;
        let d0 = domain_check::substitute_expr(&diff, y, &Expr::int(0));
        let bound = Expr::mul(vec![rat_to_expr(&c.neg_val().checked_recip().ok()?), d0]);
        if matches!(op, RelOp::Le | RelOp::Lt) == c.is_positive() {
            hi = Some(bound);
        } else {
            lo = Some(bound);
        }
    }
    Some((lo?, hi?))
}

/// Extracts exact closed `[r1, r2]` where quadratic `hi_fn - lo_fn >= 0`.
pub(super) fn feasible_interval_from_le(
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
    let mut roots = interval_roots::roots_of(&poly)?;
    if roots.len() != 2 {
        return None;
    }
    roots.sort_by(|a, b| a.cmp_real(b).unwrap_or(core::cmp::Ordering::Equal));
    Some(OptBounds {
        lo: Some((roots[0].to_expr(), true)),
        hi: Some((roots[1].to_expr(), true)),
    })
}

pub(super) fn collect_1d_bounds(ineqs: &[Expr], var: &SymbolId) -> Option<OptBounds> {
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
