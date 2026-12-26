//! Single-atom logarithmic substitution solver `u = log_B(G(x))` for `v43_lograd`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, MethodId, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::super::poly_extract::rat_expr;
use super::dom::{RawSet, build_cells_from_crits};
use super::log::{collect_endpoints, has_var_log, invert_log_eq};
use super::log_quad::{try_homogeneous_two_log, try_poly_coeff_log_quad};
use super::norm::{exact_const_log_ratio, expr_same, log_arg_base, presimplify};
use super::poly::{flatten_mul, mul_expr};
use super::solve_sub;

/// Attempts log substitution, homogeneous two-log reduction, or poly-coeff quadratic in `u`.
pub(super) fn try_solve_log_sub(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<(RawSet, &'static str, MethodId)> {
    if !has_var_log(left, var) && !has_var_log(right, var) {
        return None;
    }
    let (rule, method) = if op == RelOp::Eq {
        ("log_eq_exponentiate", MethodId::LogarithmicEqStandard)
    } else {
        ("ineq_log_domain", MethodId::InequalityTranscendental)
    };
    if let Some(set) = try_single_atom_sub(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_homogeneous_two_log(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_poly_coeff_log_quad(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    None
}

fn try_single_atom_sub(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let mut cands = Vec::new();
    collect_log_atoms(left, var, &mut cands);
    collect_log_atoms(right, var, &mut cands);
    let u_sym = SymbolId::new("__v43_u_log");
    for (arg, base) in cands {
        let Some(lu) = rewrite_as_log_u(left, &arg, &base, var, &u_sym) else {
            continue;
        };
        let Some(ru) = rewrite_as_log_u(right, &arg, &base, var, &u_sym) else {
            continue;
        };
        if lu.free_symbols().contains(var) || ru.free_symbols().contains(var) {
            continue;
        }
        let (lu, ru) = (presimplify(&lu, &u_sym), presimplify(&ru, &u_sym));
        if !lu.free_symbols().contains(&u_sym) && !ru.free_symbols().contains(&u_sym) {
            continue;
        }
        let u_rel = Expr::rel(op, lu.clone(), ru.clone());
        let Some((u_set, _, _)) = solve_sub(&u_rel, op, &lu, &ru, &u_sym, depth + 1) else {
            continue;
        };
        let mut x_crits = Vec::new();
        for u_pt in collect_endpoints(&u_set) {
            x_crits.extend(invert_log_eq(
                raw_input, &arg, &base, &u_pt.expr, var, depth,
            )?);
        }
        if let Some(z_pts) = invert_log_eq(raw_input, &arg, &base, &Expr::int(0), var, depth) {
            x_crits.extend(z_pts);
        }
        if let Some(set) = build_cells_from_crits(raw_input, op, left, right, var, x_crits) {
            return Some(set);
        }
    }
    None
}

fn collect_log_atoms(expr: &Expr, var: &SymbolId, out: &mut Vec<(Expr, Expr)>) {
    if let Some((arg, base)) = log_arg_base(expr) {
        if arg.free_symbols().contains(var) {
            push_atom_pair(&arg, &base, var, out);
        }
        if base.free_symbols().contains(var) {
            push_atom_pair(&base, &arg, var, out);
        }
    }
    let _ = expr.any_child(|c| {
        collect_log_atoms(c, var, out);
        false
    });
}

fn push_atom_pair(a: &Expr, b: &Expr, var: &SymbolId, out: &mut Vec<(Expr, Expr)>) {
    let mut add = |ca: Expr, cb: Expr| {
        if ca.free_symbols().contains(var)
            && !out
                .iter()
                .any(|(pa, pb)| expr_same(pa, &ca, var) && expr_same(pb, &cb, var))
        {
            out.push((ca, cb));
        }
    };
    add(a.clone(), b.clone());
    if let Some((c, core, _)) = split_const_power(a, var)
        && !c.free_symbols().contains(var)
        && let Some(r) = as_rat(&c)
        && let Some((prim, _)) = super::norm::rational_primitive_base(&r)
    {
        add(core, rat_expr(&prim));
    }
}

fn rewrite_as_log_u(
    expr: &Expr,
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    u_sym: &SymbolId,
) -> Option<Expr> {
    if !expr.free_symbols().contains(var) {
        return Some(expr.clone());
    }
    if let Some((la, lb)) = log_arg_base(expr) {
        return express_log_in_u(&la, &lb, arg, base, var, u_sym);
    }
    match expr {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|c| rewrite_as_log_u(c, arg, base, var, u_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|c| rewrite_as_log_u(c, arg, base, var, u_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            rewrite_as_log_u(b, arg, base, var, u_sym)?,
            rewrite_as_log_u(e, arg, base, var, u_sym)?,
        )),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|c| rewrite_as_log_u(c, arg, base, var, u_sym))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => None,
    }
}

fn express_log_in_u(
    la: &Expr,
    lb: &Expr,
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    u_sym: &SymbolId,
) -> Option<Expr> {
    let u = Expr::Symbol(u_sym.clone());
    if expr_same(la, arg, var) && expr_same(lb, base, var) {
        return Some(u);
    }
    if expr_same(la, base, var) && expr_same(lb, arg, var) {
        return Some(Expr::pow(u, Expr::int(-1)));
    }
    let num_u = log_base_in_u(la, arg, base, var, u_sym)?;
    let den_u = log_base_in_u(lb, arg, base, var, u_sym)?;
    if den_u == Expr::int(1) {
        return Some(num_u);
    }
    Some(Expr::mul(vec![num_u, Expr::pow(den_u, Expr::int(-1))]))
}

fn log_base_in_u(
    slot: &Expr,
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    u_sym: &SymbolId,
) -> Option<Expr> {
    if expr_same(slot, base, var) {
        return Some(Expr::int(1));
    }
    if !slot.free_symbols().contains(var) {
        if let Some(r) = exact_const_log_ratio(slot, base) {
            return Some(rat_expr(&r));
        }
        return (!base.free_symbols().contains(var)).then(|| Expr::log(slot.clone(), base.clone()));
    }
    if expr_same(slot, arg, var) {
        return Some(Expr::Symbol(u_sym.clone()));
    }
    let (c_expr, core, exp_r) = split_const_power(slot, var)?;
    if !expr_same(&core, arg, var) {
        return None;
    }
    let u_term = if exp_r.is_one() {
        Expr::Symbol(u_sym.clone())
    } else {
        Expr::mul(vec![rat_expr(&exp_r), Expr::Symbol(u_sym.clone())])
    };
    if c_expr == Expr::int(1) {
        return Some(u_term);
    }
    let c_log = if let Some(r) = exact_const_log_ratio(&c_expr, base) {
        rat_expr(&r)
    } else if !base.free_symbols().contains(var) {
        Expr::log(c_expr, base.clone())
    } else {
        return None;
    };
    Some(Expr::add(vec![c_log, u_term]))
}

fn split_const_power(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr, Rat)> {
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    let (mut cs, mut vs) = (Vec::new(), Vec::new());
    for f in fs {
        if f.free_symbols().contains(var) {
            vs.push(f);
        } else {
            cs.push(f.clone());
        }
    }
    if vs.len() != 1 {
        return None;
    }
    let c_e = canon(&mul_expr(cs)).ok()?;
    match vs[0] {
        Expr::Pow(b, e) if !b.free_symbols().is_empty() && as_rat(e).is_some() => {
            Some((c_e, b.as_ref().clone(), as_rat(e)?))
        }
        Expr::Func(crate::ast::FuncKind::Sqrt, a) if a.len() == 1 => Some((
            c_e,
            a[0].clone(),
            Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2)).ok()?,
        )),
        other => Some((c_e, other.clone(), Rat::one())),
    }
}
