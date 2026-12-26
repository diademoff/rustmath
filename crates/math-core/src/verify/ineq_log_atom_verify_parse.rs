//! Independent TCB extraction for single-atom log substitution inequalities.
//!
//! Zero `solver` / `canon::canon` / `poly::factor` imports.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;

use super::eval;
use super::exp_subst_eval::{const_base_primes, rat_expr, rat_prime_vec, vec_ratio};

#[path = "ineq_log_atom_verify_merge.rs"]
mod merge;

pub(super) type PrimeVec = BTreeMap<i64, Rat>;

pub(super) struct LogAtomSpec {
    pub(super) unit_rat: Rat,
    pub(super) unit_pv: PrimeVec,
    pub(super) atom_u: Expr,
    pub(super) t_sym: SymbolId,
    pub(super) t_ineq: Expr,
    pub(super) need_u_neq_one: bool,
    pub(super) extra_pos_exprs: Vec<Expr>,
    pub(super) req_pos: Vec<Expr>,
    pub(super) req_neq: Vec<Expr>,
}

struct SubstCtx<'a> {
    var: &'a SymbolId,
    unit_pv: &'a PrimeVec,
    atom_u: &'a Expr,
    atom_is_sq: bool,
    t_sym: &'a SymbolId,
    need_u_neq_one: bool,
    req_pos: Vec<Expr>,
    req_neq: Vec<Expr>,
}

fn try_abs_atom_spec(
    raw_rel: &Expr,
    unit_rat: &Rat,
    unit_pv: &PrimeVec,
    atom_u: &Expr,
    t_sym: &SymbolId,
    var: &SymbolId,
) -> Option<LogAtomSpec> {
    let Expr::Func(FuncKind::Abs, args) = atom_u else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let mut sctx = SubstCtx {
        var,
        unit_pv,
        atom_u: &args[0],
        atom_is_sq: false,
        t_sym,
        need_u_neq_one: false,
        req_pos: Vec::new(),
        req_neq: Vec::new(),
    };
    let t_eq = subst_expr(raw_rel, &mut sctx)?;
    if !sctx.need_u_neq_one {
        return None;
    }
    let SubstCtx {
        mut req_pos,
        req_neq,
        ..
    } = sctx;
    req_pos.push(args[0].clone());
    Some(LogAtomSpec {
        unit_rat: unit_rat.clone(),
        unit_pv: unit_pv.clone(),
        atom_u: args[0].clone(),
        t_sym: t_sym.clone(),
        t_ineq: t_eq,
        need_u_neq_one: true,
        extra_pos_exprs: Vec::new(),
        req_pos,
        req_neq,
    })
}

#[allow(clippy::too_many_arguments)]
fn finish_spec_subst(
    work_rel: &Expr,
    var: &SymbolId,
    unit_rat: Rat,
    unit_pv: PrimeVec,
    atom_u: Expr,
    atom_is_sq: bool,
    t_sym: SymbolId,
    extra_pos_exprs: Vec<Expr>,
    req_pos: Vec<Expr>,
) -> Option<LogAtomSpec> {
    let mut sctx = SubstCtx {
        var,
        unit_pv: &unit_pv,
        atom_u: &atom_u,
        atom_is_sq,
        t_sym: &t_sym,
        need_u_neq_one: false,
        req_pos,
        req_neq: Vec::new(),
    };
    let t_ineq = subst_expr(work_rel, &mut sctx)?;
    let SubstCtx {
        need_u_neq_one,
        mut req_pos,
        mut req_neq,
        ..
    } = sctx;
    if !atom_is_sq {
        req_pos.push(atom_u.clone());
    }
    if need_u_neq_one {
        req_neq.push(Expr::add(vec![atom_u.clone(), Expr::int(-1)]));
    }
    Some(LogAtomSpec {
        unit_rat,
        unit_pv,
        atom_u,
        t_sym,
        t_ineq,
        need_u_neq_one,
        extra_pos_exprs,
        req_pos,
        req_neq,
    })
}

pub(super) fn extract_spec(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<LogAtomSpec> {
    let raw_rel = Expr::rel(op, left.clone(), right.clone());
    let (unit_rat, unit_pv, mut atom_u, mut atom_is_sq) = pick_atom(&raw_rel, var)?;
    let t_sym = SymbolId::new("__t");
    if let Some(spec) = try_abs_atom_spec(&raw_rel, &unit_rat, &unit_pv, &atom_u, &t_sym, var) {
        return Some(spec);
    }
    let (mut req_pos, mut extra_pos) = (Vec::new(), Vec::new());
    let work_rel = if let Some(merged_lhs) = merge::merge_linear_logs(
        left,
        right,
        var,
        &unit_pv,
        &unit_rat,
        &mut req_pos,
        &mut extra_pos,
    ) {
        if let Some((_, _, nu, nsq)) = pick_atom(&merged_lhs, var) {
            (atom_u, atom_is_sq) = (nu, nsq);
        }
        Expr::rel(op, merged_lhs, Expr::int(0))
    } else {
        raw_rel
    };
    finish_spec_subst(
        &work_rel, var, unit_rat, unit_pv, atom_u, atom_is_sq, t_sym, extra_pos, req_pos,
    )
}

fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Expr::int(10))),
        _ => None,
    }
}

fn collect_atoms(expr: &Expr, var: &SymbolId, out: &mut Vec<(Rat, PrimeVec, Expr, bool)>) {
    if let Some((arg, base)) = log_parts(expr)
        && !base.free_symbols().contains(var)
        && arg.free_symbols().contains(var)
        && let Some((ur, upv)) = merge::unit_base_gt_one(&base)
        && let Some((_, core, _, ev)) = merge::norm_atom(arg, var, &upv)
    {
        out.push((ur, upv, core, ev));
        return;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_atoms(x, var, out))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_atoms(a, var, out);
            collect_atoms(b, var, out);
        }
        _ => {}
    }
}

fn pick_atom(expr: &Expr, var: &SymbolId) -> Option<(Rat, PrimeVec, Expr, bool)> {
    let mut atoms = Vec::new();
    collect_atoms(expr, var, &mut atoms);
    if let Some((ur, upv, core, _)) = atoms.iter().find(|(_, _, _, ev)| !ev) {
        return Some((ur.clone(), upv.clone(), core.clone(), false));
    }
    let (ur, upv, core, _) = atoms.into_iter().next()?;
    Some((ur, upv, Expr::pow(core, Expr::int(2)), true))
}

fn atoms_same(a: &Expr, b: &Expr) -> bool {
    eval::eval_diff_is_zero(a, b) || a == b
}

fn match_atom_exp(core: &Expr, k: Rat, ev: bool, ctx: &SubstCtx<'_>) -> Option<Rat> {
    if ctx.atom_is_sq {
        let sq = Expr::pow(core.clone(), Expr::int(2));
        return (ev && atoms_same(&sq, ctx.atom_u))
            .then(|| k.checked_div(&Rat::from_i64(2)).ok())
            .flatten();
    }
    let abs_same = matches!(core, Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 && atoms_same(&xs[0], ctx.atom_u));
    (atoms_same(core, ctx.atom_u) || abs_same).then_some(k)
}

fn subst_log_call(arg: &Expr, base: &Expr, ctx: &mut SubstCtx<'_>) -> Option<Expr> {
    if !base.free_symbols().contains(ctx.var) && arg.free_symbols().contains(ctx.var) {
        let r_b = vec_ratio(&const_base_primes(base)?, ctx.unit_pv)?;
        if r_b.is_zero() {
            return None;
        }
        let (c, core, k, ev) = merge::norm_atom(arg, ctx.var, ctx.unit_pv)?;
        let eff_k = match_atom_exp(&core, k, ev, ctx)?;
        let log_c = if c.is_one() {
            Rat::zero()
        } else {
            vec_ratio(&rat_prime_vec(&c)?, ctx.unit_pv)?
        };
        ctx.req_pos.push(arg.clone());
        let inv_rb = Rat::one().checked_div(&r_b).ok()?;
        let (slope, shift) = (
            eff_k.checked_mul(&inv_rb).ok()?,
            log_c.checked_mul(&inv_rb).ok()?,
        );
        let tt = Expr::mul(vec![rat_expr(&slope), Expr::Symbol(ctx.t_sym.clone())]);
        return Some(if shift.is_zero() {
            tt
        } else {
            Expr::add(vec![rat_expr(&shift), tt])
        });
    }
    if base.free_symbols().contains(ctx.var) && !arg.free_symbols().contains(ctx.var) {
        let r_a = vec_ratio(&const_base_primes(arg)?, ctx.unit_pv)?;
        let (c, core, k, ev) = merge::norm_atom(base, ctx.var, ctx.unit_pv)?;
        let eff_k = match_atom_exp(&core, k, ev, ctx)?;
        if eff_k.is_zero() {
            return None;
        }
        let log_c = if c.is_one() {
            Rat::zero()
        } else {
            vec_ratio(&rat_prime_vec(&c)?, ctx.unit_pv)?
        };
        ctx.need_u_neq_one = true;
        ctx.req_pos.push(base.clone());
        ctx.req_neq
            .push(Expr::add(vec![base.clone(), Expr::int(-1)]));
        let denom = if log_c.is_zero() {
            Expr::Symbol(ctx.t_sym.clone())
        } else {
            Expr::add(vec![Expr::Symbol(ctx.t_sym.clone()), rat_expr(&log_c)])
        };
        return Some(Expr::mul(vec![
            rat_expr(&r_a.checked_div(&eff_k).ok()?),
            Expr::pow(denom, Expr::int(-1)),
        ]));
    }
    None
}

fn subst_expr(expr: &Expr, ctx: &mut SubstCtx<'_>) -> Option<Expr> {
    if let Some((arg, base)) = log_parts(expr) {
        return subst_log_call(arg, &base, ctx);
    }
    match expr {
        Expr::Symbol(s) if s == ctx.var => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| subst_expr(x, ctx))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| subst_expr(x, ctx))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(subst_expr(a, ctx)?, subst_expr(b, ctx)?)),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|x| subst_expr(x, ctx))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Rel(op, a, b) => Some(Expr::rel(*op, subst_expr(a, ctx)?, subst_expr(b, ctx)?)),
        _ => Some(expr.clone()),
    }
}
