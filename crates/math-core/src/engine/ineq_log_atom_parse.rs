//! Model extraction and substitution for `ineq_log_atom`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::exp_subst_common::{const_base_primes, rat_prime_vec, vec_ratio};
use super::ineq_log_sum_parse::push_unique;
use super::poly_extract::rat_expr;

#[path = "ineq_log_atom_merge.rs"]
mod merge;

pub(super) type PrimeVec = BTreeMap<i64, Rat>;

pub(super) struct LogAtomModel {
    pub(super) unit_rat: Rat,
    pub(super) unit_pv: PrimeVec,
    pub(super) atom_u: Expr,
    pub(super) t_sym: SymbolId,
    pub(super) t_ineq: Expr,
    pub(super) need_u_neq_one: bool,
    pub(super) extra_pos_exprs: Vec<Expr>,
    pub(super) guards: Vec<Constraint>,
}

struct SubstCtx<'a> {
    var: &'a SymbolId,
    unit_pv: &'a PrimeVec,
    atom_u: &'a Expr,
    atom_is_sq: bool,
    t_sym: &'a SymbolId,
    need_u_neq_one: bool,
    guards: Vec<Constraint>,
}

fn try_abs_atom_model(
    raw_rel: &Expr,
    unit_rat: &Rat,
    unit_pv: &PrimeVec,
    atom_u: &Expr,
    t_sym: &SymbolId,
    var: &SymbolId,
) -> Result<Option<LogAtomModel>, Unsupported> {
    let Expr::Func(FuncKind::Abs, args) = atom_u else {
        return Ok(None);
    };
    if args.len() != 1 {
        return Ok(None);
    }
    let inner = canon(&args[0])?;
    let mut sctx = SubstCtx {
        var,
        unit_pv,
        atom_u: &inner,
        atom_is_sq: false,
        t_sym,
        need_u_neq_one: false,
        guards: Vec::new(),
    };
    let Some(t_eq) = substitute_expr(raw_rel, &mut sctx) else {
        return Ok(None);
    };
    if !sctx.need_u_neq_one {
        return Ok(None);
    }
    let mut guards = sctx.guards;
    push_unique(&mut guards, Constraint::positive(inner.clone()));
    Ok(Some(LogAtomModel {
        unit_rat: unit_rat.clone(),
        unit_pv: unit_pv.clone(),
        atom_u: inner,
        t_sym: t_sym.clone(),
        t_ineq: t_eq,
        need_u_neq_one: true,
        extra_pos_exprs: Vec::new(),
        guards,
    }))
}

struct AtomChoice {
    unit_rat: Rat,
    unit_pv: PrimeVec,
    atom_u: Expr,
    atom_is_sq: bool,
}

fn finish_model_subst(
    work_rel: &Expr,
    var: &SymbolId,
    atom: AtomChoice,
    t_sym: SymbolId,
    extra_pos_exprs: Vec<Expr>,
    guards: Vec<Constraint>,
) -> Option<LogAtomModel> {
    let AtomChoice {
        unit_rat,
        unit_pv,
        atom_u,
        atom_is_sq,
    } = atom;
    let mut sctx = SubstCtx {
        var,
        unit_pv: &unit_pv,
        atom_u: &atom_u,
        atom_is_sq,
        t_sym: &t_sym,
        need_u_neq_one: false,
        guards,
    };
    let t_ineq = substitute_expr(work_rel, &mut sctx)?;
    let SubstCtx {
        need_u_neq_one,
        mut guards,
        ..
    } = sctx;
    push_unique(&mut guards, Constraint::positive(atom_u.clone()));
    if need_u_neq_one {
        push_unique(
            &mut guards,
            Constraint::non_zero(Expr::add(vec![atom_u.clone(), Expr::int(-1)])),
        );
    }
    Some(LogAtomModel {
        unit_rat,
        unit_pv,
        atom_u,
        t_sym,
        t_ineq,
        need_u_neq_one,
        extra_pos_exprs,
        guards,
    })
}

pub(super) fn extract_model(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<LogAtomModel>, Unsupported> {
    let raw_rel = Expr::rel(op, left.clone(), right.clone());
    let Some((unit_rat, unit_pv, mut atom_u, mut atom_is_sq)) = pick_atom(&raw_rel, var) else {
        return Ok(None);
    };
    let t_sym = SymbolId::new("__t");
    if let Some(m) = try_abs_atom_model(&raw_rel, &unit_rat, &unit_pv, &atom_u, &t_sym, var)? {
        return Ok(Some(m));
    }
    let (mut guards, mut extra_pos) = (Vec::new(), Vec::new());
    let work_rel = if let Some(merged_lhs) = merge::simplify_linear_log_diff(
        left,
        right,
        var,
        &unit_pv,
        &unit_rat,
        &mut guards,
        &mut extra_pos,
    )? {
        if let Some((_, _, nu, nsq)) = pick_atom(&merged_lhs, var) {
            (atom_u, atom_is_sq) = (nu, nsq);
        }
        Expr::rel(op, merged_lhs, Expr::int(0))
    } else {
        raw_rel
    };
    let atom = AtomChoice {
        unit_rat,
        unit_pv,
        atom_u,
        atom_is_sq,
    };
    Ok(finish_model_subst(
        &work_rel, var, atom, t_sym, extra_pos, guards,
    ))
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
        && let Some((_, core, _, ev)) = merge::normalize_atom(arg, var, &upv)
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

/// Prefers an odd-power atom (so `u > 0` is forced); if all logs are even powers,
/// uses `core^2` so negative values of `core` are never dropped.
fn pick_atom(expr: &Expr, var: &SymbolId) -> Option<(Rat, PrimeVec, Expr, bool)> {
    let mut atoms = Vec::new();
    collect_atoms(expr, var, &mut atoms);
    if let Some((ur, upv, core, _)) = atoms.iter().find(|(_, _, _, ev)| !ev) {
        return Some((ur.clone(), upv.clone(), core.clone(), false));
    }
    let (ur, upv, core, _) = atoms.into_iter().next()?;
    let sq = canon(&Expr::pow(core, Expr::int(2))).ok()?;
    Some((ur, upv, sq, true))
}

fn match_atom_exp(core: &Expr, k: Rat, ev: bool, ctx: &SubstCtx<'_>) -> Option<Rat> {
    if ctx.atom_is_sq {
        let sq = canon(&Expr::pow(core.clone(), Expr::int(2))).ok()?;
        return (ev && sq == *ctx.atom_u)
            .then(|| k.checked_div(&Rat::from_i64(2)).ok())
            .flatten();
    }
    let abs_same = matches!(core, Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 && canon(&xs[0]).ok().as_ref() == Some(ctx.atom_u));
    (core == ctx.atom_u || abs_same).then_some(k)
}

fn substitute_log_call(arg: &Expr, base: &Expr, ctx: &mut SubstCtx<'_>) -> Option<Expr> {
    if !base.free_symbols().contains(ctx.var) && arg.free_symbols().contains(ctx.var) {
        let r_b = vec_ratio(&const_base_primes(base)?, ctx.unit_pv)?;
        if r_b.is_zero() {
            return None;
        }
        let (c, core, k, ev) = merge::normalize_atom(arg, ctx.var, ctx.unit_pv)?;
        let eff_k = match_atom_exp(&core, k, ev, ctx)?;
        let log_c = if c.is_one() {
            Rat::zero()
        } else {
            vec_ratio(&rat_prime_vec(&c)?, ctx.unit_pv)?
        };
        push_unique(&mut ctx.guards, Constraint::positive(arg.clone()));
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
        let (c, core, k, ev) = merge::normalize_atom(base, ctx.var, ctx.unit_pv)?;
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
        push_unique(&mut ctx.guards, Constraint::positive(base.clone()));
        push_unique(
            &mut ctx.guards,
            Constraint::non_zero(Expr::add(vec![base.clone(), Expr::int(-1)])),
        );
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

fn substitute_expr(expr: &Expr, ctx: &mut SubstCtx<'_>) -> Option<Expr> {
    if let Some((arg, base)) = log_parts(expr) {
        return substitute_log_call(arg, &base, ctx);
    }
    match expr {
        Expr::Symbol(s) if s == ctx.var => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| substitute_expr(x, ctx))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| substitute_expr(x, ctx))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(
            substitute_expr(a, ctx)?,
            substitute_expr(b, ctx)?,
        )),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|x| substitute_expr(x, ctx))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Rel(op, a, b) => Some(Expr::rel(
            *op,
            substitute_expr(a, ctx)?,
            substitute_expr(b, ctx)?,
        )),
        _ => Some(expr.clone()),
    }
}
