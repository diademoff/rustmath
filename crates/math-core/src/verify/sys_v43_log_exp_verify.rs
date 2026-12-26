//! Independent TCB verifier for separable 2-atom `(Plain | Exp | Log)`
//! 2x2 logarithmic/exponential systems (`sys_v43_log_exp_atoms`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, StepDetail, SubProofRole, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::super::exact_eval;
use super::super::obligations::VerificationContext;
use super::eval_v::{
    Tuple, cancel_pow_log_tcb, cmp_real_exact, pow_rat_expr_tcb, rat_expr, rat_log_tcb,
    real_vars_tcb, tuple_valid,
};
use super::match_v::{eq_rows_equiv, extract_answer_tuples, verify_expected_tuples};

#[derive(Clone, Debug)]
enum TcbAtom {
    Plain,
    Exp { base: Rat, scale: Rat },
    Log { base: Rat },
}

/// Verifies `sys_v43_log_exp_atoms`: checks bijective substitution equivalence
/// against the verified `SubProof`, lifts every `(u, v)` tuple, and checks exact match.
pub(super) fn verify_atoms(ctx: &VerificationContext<'_>, step: &Step, items: &[Expr]) -> bool {
    let vars = real_vars_tcb(items);
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
        || vars.len() != 2
        || ctx.target_vars != vars.as_slice()
        || step.args.len() != 2
    {
        return false;
    }
    let Some(StepDetail::SubProof(proof)) = &step.detail else {
        return false;
    };
    let Expr::System(uv_rows) = &proof.problem else {
        return false;
    };
    if proof.role != SubProofRole::SystemEliminated
        || proof.confidence != Confidence::Proved
        || uv_rows.len() != 2
        || proof.target_vars.len() != 2
    {
        return false;
    }
    let pair = [vars[0].clone(), vars[1].clone()];
    let (Some(a0), Some(a1)) = (
        parse_tcb_atom(&step.args[0], &pair[0]),
        parse_tcb_atom(&step.args[1], &pair[1]),
    ) else {
        return false;
    };
    let (u, v) = (&proof.target_vars[0], &proof.target_vars[1]);
    if !check_uv_rewrites(items, uv_rows, &pair, (&a0, &a1), (u, v)) {
        return false;
    }
    let Some(uv_ts) = extract_answer_tuples(&proof.answer, &[u.clone(), v.clone()]) else {
        return false;
    };
    let expected = lift_and_filter_uv(
        ctx.original_problem,
        items,
        &pair,
        (&a0, &a1),
        (u, v),
        &uv_ts,
    );
    verify_expected_tuples(ctx, &pair, expected)
}

fn check_uv_rewrites(
    items: &[Expr],
    uv_rows: &[Expr],
    pair: &[SymbolId; 2],
    atoms: (&TcbAtom, &TcbAtom),
    uv: (&SymbolId, &SymbolId),
) -> bool {
    let pre: Vec<Expr> = items.iter().map(cancel_pow_log_tcb).collect();
    let pos = pos_log_flags(&pre, pair);
    pre.iter().zip(uv_rows.iter()).all(|(orig, uv_r)| {
        rewrite_sep_tcb(orig, pair, atoms, uv, pos).is_some_and(|rw| eq_rows_equiv(&rw, uv_r))
    })
}

fn lift_and_filter_uv(
    problem: &Expr,
    items: &[Expr],
    vars: &[SymbolId; 2],
    atoms: (&TcbAtom, &TcbAtom),
    uv: (&SymbolId, &SymbolId),
    uv_tuples: &[Tuple],
) -> Vec<Tuple> {
    let mut out = Vec::new();
    for t in uv_tuples {
        let (Some(uval), Some(vval)) = (t.get(uv.0), t.get(uv.1)) else {
            continue;
        };
        let (Some(xv), Some(yv)) = (lift_tcb_atom(atoms.0, uval), lift_tcb_atom(atoms.1, vval))
        else {
            continue;
        };
        let xy = BTreeMap::from([(vars[0].clone(), xv), (vars[1].clone(), yv)]);
        if tuple_valid(problem, items, &xy) {
            out.push(xy);
        }
    }
    out
}

fn parse_tcb_atom(expr: &Expr, var: &SymbolId) -> Option<TcbAtom> {
    if *expr == Expr::Symbol(var.clone()) {
        return Some(TcbAtom::Plain);
    }
    if let Expr::Pow(b, e) = expr
        && let Some(base) = exact_eval::constant_rational(b)
        && base.is_positive()
        && !base.is_one()
    {
        return Some(TcbAtom::Exp {
            base,
            scale: linear_coeff_tcb(e, var)?,
        });
    }
    if let Expr::Func(FuncKind::Log, xs) = expr
        && xs.len() == 2
        && xs[0] == Expr::Symbol(var.clone())
        && let Some(base) = exact_eval::constant_rational(&xs[1])
        && base.is_positive()
        && !base.is_one()
    {
        return Some(TcbAtom::Log { base });
    }
    None
}

fn linear_coeff_tcb(e: &Expr, var: &SymbolId) -> Option<Rat> {
    if *e == Expr::Symbol(var.clone()) {
        return Some(Rat::one());
    }
    let poly = MultiPoly::from_expr(e).ok()??;
    if poly.terms().len() != 1 {
        return None;
    }
    let (mono, c) = poly.terms().iter().next()?;
    (mono.len() == 1 && mono.get(var) == Some(&1) && !c.is_zero()).then(|| c.clone())
}

fn lift_tcb_atom(atom: &TcbAtom, val: &Expr) -> Option<Expr> {
    match atom {
        TcbAtom::Plain => Some(val.clone()),
        TcbAtom::Exp { base, scale } => {
            if cmp_real_exact(val, &Expr::int(0)) != Some(Ordering::Greater) {
                return None;
            }
            let raw = exact_eval::constant_rational(val)
                .and_then(|vr| rat_log_tcb(&vr, base))
                .map(|r| rat_expr(&r))
                .unwrap_or_else(|| Expr::log(val.clone(), rat_expr(base)));
            if scale.is_one() {
                Some(raw)
            } else {
                Some(Expr::mul(vec![rat_expr(&scale.checked_recip().ok()?), raw]))
            }
        }
        TcbAtom::Log { base } => match exact_eval::constant_rational(val) {
            Some(vr) => pow_rat_expr_tcb(base, &vr),
            None => Some(Expr::pow(rat_expr(base), val.clone())),
        },
    }
}

fn pos_log_flags(rows: &[Expr], vars: &[SymbolId; 2]) -> [bool; 2] {
    let mut flags = [false, false];
    rows.iter().for_each(|r| mark_pos_log(r, vars, &mut flags));
    flags
}

fn mark_pos_log(e: &Expr, vars: &[SymbolId; 2], flags: &mut [bool; 2]) {
    if let Expr::Func(FuncKind::Log | FuncKind::Log10 | FuncKind::Ln, args) = e
        && let Some(arg) = args.first()
    {
        for (i, v) in vars.iter().enumerate() {
            let is_pos = *arg == Expr::Symbol(v.clone())
                || matches!(arg, Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 && xs[0] == Expr::Symbol(v.clone()))
                || matches!(arg, Expr::Pow(b, ex) if **b == Expr::Symbol(v.clone())
                    && exact_eval::constant_rational(ex)
                        .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                        .is_some_and(|k| k % 2 != 0));
            if is_pos {
                flags[i] = true;
            }
        }
    }
    let _ = e.any_child(|c| {
        mark_pos_log(c, vars, flags);
        false
    });
}

fn rewrite_sep_tcb(
    e: &Expr,
    vars: &[SymbolId; 2],
    atoms: (&TcbAtom, &TcbAtom),
    uv: (&SymbolId, &SymbolId),
    pos: [bool; 2],
) -> Option<Expr> {
    if let Expr::Pow(b, exp) = e
        && let Some(br) = exact_eval::constant_rational(b)
        && br.is_positive()
        && !br.is_one()
        && exp.free_symbols().iter().any(|s| vars.contains(s))
    {
        return rewrite_exp_tcb(&br, exp, vars, atoms, uv);
    }
    for (idx, (var, atom, sym)) in [(&vars[0], atoms.0, uv.0), (&vars[1], atoms.1, uv.1)]
        .into_iter()
        .enumerate()
    {
        if let TcbAtom::Log { base } = atom
            && let Some((lb, power)) = match_log_pow_tcb(e, var, pos[idx])
            && let Some(ratio) = rat_log_tcb(&lb, base)
        {
            let c = power.checked_div(&ratio).ok()?;
            return Some(if c.is_one() {
                Expr::Symbol(sym.clone())
            } else {
                Expr::mul(vec![rat_expr(&c), Expr::Symbol(sym.clone())])
            });
        }
    }
    rewrite_sep_node(e, vars, atoms, uv, pos)
}

fn rewrite_sep_node(
    e: &Expr,
    vars: &[SymbolId; 2],
    atoms: (&TcbAtom, &TcbAtom),
    uv: (&SymbolId, &SymbolId),
    pos: [bool; 2],
) -> Option<Expr> {
    match e {
        Expr::Symbol(s) if s == &vars[0] => {
            matches!(atoms.0, TcbAtom::Plain).then(|| Expr::Symbol(uv.0.clone()))
        }
        Expr::Symbol(s) if s == &vars[1] => {
            matches!(atoms.1, TcbAtom::Plain).then(|| Expr::Symbol(uv.1.clone()))
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| rewrite_sep_tcb(x, vars, atoms, uv, pos))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| rewrite_sep_tcb(x, vars, atoms, uv, pos))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, ex) => Some(Expr::pow(
            rewrite_sep_tcb(b, vars, atoms, uv, pos)?,
            rewrite_sep_tcb(ex, vars, atoms, uv, pos)?,
        )),
        Expr::Rel(op, l, r) => Some(Expr::rel(
            *op,
            rewrite_sep_tcb(l, vars, atoms, uv, pos)?,
            rewrite_sep_tcb(r, vars, atoms, uv, pos)?,
        )),
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        _ => None,
    }
}

fn match_log_pow_tcb(e: &Expr, var: &SymbolId, pos: bool) -> Option<(Rat, Rat)> {
    let (arg, base) = match e {
        Expr::Func(FuncKind::Log, xs) if xs.len() == 2 => {
            (&xs[0], exact_eval::constant_rational(&xs[1])?)
        }
        Expr::Func(FuncKind::Log10, xs) if xs.len() == 1 => (&xs[0], Rat::from_i64(10)),
        _ => return None,
    };
    if !base.is_positive() || base.is_one() {
        return None;
    }
    if *arg == Expr::Symbol(var.clone()) {
        return Some((base, Rat::one()));
    }
    if let Expr::Func(FuncKind::Sqrt, xs) = arg
        && xs.len() == 1
        && xs[0] == Expr::Symbol(var.clone())
    {
        return Some((base, Rat::new(Int::one(), Int::from_i64(2)).ok()?));
    }
    if let Expr::Pow(b, exp) = arg
        && **b == Expr::Symbol(var.clone())
        && let Some(er) = exact_eval::constant_rational(exp)
        && let Some(k) = er.is_integer().then(|| er.numer().to_i64()).flatten()
        && k != 0
        && (k % 2 != 0 || pos)
    {
        return Some((base, er));
    }
    None
}

fn rewrite_exp_tcb(
    base: &Rat,
    exp: &Expr,
    vars: &[SymbolId; 2],
    atoms: (&TcbAtom, &TcbAtom),
    uv: (&SymbolId, &SymbolId),
) -> Option<Expr> {
    let poly = MultiPoly::from_expr(exp).ok()??;
    let (mut c0, mut cv) = (Rat::zero(), [Rat::zero(), Rat::zero()]);
    for (mono, c) in poly.terms() {
        match mono.values().copied().sum::<u32>() {
            0 => c0 = c0.checked_add(c).ok()?,
            1 if mono.get(&vars[0]) == Some(&1) => cv[0] = cv[0].checked_add(c).ok()?,
            1 if mono.get(&vars[1]) == Some(&1) => cv[1] = cv[1].checked_add(c).ok()?,
            _ => return None,
        }
    }
    let mut factors = Vec::new();
    if !c0.is_zero() {
        factors.push(pow_rat_expr_tcb(base, &c0)?);
    }
    for (i, (atom, sym)) in [(atoms.0, uv.0), (atoms.1, uv.1)].into_iter().enumerate() {
        if cv[i].is_zero() {
            continue;
        }
        let TcbAtom::Exp { base: ab, scale } = atom else {
            return None;
        };
        let e = cv[i]
            .checked_mul(&rat_log_tcb(base, ab)?)
            .ok()?
            .checked_div(scale)
            .ok()?;
        let ei = e.is_integer().then(|| e.numer().to_i64()).flatten()?;
        if !(-6..=6).contains(&ei) {
            return None;
        }
        factors.push(if ei == 1 {
            Expr::Symbol(sym.clone())
        } else {
            Expr::pow(Expr::Symbol(sym.clone()), Expr::int(ei))
        });
    }
    Some(match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    })
}
