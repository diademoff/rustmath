//! Pure exact TCB single-atom expression rewriting for `trig_v43_ineq_verify_rat`
//! (zero floats, zero canonicalizer imports).

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::Int;

use super::super::{eval, exact_eval};
use super::eval_util::{AngleLin, PeriodKind, is_circ, linear_angle};
use super::rat_check::TcbAtom;

pub(super) fn smallest_trig_arg(l: &Expr, r: &Expr, var: &SymbolId) -> Option<Expr> {
    let mut args = Vec::new();
    collect_tcb_args(l, var, &mut args);
    collect_tcb_args(r, var, &mut args);
    args.into_iter()
        .min_by(|(_, a), (_, b)| match (&a.slope, &b.slope) {
            (PeriodKind::Rat(x), PeriodKind::Rat(y)) | (PeriodKind::Pi(x), PeriodKind::Pi(y)) => {
                x.abs().cmp(&y.abs())
            }
            (PeriodKind::Rat(_), PeriodKind::Pi(_)) => Ordering::Less,
            (PeriodKind::Pi(_), PeriodKind::Rat(_)) => Ordering::Greater,
        })
        .map(|(e, _)| e)
}

fn collect_tcb_args(e: &Expr, var: &SymbolId, out: &mut Vec<(Expr, AngleLin)>) {
    if let Expr::Func(k, a) = e
        && a.len() == 1
        && is_circ(*k)
        && a[0].free_symbols().contains(var)
        && let Some(lin) = linear_angle(&a[0], var)
    {
        out.push((a[0].clone(), lin));
        return;
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_tcb_args(x, var, out));
        }
        Expr::Pow(a, b) => {
            collect_tcb_args(a, var, out);
            collect_tcb_args(b, var, out);
        }
        _ => {}
    }
}

pub(super) fn tcb_rw_atom(
    e: &Expr,
    u: &Expr,
    atom: TcbAtom,
    t: &Expr,
    ex_zero: &mut bool,
    ex_pm1: &mut bool,
) -> Option<Expr> {
    if let Expr::Pow(b, p) = e
        && let Some(rw) = tcb_rw_trig_pow(b, p, u, atom, t, ex_zero, ex_pm1)
    {
        return Some(rw);
    }
    match e {
        Expr::Func(fk, a) if a.len() == 1 && is_circ(*fk) => {
            tcb_rw_trig_leaf(*fk, &a[0], u, atom, t, ex_zero)
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| tcb_rw_atom(x, u, atom, t, ex_zero, ex_pm1))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| tcb_rw_atom(x, u, atom, t, ex_zero, ex_pm1))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, p) => Some(Expr::pow(
            tcb_rw_atom(b, u, atom, t, ex_zero, ex_pm1)?,
            tcb_rw_atom(p, u, atom, t, ex_zero, ex_pm1)?,
        )),
        _ => Some(e.clone()),
    }
}

fn tcb_rw_trig_pow(
    b: &Expr,
    p: &Expr,
    u: &Expr,
    atom: TcbAtom,
    t: &Expr,
    ex_zero: &mut bool,
    ex_pm1: &mut bool,
) -> Option<Expr> {
    let n = exact_eval::as_int(p).and_then(Int::to_i64)?;
    let Expr::Func(fk, a) = b else {
        return None;
    };
    if a.len() != 1 || !eval::equivalent(&a[0], u) {
        return None;
    }
    if n == -1
        && matches!(
            (*fk, atom),
            (FuncKind::Cot, TcbAtom::Tan) | (FuncKind::Tan, TcbAtom::Cot)
        )
    {
        *ex_zero = true;
        return Some(t.clone());
    }
    if n == -2
        && matches!(
            (*fk, atom),
            (FuncKind::Cos, TcbAtom::Tan) | (FuncKind::Sin, TcbAtom::Cot)
        )
    {
        return Some(Expr::add(vec![
            Expr::int(1),
            Expr::pow(t.clone(), Expr::int(2)),
        ]));
    }
    if n.abs() % 2 != 0 {
        return None;
    }
    let sq = tcb_rw_trig_sq(*fk, atom, t, ex_zero, ex_pm1)?;
    Some(if n == 2 {
        sq
    } else {
        Expr::pow(sq, Expr::int(n / 2))
    })
}

fn tcb_rw_trig_sq(
    fk: FuncKind,
    atom: TcbAtom,
    t: &Expr,
    ex_zero: &mut bool,
    ex_pm1: &mut bool,
) -> Option<Expr> {
    let t2 = Expr::pow(t.clone(), Expr::int(2));
    let om = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), t2.clone()]),
    ]);
    let op = Expr::add(vec![Expr::int(1), t2.clone()]);
    match (fk, atom) {
        (FuncKind::Sin, TcbAtom::Sin)
        | (FuncKind::Cos, TcbAtom::Cos)
        | (FuncKind::Tan, TcbAtom::Tan)
        | (FuncKind::Cot, TcbAtom::Cot) => Some(t2),
        (FuncKind::Sin, TcbAtom::Cos) | (FuncKind::Cos, TcbAtom::Sin) => Some(om),
        (FuncKind::Cot, TcbAtom::Sin) | (FuncKind::Tan, TcbAtom::Cos) => {
            *ex_zero = true;
            Some(Expr::mul(vec![om, Expr::pow(t2, Expr::int(-1))]))
        }
        (FuncKind::Tan, TcbAtom::Sin) | (FuncKind::Cot, TcbAtom::Cos) => {
            *ex_pm1 = true;
            Some(Expr::mul(vec![t2, Expr::pow(om, Expr::int(-1))]))
        }
        (FuncKind::Cos, TcbAtom::Tan) | (FuncKind::Sin, TcbAtom::Cot) => {
            Some(Expr::pow(op, Expr::int(-1)))
        }
        (FuncKind::Sin, TcbAtom::Tan) | (FuncKind::Cos, TcbAtom::Cot) => {
            Some(Expr::mul(vec![t2, Expr::pow(op, Expr::int(-1))]))
        }
        (FuncKind::Sec, TcbAtom::Tan) | (FuncKind::Csc, TcbAtom::Cot) => Some(op),
        (FuncKind::Cot, TcbAtom::Tan) | (FuncKind::Tan, TcbAtom::Cot) => {
            *ex_zero = true;
            Some(Expr::pow(t2, Expr::int(-1)))
        }
        _ => None,
    }
}

fn tcb_rw_trig_leaf(
    fk: FuncKind,
    arg: &Expr,
    u: &Expr,
    atom: TcbAtom,
    t: &Expr,
    ex_zero: &mut bool,
) -> Option<Expr> {
    if eval::equivalent(arg, u) {
        return match (fk, atom) {
            (FuncKind::Sin, TcbAtom::Sin)
            | (FuncKind::Cos, TcbAtom::Cos)
            | (FuncKind::Tan, TcbAtom::Tan)
            | (FuncKind::Cot, TcbAtom::Cot) => Some(t.clone()),
            (FuncKind::Sec, TcbAtom::Cos)
            | (FuncKind::Csc, TcbAtom::Sin)
            | (FuncKind::Cot, TcbAtom::Tan)
            | (FuncKind::Tan, TcbAtom::Cot) => {
                *ex_zero = true;
                Some(Expr::pow(t.clone(), Expr::int(-1)))
            }
            _ => None,
        };
    }
    let u2 = Expr::mul(vec![Expr::int(2), u.clone()]);
    if fk == FuncKind::Cos && eval::equivalent(arg, &u2) {
        return match atom {
            TcbAtom::Sin => Some(Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-2), Expr::pow(t.clone(), Expr::int(2))]),
            ])),
            TcbAtom::Cos => Some(Expr::add(vec![
                Expr::mul(vec![Expr::int(2), Expr::pow(t.clone(), Expr::int(2))]),
                Expr::int(-1),
            ])),
            _ => None,
        };
    }
    None
}
