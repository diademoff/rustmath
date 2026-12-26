//! Separable `(u, v) = (atom_1, atom_2)` trigonometric system route:
//! atom extraction, algebraic dispatch, lifting, and 2x2 angle inversion.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Answer, Expr, FuncKind, Opts, SymbolId};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::super::m3_trig_eq_values::{self, ValueFamilies};
use super::super::poly_extract::rat_expr;
use super::alg::{normalize_separable_eqs, solve_uv_surd};
use super::ext::{TrigOutcome, Tuple, fresh_params, linear_2var, pi_multiple, replace_expr};

#[derive(Clone, Debug, PartialEq, Eq)]
enum Atom {
    Trig {
        kind: FuncKind,
        a: Rat,
        b: Rat,
        shift: Expr,
    },
    InvTrig {
        kind: FuncKind,
        a: Rat,
        b: Rat,
        shift: Expr,
    },
    Linear {
        a: Rat,
        b: Rat,
        shift: Expr,
    },
    SqrtLinear {
        a: Rat,
        b: Rat,
        shift: Expr,
    },
}

impl Atom {
    fn coeffs(&self) -> (&Rat, &Rat, &Expr) {
        match self {
            Self::Trig { a, b, shift, .. }
            | Self::InvTrig { a, b, shift, .. }
            | Self::Linear { a, b, shift }
            | Self::SqrtLinear { a, b, shift } => (a, b, shift),
        }
    }
}

/// Solves a separable 2-atom algebraic trigonometric system `(u, v)`.
pub(super) fn try_separable_uv(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    prob: &Expr,
) -> Option<TrigOutcome> {
    let norm_eqs = normalize_separable_eqs(eqs, x, y);
    let (atom_u, atom_v, u_sym, v_sym, uv_eqs) = extract_uv_system(&norm_eqs, x, y)?;
    let uv_vals = solve_uv_system(&uv_eqs, &u_sym, &v_sym)?;
    if uv_vals.is_empty() {
        return Some(TrigOutcome::NoSolution("trig_sys_no_solution"));
    }
    let params = fresh_params(prob, 2);
    let (pk, pm) = (params.first()?.clone(), params.get(1)?.clone());
    let mut tuples = Vec::new();
    for (u_val, v_val) in uv_vals {
        let Some(u_lines) = lift_atom(&atom_u, &u_val, &pk) else {
            continue;
        };
        let Some(v_lines) = lift_atom(&atom_v, &v_val, &pm) else {
            continue;
        };
        for rhs1 in &u_lines {
            for rhs2 in &v_lines {
                if let Some(t) = invert_linear_angles(&atom_u, rhs1, &atom_v, rhs2, x, y)
                    && !tuples.contains(&t)
                {
                    tuples.push(t);
                }
            }
        }
    }
    Some(if tuples.is_empty() {
        TrigOutcome::NoSolution("trig_sys_no_solution")
    } else {
        TrigOutcome::Tuples(tuples, "trig_sys_separable")
    })
}

fn extract_uv_system(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(Atom, Atom, SymbolId, SymbolId, Vec<Expr>)> {
    let mut cands: Vec<(Expr, Atom)> = Vec::new();
    for eq in eqs {
        collect_atoms(eq, x, y, &mut cands);
    }
    let (u_sym, v_sym) = (SymbolId::new("__uv_u"), SymbolId::new("__uv_v"));
    for i in 0..cands.len() {
        for j in (i + 1)..cands.len() {
            let ((e1, a1), (e2, a2)) = (&cands[i], &cands[j]);
            let ((x1, y1, _), (x2, y2, _)) = (a1.coeffs(), a2.coeffs());
            let det = x1
                .checked_mul(y2)
                .ok()?
                .checked_sub(&x2.checked_mul(y1).ok()?)
                .ok()?;
            if det.is_zero() {
                continue;
            }
            let rw: Vec<Expr> = eqs
                .iter()
                .map(|eq| {
                    let s1 = replace_expr(eq, e1, &Expr::Symbol(u_sym.clone()));
                    replace_expr(&s1, e2, &Expr::Symbol(v_sym.clone()))
                })
                .collect();
            if rw
                .iter()
                .all(|e| !e.free_symbols().contains(x) && !e.free_symbols().contains(y))
            {
                return Some((a1.clone(), a2.clone(), u_sym, v_sym, rw));
            }
        }
    }
    None
}

fn collect_atoms(expr: &Expr, x: &SymbolId, y: &SymbolId, out: &mut Vec<(Expr, Atom)>) {
    if let Some(atom) = match_atom(expr, x, y) {
        if !out.iter().any(|(_, ex)| ex == &atom) {
            out.push((expr.clone(), atom));
        }
        return;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|c| collect_atoms(c, x, y, out));
        }
        Expr::Pow(b, e) => {
            collect_atoms(b, x, y, out);
            collect_atoms(e, x, y, out);
        }
        Expr::Rel(_, l, r) => {
            collect_atoms(l, x, y, out);
            collect_atoms(r, x, y, out);
        }
        _ => {}
    }
}

fn match_atom(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Atom> {
    match expr {
        Expr::Func(
            k @ (FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc),
            a,
        ) if a.len() == 1 => {
            let (cx, cy, sh) = linear_2var(&a[0], x, y)?;
            (!cx.is_zero() || !cy.is_zero()).then_some(Atom::Trig {
                kind: *k,
                a: cx,
                b: cy,
                shift: sh,
            })
        }
        Expr::Func(k @ (FuncKind::Asin | FuncKind::Acos | FuncKind::Atan | FuncKind::Acot), a)
            if a.len() == 1 =>
        {
            let (cx, cy, sh) = linear_2var(&a[0], x, y)?;
            (!cx.is_zero() || !cy.is_zero()).then_some(Atom::InvTrig {
                kind: *k,
                a: cx,
                b: cy,
                shift: sh,
            })
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let (cx, cy, sh) = linear_2var(&a[0], x, y)?;
            (!cx.is_zero() || !cy.is_zero()).then_some(Atom::SqrtLinear {
                a: cx,
                b: cy,
                shift: sh,
            })
        }
        Expr::Symbol(s) if s == x => Some(Atom::Linear {
            a: Rat::one(),
            b: Rat::zero(),
            shift: Expr::int(0),
        }),
        Expr::Symbol(s) if s == y => Some(Atom::Linear {
            a: Rat::zero(),
            b: Rat::one(),
            shift: Expr::int(0),
        }),
        _ => None,
    }
}

fn solve_uv_system(uv_eqs: &[Expr], u: &SymbolId, v: &SymbolId) -> Option<Vec<(Expr, Expr)>> {
    if let Some(pairs) = solve_uv_surd(&uv_eqs[0], &uv_eqs[1], u, v) {
        return Some(pairs);
    }
    let sys = Expr::system(uv_eqs.to_vec());
    let (sol, _) = super::super::api::solve_with_report(&sys, &Opts::new()).ok()?;
    match sol.answer {
        Answer::NoSolution { .. } => Some(Vec::new()),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } if free_vars.is_empty() => Some(vec![(
            assignments.get(u)?.clone(),
            assignments.get(v)?.clone(),
        )]),
        Answer::SolutionTuples { tuples, .. } => tuples
            .into_iter()
            .map(|t| Some((t.get(u)?.clone(), t.get(v)?.clone())))
            .collect(),
        _ => None,
    }
}

fn lift_atom(atom: &Atom, val: &Expr, param: &SymbolId) -> Option<Vec<Expr>> {
    let shift = atom.coeffs().2;
    let sub_shift = |rhs: Expr| {
        canon(&Expr::add(vec![
            rhs,
            Expr::mul(vec![Expr::int(-1), shift.clone()]),
        ]))
        .ok()
    };
    match atom {
        Atom::Linear { .. } => Some(vec![sub_shift(val.clone())?]),
        Atom::SqrtLinear { .. } => {
            let s = QuadSurd::try_from_expr(val).ok()??;
            if s.sign_real().ok()? == Ordering::Less {
                return None;
            }
            Some(vec![sub_shift(s.checked_mul(&s).ok()?.to_expr())?])
        }
        Atom::Trig { kind, .. } => lift_trig_atom(*kind, val, param, &sub_shift),
        Atom::InvTrig { kind, .. } => lift_inv_trig_atom(*kind, val, &sub_shift),
    }
}

fn lift_trig_atom(
    kind: FuncKind,
    val: &Expr,
    param: &SymbolId,
    sub_shift: &impl Fn(Expr) -> Option<Expr>,
) -> Option<Vec<Expr>> {
    let (fk, target) = match kind {
        FuncKind::Sec => (
            FuncKind::Cos,
            canon(&Expr::pow(val.clone(), Expr::int(-1))).ok()?,
        ),
        FuncKind::Csc => (
            FuncKind::Sin,
            canon(&Expr::pow(val.clone(), Expr::int(-1))).ok()?,
        ),
        other => (other, val.clone()),
    };
    let fams = if let Some(s) = QuadSurd::try_from_expr(&target).ok().flatten() {
        match m3_trig_eq_values::solve_value(fk, &s) {
            ValueFamilies::Families(f) => f,
            ValueFamilies::NoSolution => return None,
        }
    } else {
        m3_trig_eq_values::solve_expr(fk, &target)?
    };
    fams.into_iter()
        .map(|(b, p)| {
            sub_shift(Expr::add(vec![
                b,
                Expr::mul(vec![p, Expr::Symbol(param.clone())]),
            ]))
        })
        .collect()
}

fn lift_inv_trig_atom(
    kind: FuncKind,
    val: &Expr,
    sub_shift: &impl Fn(Expr) -> Option<Expr>,
) -> Option<Vec<Expr>> {
    let r = pi_multiple(val)?;
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let ok = match kind {
        FuncKind::Asin => r >= half.neg_val() && r <= half,
        FuncKind::Acos => !r.is_negative() && r <= Rat::one(),
        FuncKind::Atan => r > half.neg_val() && r < half,
        FuncKind::Acot => r.is_positive() && r < Rat::one(),
        _ => false,
    };
    if !ok {
        return None;
    }
    let fwd = match kind {
        FuncKind::Asin => FuncKind::Sin,
        FuncKind::Acos => FuncKind::Cos,
        FuncKind::Atan => FuncKind::Tan,
        _ => FuncKind::Cot,
    };
    Some(vec![sub_shift(
        canon(&Expr::func(fwd, vec![val.clone()])).ok()?,
    )?])
}

fn invert_linear_angles(
    a1: &Atom,
    r1: &Expr,
    a2: &Atom,
    r2: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Tuple> {
    let ((x1, y1, _), (x2, y2, _)) = (a1.coeffs(), a2.coeffs());
    let det = x1
        .checked_mul(y2)
        .ok()?
        .checked_sub(&x2.checked_mul(y1).ok()?)
        .ok()?;
    let inv_det = Rat::one().checked_div(&det).ok()?;
    let xv = canon(&Expr::mul(vec![
        rat_expr(&inv_det),
        Expr::add(vec![
            Expr::mul(vec![rat_expr(y2), r1.clone()]),
            Expr::mul(vec![rat_expr(&y1.neg_val()), r2.clone()]),
        ]),
    ]))
    .ok()?;
    let yv = canon(&Expr::mul(vec![
        rat_expr(&inv_det),
        Expr::add(vec![
            Expr::mul(vec![rat_expr(&x2.neg_val()), r1.clone()]),
            Expr::mul(vec![rat_expr(x1), r2.clone()]),
        ]),
    ]))
    .ok()?;
    let mut t = BTreeMap::new();
    t.insert(x.clone(), xv);
    t.insert(y.clone(), yv);
    Some(t)
}

pub(super) fn collect_func_calls(expr: &Expr, out: &mut Vec<(FuncKind, Expr)>) {
    if let Expr::Func(k, a) = expr
        && a.len() == 1
        && !out.iter().any(|(ok, oa)| ok == k && oa == &a[0])
    {
        out.push((*k, a[0].clone()));
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_func_calls(x, out));
        }
        Expr::Pow(b, e) => {
            collect_func_calls(b, out);
            collect_func_calls(e, out);
        }
        Expr::Rel(_, l, r) => {
            collect_func_calls(l, out);
            collect_func_calls(r, out);
        }
        _ => {}
    }
}
