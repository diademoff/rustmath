//! Trigonometric root lifting and trig-polynomial rewriting helpers for `trig_quad`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Answer, Completeness, Expr, FuncKind, MathConst, PeriodicFamily, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::exp_cells::no_sol;
use super::trig_angle::{LinAngle, lift_family, unwrap_trig_lin};
use super::trig_quad::{TrigAtomKind, TrigQuadModel};
use super::util::{as_exact_i64, clean_expr, neg_expr, pi_expr};

/// Lifts a list of `(sample_val, symbolic_expr)` roots of `t` into a `PeriodicSet`.
pub(super) fn lift_trig_roots(
    m: &TrigQuadModel,
    roots: &[(QuadSurd, Expr)],
    var: &SymbolId,
    k_sym: &SymbolId,
) -> Option<Answer> {
    let mut fams = Vec::new();
    for (v, e) in roots {
        fams.extend(lift_one_trig_root(m.kind, &m.angle, v, e, k_sym)?);
    }
    if fams.is_empty() {
        return Some(no_sol());
    }
    Some(Answer::PeriodicSet {
        var: var.clone(),
        families: fams,
        completeness: Completeness::Complete,
    })
}

fn lift_one_trig_root(
    kind: TrigAtomKind,
    angle: &LinAngle,
    v: &QuadSurd,
    e: &Expr,
    k_sym: &SymbolId,
) -> Option<Vec<PeriodicFamily>> {
    match kind {
        TrigAtomKind::Tan => Some(vec![lift_family(
            Expr::func(FuncKind::Atan, vec![e.clone()]),
            &Rat::one(),
            angle,
            k_sym,
        )?]),
        TrigAtomKind::Cot => Some(vec![lift_family(
            Expr::func(FuncKind::Acot, vec![e.clone()]),
            &Rat::one(),
            angle,
            k_sym,
        )?]),
        TrigAtomKind::Sin => lift_sin_root(angle, v, e, k_sym),
        TrigAtomKind::Cos => lift_cos_root(angle, v, e, k_sym),
        TrigAtomKind::SinSq | TrigAtomKind::CosSq => {
            lift_sq_root(kind == TrigAtomKind::SinSq, angle, v, e, k_sym)
        }
    }
}

fn lift_sin_root(
    angle: &LinAngle,
    v: &QuadSurd,
    e: &Expr,
    k_sym: &SymbolId,
) -> Option<Vec<PeriodicFamily>> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let one = QuadSurd::from_rat(&Rat::one());
    let neg1 = QuadSurd::from_rat(&Rat::from_i64(-1));
    if v.cmp_real(&neg1).ok()? == Ordering::Less || v.cmp_real(&one).ok()? == Ordering::Greater {
        return Some(Vec::new());
    }
    let two = Rat::from_i64(2);
    let half_pi = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    if v.cmp_real(&neg1).ok()? == Ordering::Equal {
        return Some(vec![lift_family(neg_expr(half_pi), &two, angle, k_sym)?]);
    }
    if v.cmp_real(&one).ok()? == Ordering::Equal {
        return Some(vec![lift_family(half_pi, &two, angle, k_sym)?]);
    }
    if v.cmp_real(&zero).ok()? == Ordering::Equal {
        return Some(vec![lift_family(Expr::int(0), &Rat::one(), angle, k_sym)?]);
    }
    let a = Expr::func(FuncKind::Asin, vec![e.clone()]);
    let b = clean_expr(Expr::add(vec![
        Expr::constant(MathConst::Pi),
        neg_expr(a.clone()),
    ]));
    Some(vec![
        lift_family(a, &two, angle, k_sym)?,
        lift_family(b, &two, angle, k_sym)?,
    ])
}

fn lift_cos_root(
    angle: &LinAngle,
    v: &QuadSurd,
    e: &Expr,
    k_sym: &SymbolId,
) -> Option<Vec<PeriodicFamily>> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let one = QuadSurd::from_rat(&Rat::one());
    let neg1 = QuadSurd::from_rat(&Rat::from_i64(-1));
    if v.cmp_real(&neg1).ok()? == Ordering::Less || v.cmp_real(&one).ok()? == Ordering::Greater {
        return Some(Vec::new());
    }
    let two = Rat::from_i64(2);
    let half_pi = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    if v.cmp_real(&neg1).ok()? == Ordering::Equal {
        return Some(vec![lift_family(
            Expr::constant(MathConst::Pi),
            &two,
            angle,
            k_sym,
        )?]);
    }
    if v.cmp_real(&one).ok()? == Ordering::Equal {
        return Some(vec![lift_family(Expr::int(0), &two, angle, k_sym)?]);
    }
    if v.cmp_real(&zero).ok()? == Ordering::Equal {
        return Some(vec![lift_family(half_pi, &Rat::one(), angle, k_sym)?]);
    }
    let a = Expr::func(FuncKind::Acos, vec![e.clone()]);
    Some(vec![
        lift_family(neg_expr(a.clone()), &two, angle, k_sym)?,
        lift_family(a, &two, angle, k_sym)?,
    ])
}

fn lift_sq_root(
    is_sin_sq: bool,
    angle: &LinAngle,
    v: &QuadSurd,
    e: &Expr,
    k_sym: &SymbolId,
) -> Option<Vec<PeriodicFamily>> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let one = QuadSurd::from_rat(&Rat::one());
    if v.cmp_real(&zero).ok()? == Ordering::Less || v.cmp_real(&one).ok()? == Ordering::Greater {
        return Some(Vec::new());
    }
    let half_pi = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    if v.cmp_real(&zero).ok()? == Ordering::Equal {
        let b = if is_sin_sq { Expr::int(0) } else { half_pi };
        return Some(vec![lift_family(b, &Rat::one(), angle, k_sym)?]);
    }
    if v.cmp_real(&one).ok()? == Ordering::Equal {
        let b = if is_sin_sq { half_pi } else { Expr::int(0) };
        return Some(vec![lift_family(b, &Rat::one(), angle, k_sym)?]);
    }
    let rt = clean_expr(Expr::func(FuncKind::Sqrt, vec![e.clone()]));
    let inv = Expr::func(
        if is_sin_sq {
            FuncKind::Asin
        } else {
            FuncKind::Acos
        },
        vec![rt],
    );
    Some(vec![
        lift_family(neg_expr(inv.clone()), &Rat::one(), angle, k_sym)?,
        lift_family(inv, &Rat::one(), angle, k_sym)?,
    ])
}

/// Finds the lowest-frequency trigonometric atom in `expr`.
pub(super) fn find_primary_trig_atom(expr: &Expr, var: &SymbolId) -> Option<(FuncKind, LinAngle)> {
    let mut found = Vec::new();
    collect_trig_atoms(expr, var, &mut found);
    if found.is_empty() {
        return None;
    }
    found.sort_by_key(|a| a.1.k.abs());
    Some(found.remove(0))
}

fn collect_trig_atoms(expr: &Expr, var: &SymbolId, out: &mut Vec<(FuncKind, LinAngle)>) {
    if let Some(pair) = unwrap_trig_lin(expr, var) {
        out.push(pair);
        return;
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for x in xs {
                collect_trig_atoms(x, var, out);
            }
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_trig_atoms(a, var, out);
            collect_trig_atoms(b, var, out);
        }
        _ => {}
    }
}

/// Rewrites even powers of `sin`/`cos(angle)` into polynomial expressions in `t = primary^2`.
pub(super) fn replace_trig_sq(
    expr: &Expr,
    var: &SymbolId,
    primary: FuncKind,
    angle: &LinAngle,
    t_sym: &SymbolId,
) -> Option<Expr> {
    if let Expr::Pow(b, e) = expr
        && let Some((fk, ang)) = unwrap_trig_lin(b, var)
        && ang.k == angle.k
        && ang.d_pi == angle.d_pi
        && let Some(p) = as_exact_i64(e)
        && p > 0
        && p % 2 == 0
    {
        let base_t = if fk == primary {
            Expr::Symbol(t_sym.clone())
        } else if matches!(
            (fk, primary),
            (FuncKind::Sin, FuncKind::Cos) | (FuncKind::Cos, FuncKind::Sin)
        ) {
            Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), Expr::Symbol(t_sym.clone())]),
            ])
        } else {
            return None;
        };
        return Some(if p == 2 {
            base_t
        } else {
            Expr::pow(base_t, Expr::int(p / 2))
        });
    }
    map_children(expr, |c| replace_trig_sq(c, var, primary, angle, t_sym))
}

/// Rewrites linear trig atoms, double-angle `cos(2u)`, and Pythagorean squares into `t`.
pub(super) fn replace_trig_linear(
    expr: &Expr,
    var: &SymbolId,
    primary: FuncKind,
    angle: &LinAngle,
    t_sym: &SymbolId,
) -> Option<Expr> {
    if let Some((fk, ang)) = unwrap_trig_lin(expr, var) {
        if fk == primary && ang.k == angle.k && ang.d_pi == angle.d_pi {
            return Some(Expr::Symbol(t_sym.clone()));
        }
        let two_k = angle.k.checked_mul(&Rat::from_i64(2)).ok()?;
        let two_d = angle.d_pi.checked_mul(&Rat::from_i64(2)).ok()?;
        if fk == FuncKind::Cos && ang.k == two_k && ang.d_pi == two_d {
            let t2 = Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(2));
            return match primary {
                FuncKind::Sin => Some(Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-2), t2]),
                ])),
                FuncKind::Cos => Some(Expr::add(vec![
                    Expr::mul(vec![Expr::int(2), t2]),
                    Expr::int(-1),
                ])),
                _ => None,
            };
        }
    }
    if let Expr::Pow(b, e) = expr
        && let Some((fk, ang)) = unwrap_trig_lin(b, var)
        && ang.k == angle.k
        && ang.d_pi == angle.d_pi
        && let Some(p) = as_exact_i64(e)
        && p > 0
        && p % 2 == 0
        && matches!(
            (fk, primary),
            (FuncKind::Sin, FuncKind::Cos) | (FuncKind::Cos, FuncKind::Sin)
        )
    {
        let u = Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::pow(Expr::Symbol(t_sym.clone()), Expr::int(2)),
            ]),
        ]);
        return Some(if p == 2 {
            u
        } else {
            Expr::pow(u, Expr::int(p / 2))
        });
    }
    map_children(expr, |c| replace_trig_linear(c, var, primary, angle, t_sym))
}

fn map_children(expr: &Expr, mut f: impl FnMut(&Expr) -> Option<Expr>) -> Option<Expr> {
    match expr {
        Expr::Add(xs) => Some(Expr::add(
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(f(a)?, f(b)?)),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter().map(&mut f).collect::<Option<Vec<_>>>()?,
        )),
        _ => Some(expr.clone()),
    }
}
