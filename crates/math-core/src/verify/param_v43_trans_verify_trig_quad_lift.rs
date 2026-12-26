//! Independent TCB quadratic trig root lifting and trig-polynomial rewriting helpers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, PeriodicFamily, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::trig_cert::{VLinAngle, VTrigAtom};
use super::trig_extra::{lift_fam_tcb, unwrap_trig_lin_tcb};
use super::util::{as_i64_tcb, diff_expr_tcb, neg_expr_tcb, pi_expr_tcb};

pub(super) fn lift_tq_root(
    kind: VTrigAtom,
    angle: &VLinAngle,
    v: &QuadSurd,
    e: &Expr,
    k: &SymbolId,
) -> Option<Vec<PeriodicFamily>> {
    match kind {
        VTrigAtom::Tan => Some(vec![lift_fam_tcb(
            Expr::func(FuncKind::Atan, vec![e.clone()]),
            &Rat::one(),
            angle,
            k,
        )?]),
        VTrigAtom::Cot => Some(vec![lift_fam_tcb(
            Expr::func(FuncKind::Acot, vec![e.clone()]),
            &Rat::one(),
            angle,
            k,
        )?]),
        VTrigAtom::Sin => lift_tq_sin(angle, v, e, k),
        VTrigAtom::Cos => lift_tq_cos(angle, v, e, k),
        VTrigAtom::SinSq | VTrigAtom::CosSq => lift_tq_sq(kind == VTrigAtom::SinSq, angle, v, e, k),
    }
}

fn lift_tq_sin(
    angle: &VLinAngle,
    v: &QuadSurd,
    e: &Expr,
    k: &SymbolId,
) -> Option<Vec<PeriodicFamily>> {
    let (zero, one, neg1) = (
        QuadSurd::from_rat(&Rat::zero()),
        QuadSurd::from_rat(&Rat::one()),
        QuadSurd::from_rat(&Rat::from_i64(-1)),
    );
    if v.cmp_real(&neg1).ok()? == Ordering::Less || v.cmp_real(&one).ok()? == Ordering::Greater {
        return Some(Vec::new());
    }
    let two = Rat::from_i64(2);
    let hp = pi_expr_tcb(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    if v.cmp_real(&neg1).ok()? == Ordering::Equal {
        return Some(vec![lift_fam_tcb(neg_expr_tcb(hp), &two, angle, k)?]);
    }
    if v.cmp_real(&one).ok()? == Ordering::Equal {
        return Some(vec![lift_fam_tcb(hp, &two, angle, k)?]);
    }
    if v.cmp_real(&zero).ok()? == Ordering::Equal {
        return Some(vec![lift_fam_tcb(Expr::int(0), &Rat::one(), angle, k)?]);
    }
    let a = Expr::func(FuncKind::Asin, vec![e.clone()]);
    Some(vec![
        lift_fam_tcb(a.clone(), &two, angle, k)?,
        lift_fam_tcb(
            diff_expr_tcb(&Expr::constant(MathConst::Pi), &a),
            &two,
            angle,
            k,
        )?,
    ])
}

fn lift_tq_cos(
    angle: &VLinAngle,
    v: &QuadSurd,
    e: &Expr,
    k: &SymbolId,
) -> Option<Vec<PeriodicFamily>> {
    let (zero, one, neg1) = (
        QuadSurd::from_rat(&Rat::zero()),
        QuadSurd::from_rat(&Rat::one()),
        QuadSurd::from_rat(&Rat::from_i64(-1)),
    );
    if v.cmp_real(&neg1).ok()? == Ordering::Less || v.cmp_real(&one).ok()? == Ordering::Greater {
        return Some(Vec::new());
    }
    let two = Rat::from_i64(2);
    let hp = pi_expr_tcb(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    if v.cmp_real(&neg1).ok()? == Ordering::Equal {
        return Some(vec![lift_fam_tcb(
            Expr::constant(MathConst::Pi),
            &two,
            angle,
            k,
        )?]);
    }
    if v.cmp_real(&one).ok()? == Ordering::Equal {
        return Some(vec![lift_fam_tcb(Expr::int(0), &two, angle, k)?]);
    }
    if v.cmp_real(&zero).ok()? == Ordering::Equal {
        return Some(vec![lift_fam_tcb(hp, &Rat::one(), angle, k)?]);
    }
    let a = Expr::func(FuncKind::Acos, vec![e.clone()]);
    Some(vec![
        lift_fam_tcb(neg_expr_tcb(a.clone()), &two, angle, k)?,
        lift_fam_tcb(a, &two, angle, k)?,
    ])
}

fn lift_tq_sq(
    is_sin_sq: bool,
    angle: &VLinAngle,
    v: &QuadSurd,
    e: &Expr,
    k: &SymbolId,
) -> Option<Vec<PeriodicFamily>> {
    let (zero, one) = (
        QuadSurd::from_rat(&Rat::zero()),
        QuadSurd::from_rat(&Rat::one()),
    );
    if v.cmp_real(&zero).ok()? == Ordering::Less || v.cmp_real(&one).ok()? == Ordering::Greater {
        return Some(Vec::new());
    }
    let hp = pi_expr_tcb(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    if v.cmp_real(&zero).ok()? == Ordering::Equal {
        let b = if is_sin_sq { Expr::int(0) } else { hp };
        return Some(vec![lift_fam_tcb(b, &Rat::one(), angle, k)?]);
    }
    if v.cmp_real(&one).ok()? == Ordering::Equal {
        let b = if is_sin_sq { hp } else { Expr::int(0) };
        return Some(vec![lift_fam_tcb(b, &Rat::one(), angle, k)?]);
    }
    let rt = Expr::func(FuncKind::Sqrt, vec![e.clone()]);
    let inv = Expr::func(
        if is_sin_sq {
            FuncKind::Asin
        } else {
            FuncKind::Acos
        },
        vec![rt],
    );
    Some(vec![
        lift_fam_tcb(neg_expr_tcb(inv.clone()), &Rat::one(), angle, k)?,
        lift_fam_tcb(inv, &Rat::one(), angle, k)?,
    ])
}

pub(super) fn collect_trig_tcb(e: &Expr, v: &SymbolId, out: &mut Vec<(FuncKind, VLinAngle)>) {
    if let Some(p) = unwrap_trig_lin_tcb(e, v) {
        out.push(p);
        return;
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|c| collect_trig_tcb(c, v, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_trig_tcb(a, v, out);
            collect_trig_tcb(b, v, out);
        }
        _ => {}
    }
}

pub(super) fn rw_trig_sq_tcb(
    e: &Expr,
    v: &SymbolId,
    p: FuncKind,
    ang: &VLinAngle,
    t: &SymbolId,
) -> Option<Expr> {
    if let Expr::Pow(b, ex) = e
        && let Some((fk, a2)) = unwrap_trig_lin_tcb(b, v)
        && a2.k == ang.k
        && a2.d_pi == ang.d_pi
        && let Some(pow) = as_i64_tcb(ex)
        && pow > 0
        && pow % 2 == 0
    {
        let bt = if fk == p {
            Expr::Symbol(t.clone())
        } else if matches!(
            (fk, p),
            (FuncKind::Sin, FuncKind::Cos) | (FuncKind::Cos, FuncKind::Sin)
        ) {
            Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), Expr::Symbol(t.clone())]),
            ])
        } else {
            return None;
        };
        return Some(if pow == 2 {
            bt
        } else {
            Expr::pow(bt, Expr::int(pow / 2))
        });
    }
    map_tq(e, |c| rw_trig_sq_tcb(c, v, p, ang, t))
}

pub(super) fn rw_trig_lin_tcb(
    e: &Expr,
    v: &SymbolId,
    p: FuncKind,
    ang: &VLinAngle,
    t: &SymbolId,
) -> Option<Expr> {
    if let Some((fk, a2)) = unwrap_trig_lin_tcb(e, v) {
        return rw_single_trig_lin(fk, &a2, p, ang, t);
    }
    if let Expr::Pow(b, ex) = e
        && let Some((fk, a2)) = unwrap_trig_lin_tcb(b, v)
        && a2.k == ang.k
        && a2.d_pi == ang.d_pi
        && let Some(pow) = as_i64_tcb(ex)
        && pow > 0
        && pow % 2 == 0
        && matches!(
            (fk, p),
            (FuncKind::Sin, FuncKind::Cos) | (FuncKind::Cos, FuncKind::Sin)
        )
    {
        let u = Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::pow(Expr::Symbol(t.clone()), Expr::int(2)),
            ]),
        ]);
        return Some(if pow == 2 {
            u
        } else {
            Expr::pow(u, Expr::int(pow / 2))
        });
    }
    map_tq(e, |c| rw_trig_lin_tcb(c, v, p, ang, t))
}

fn rw_single_trig_lin(
    fk: FuncKind,
    a2: &VLinAngle,
    p: FuncKind,
    ang: &VLinAngle,
    t: &SymbolId,
) -> Option<Expr> {
    if fk == p && a2.k == ang.k && a2.d_pi == ang.d_pi {
        return Some(Expr::Symbol(t.clone()));
    }
    let two = Rat::from_i64(2);
    if fk == FuncKind::Cos
        && a2.k == ang.k.checked_mul(&two).ok()?
        && a2.d_pi == ang.d_pi.checked_mul(&two).ok()?
    {
        let t2 = Expr::pow(Expr::Symbol(t.clone()), Expr::int(2));
        return match p {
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
    None
}

fn map_tq(e: &Expr, mut f: impl FnMut(&Expr) -> Option<Expr>) -> Option<Expr> {
    match e {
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
        _ => Some(e.clone()),
    }
}
