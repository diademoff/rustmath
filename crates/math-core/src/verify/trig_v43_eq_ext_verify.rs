//! Independent TCB verifier entrypoints for v4.3.0 extended trig equations:
//! 1. Boundedness / extrema-lock / `sqrt_vs_aux` (`bounded`).
//! 2. Factored / irreducible polynomial & sum-to-product witnesses (`witness`).
//! 3. Inverse-trig & outer-nested trig equations (`inv`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, MathConst, RelOp, Step, SymbolId,
    VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::obligations::VerificationContext;
use super::tcb_gates_v3::periodic_family_gate_ok;
use super::{domain_check, exact_eval};

#[path = "trig_v43_eq_ext_verify_bounded.rs"]
mod bounded;
#[path = "trig_v43_eq_ext_verify_common.rs"]
mod common;
#[path = "trig_v43_eq_ext_verify_inv.rs"]
mod inv;
#[path = "trig_v43_eq_ext_verify_witness.rs"]
mod witness;

/// Verifies `NoSolutionProof` steps produced by v4.3.0 extended trig routes.
pub(crate) fn check_no_solution(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Some(Answer::NoSolution {
        base_set: BaseSet::Real,
    }) = ctx.answer
    else {
        return None;
    };
    if ctx.active_domain.base_set != BaseSet::Real
        || !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return None;
    }
    let (left, right, var) = eq_single_var(ctx)?;
    let ok = bounded::verify_bounded_no_sol(left, right, &var)
        || witness::verify_witness_no_sol(ctx, step, left, right, &var)
        || inv::verify_inv_or_nested_no_sol(left, right, &var);
    ok.then_some(Ok(Confidence::Proved))
}

/// Verifies `TrigEquationProof` steps produced by v4.3.0 extended trig routes.
pub(crate) fn check_periodic(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Some(Answer::PeriodicSet {
        var,
        families,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return None;
    };
    if ctx.active_domain.base_set != BaseSet::Real
        || !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
        || domain_check::check_domain(ctx.active_domain, ctx.original_problem, &step.after).is_err()
        || !periodic_family_gate_ok(families.is_empty(), step.before == step.after, true)
    {
        return None;
    }
    let (left, right, eq_var) = eq_single_var(ctx)?;
    if *var != eq_var {
        return None;
    }
    let ok = bounded::verify_bounded_periodic(left, right, var, families)
        || witness::verify_witness_periodic(ctx, step, left, right, var, families)
        || inv::verify_nested_trig_periodic(left, right, var, families);
    ok.then_some(Ok(Confidence::Proved))
}

/// Verifies `RootIsolation` steps produced by v4.3.0 inverse-trig routes.
pub(crate) fn check_roots(ctx: &VerificationContext<'_>, _step: &Step) -> bool {
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    if roots.is_empty()
        || roots.iter().any(|r| r.multiplicity != 1)
        || ctx.active_domain.base_set != BaseSet::Real
        || !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return false;
    }
    let Some((left, right, var)) = eq_single_var(ctx) else {
        return false;
    };
    inv::verify_inv_roots(left, right, &var, roots)
}

fn eq_single_var<'a>(ctx: &VerificationContext<'a>) -> Option<(&'a Expr, &'a Expr, SymbolId)> {
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return None;
    };
    let syms = ctx.original_problem.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    if ctx.target_var.is_some_and(|t| *t != var) {
        return None;
    }
    Some((left, right, var))
}

// ---- Shared special-angle solver & exact Ms helpers --------------------

pub(super) type Ms = BTreeMap<i64, Rat>;

pub(super) fn tcb_solve_trig_val(kind: FuncKind, val: &QuadSurd) -> Option<Vec<(Expr, Rat)>> {
    if matches!(kind, FuncKind::Sin | FuncKind::Cos) && !common::within_unit(val) {
        return Some(Vec::new());
    }
    let per = if kind == FuncKind::Tan {
        Rat::one()
    } else {
        Rat::from_i64(2)
    };
    if let Some((alpha, neg)) = tcb_special_angle(kind, val) {
        return special_branches(kind, &alpha, neg, &per);
    }
    let inv = match kind {
        FuncKind::Sin => FuncKind::Asin,
        FuncKind::Cos => FuncKind::Acos,
        _ => FuncKind::Atan,
    };
    let principal = Expr::func(inv, vec![val.to_expr()]);
    Some(match kind {
        FuncKind::Sin => {
            let mir = Expr::add(vec![
                Expr::constant(MathConst::Pi),
                Expr::mul(vec![Expr::int(-1), principal.clone()]),
            ]);
            vec![(principal, per.clone()), (mir, per)]
        }
        FuncKind::Cos => {
            vec![
                (principal.clone(), per.clone()),
                (Expr::mul(vec![Expr::int(-1), principal]), per),
            ]
        }
        _ => vec![(principal, per)],
    })
}

fn special_branches(kind: FuncKind, a: &Rat, neg: bool, per: &Rat) -> Option<Vec<(Expr, Rat)>> {
    let signed = if neg { a.neg_val() } else { a.clone() };
    match kind {
        FuncKind::Sin => {
            let spread = Rat::one()
                .checked_sub(&a.checked_mul(&Rat::from_i64(2)).ok()?)
                .ok()?;
            if spread.is_integer() && spread.numer().to_i64().is_some_and(|n| n % 2 == 0) {
                return Some(vec![(common::pi_expr(&signed), per.clone())]);
            }
            let mir = if neg {
                Rat::one().checked_add(a).ok()?
            } else {
                Rat::one().checked_sub(a).ok()?
            };
            Some(vec![
                (common::pi_expr(&signed), per.clone()),
                (common::pi_expr(&mir), per.clone()),
            ])
        }
        FuncKind::Cos => {
            let (f1, f2) = if neg {
                (
                    Rat::one().checked_sub(a).ok()?,
                    Rat::one().checked_add(a).ok()?,
                )
            } else {
                (a.clone(), a.neg_val())
            };
            let mut out = vec![(common::pi_expr(&f1), per.clone())];
            if f1 != f2 {
                out.push((common::pi_expr(&f2), per.clone()));
            }
            Some(out)
        }
        _ => Some(vec![(common::pi_expr(&signed), per.clone())]),
    }
}

fn tcb_special_angle(kind: FuncKind, val: &QuadSurd) -> Option<(Rat, bool)> {
    if val.is_zero() {
        let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
        return Some((
            if kind == FuncKind::Cos {
                half
            } else {
                Rat::zero()
            },
            false,
        ));
    }
    let neg = val.sign_real().ok()? == Ordering::Less;
    let mag = common::surd_abs(val)?;
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let third = Rat::new(Int::one(), Int::from_i64(3)).ok()?;
    let q2 = QuadSurd::new(Rat::zero(), half.clone(), Int::from_i64(2)).ok()?;
    let q3h = QuadSurd::new(Rat::zero(), half.clone(), Int::from_i64(3)).ok()?;
    let q3 = QuadSurd::new(Rat::zero(), Rat::one(), Int::from_i64(3)).ok()?;
    let q3t = QuadSurd::new(Rat::zero(), third, Int::from_i64(3)).ok()?;
    let one = common::one_surd();
    let (n, d) = match kind {
        FuncKind::Sin if mag == QuadSurd::from_rat(&half) => (1, 6),
        FuncKind::Sin if mag == q2 => (1, 4),
        FuncKind::Sin if mag == q3h => (1, 3),
        FuncKind::Sin if mag == one => (1, 2),
        FuncKind::Cos if mag == one => (0, 1),
        FuncKind::Cos if mag == q3h => (1, 6),
        FuncKind::Cos if mag == q2 => (1, 4),
        FuncKind::Cos if mag == QuadSurd::from_rat(&half) => (1, 3),
        FuncKind::Tan if mag == q3t => (1, 6),
        FuncKind::Tan if mag == one => (1, 4),
        FuncKind::Tan if mag == q3 => (1, 3),
        _ => return None,
    };
    Some((Rat::new(Int::from_i64(n), Int::from_i64(d)).ok()?, neg))
}

pub(super) fn shift_tcb_branch(ub: &Expr, up: &Rat, k: &Rat, b_pi: &Rat) -> Option<(Expr, Rat)> {
    let inv = Rat::one().checked_div(k).ok()?;
    let period = up.checked_div(&k.abs()).ok()?;
    let shifted = if b_pi.is_zero() {
        ub.clone()
    } else {
        Expr::add(vec![
            ub.clone(),
            Expr::mul(vec![Expr::int(-1), common::pi_expr(b_pi)]),
        ])
    };
    let base = if inv.is_one() {
        shifted
    } else {
        Expr::mul(vec![common::rat_to_ast(&inv), shifted])
    };
    Some((base, period))
}

pub(super) fn ms_rat(r: Rat) -> Ms {
    if r.is_zero() {
        BTreeMap::new()
    } else {
        BTreeMap::from([(1, r)])
    }
}

pub(super) fn ms_add(a: &Ms, b: &Ms) -> Option<Ms> {
    let mut out = a.clone();
    for (&d, c) in b {
        let v = out
            .get(&d)
            .cloned()
            .unwrap_or_else(Rat::zero)
            .checked_add(c)
            .ok()?;
        if v.is_zero() {
            out.remove(&d);
        } else {
            out.insert(d, v);
        }
    }
    (out.len() <= 8).then_some(out)
}

pub(super) fn ms_mul(a: &Ms, b: &Ms) -> Option<Ms> {
    let mut out: Ms = BTreeMap::new();
    for (&d1, c1) in a {
        for (&d2, c2) in b {
            let (mut x, mut y) = (d1.abs(), d2.abs());
            while y != 0 {
                (x, y) = (y, x % y);
            }
            let dn = (d1 / x).checked_mul(d2 / x).filter(|&v| v <= 100_000)?;
            let p = c1
                .checked_mul(c2)
                .ok()?
                .checked_mul(&Rat::from_i64(x))
                .ok()?;
            let v = out
                .get(&dn)
                .cloned()
                .unwrap_or_else(Rat::zero)
                .checked_add(&p)
                .ok()?;
            if v.is_zero() {
                out.remove(&dn);
            } else {
                out.insert(dn, v);
            }
        }
    }
    (out.len() <= 8).then_some(out)
}

pub(super) fn ms_to_quad(m: &Ms) -> Option<QuadSurd> {
    let (mut r, mut rad) = (Rat::zero(), None);
    for (&d, c) in m {
        if d == 1 {
            r = c.clone();
        } else if rad.is_none() {
            rad = Some((d, c.clone()));
        } else {
            return None;
        }
    }
    match rad {
        None => Some(QuadSurd::from_rat(&r)),
        Some((d, b)) => QuadSurd::new(r, b, Int::from_i64(d)).ok(),
    }
}

pub(super) fn tcb_ms_from_expr(e: &Expr, depth: usize) -> Option<Ms> {
    if depth > 24 {
        return None;
    }
    match e {
        Expr::Int(v) => Some(ms_rat(Rat::from_int(v.clone()))),
        Expr::Rat(v) => Some(ms_rat(v.clone())),
        Expr::Add(xs) => xs.iter().try_fold(BTreeMap::new(), |a, x| {
            ms_add(&a, &tcb_ms_from_expr(x, depth + 1)?)
        }),
        Expr::Mul(xs) => xs.iter().try_fold(ms_rat(Rat::one()), |a, x| {
            ms_mul(&a, &tcb_ms_from_expr(x, depth + 1)?)
        }),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let q = ms_to_quad(&tcb_ms_from_expr(&a[0], depth + 1)?)?;
            if !q.b().is_zero() || q.a().is_negative() {
                return None;
            }
            if q.a().is_zero() {
                return Some(BTreeMap::new());
            }
            let prod = q.a().numer().checked_mul(&q.a().denom()).ok()?;
            let (k, d) = prod.square_free_part().ok()?;
            let di = d.to_i64().filter(|&v| (1..=100_000).contains(&v))?;
            Some(BTreeMap::from([(di, Rat::new(k, q.a().denom()).ok()?)]))
        }
        Expr::Pow(b, exp) => {
            let ev = exact_eval::constant_rational(exp)?;
            let k = ev.is_integer().then(|| ev.numer().to_i64()).flatten()?;
            if !(0..=6).contains(&k) {
                return None;
            }
            let bv = tcb_ms_from_expr(b, depth + 1)?;
            let mut acc = ms_rat(Rat::one());
            for _ in 0..k {
                acc = ms_mul(&acc, &bv)?;
            }
            Some(acc)
        }
        _ => None,
    }
}
