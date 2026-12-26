//! Pure exact TCB verifier for `SubProof`-backed constant-trig folding and
//! inverse-trig reductions (zero floats, zero canonicalizer imports).

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{BaseSet, Confidence, Expr, FuncKind, RelOp, SubProof, SymbolId, VerifyFailure};
use crate::num::{Int, Rat};

use super::super::{
    domain_check, domain_check_const, eval, exact_eval, obligations::VerificationContext,
    rat_interval,
};
use super::eval_util::{
    any_node, const_eq, flatten_mul, flip_op, is_circ, is_inv_trig, tcb_special_trig,
};

/// Verifies a `SubProof`-backed reduction (`original <=> sub.problem`) and answer equality.
pub(super) fn verify_subproof_rel(
    ctx: &VerificationContext<'_>,
    sub: &SubProof,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Confidence, VerifyFailure> {
    let err = VerifyFailure::IntervalSignMismatch;
    if sub.target_vars.as_slice() != [var.clone()]
        || !domain_check::intrinsic_only(&sub.domain, &sub.problem)
        || ctx.answer != Some(&sub.answer)
    {
        return Err(err);
    }
    if domain_check_const::reject_unsatisfiable_const(ctx.original_problem, BaseSet::Real).is_err()
    {
        return Err(err);
    }
    let ok = match &sub.problem {
        Expr::Rel(sop, sl, sr) if *sop == op => {
            (const_trig_folded_equiv(left, sl) && const_trig_folded_equiv(right, sr))
                || const_log_base_equiv(left, right, sl, sr, var)
                || inv_trig_alg_equiv_rel(left, right, sl, sr)
                || inv_trig_mono_equiv_rel(op, left, right, *sop, sl, sr)
        }
        Expr::Rel(sop, sl, sr) => inv_trig_mono_equiv_rel(op, left, right, *sop, sl, sr),
        Expr::System(mems) => {
            inv_trig_alg_equiv_sys(op, left, right, mems)
                || inv_trig_mono_equiv_sys(op, left, right, mems)
        }
        _ => false,
    };
    ok.then_some(sub.confidence).ok_or(err)
}

/// Checks that `folded` equals `orig` with variable-free trig leaves replaced by exact values.
fn const_trig_folded_equiv(orig: &Expr, folded: &Expr) -> bool {
    if orig == folded {
        return true;
    }
    if orig.free_symbols().is_empty() && folded.free_symbols().is_empty() {
        return const_eq(orig, folded);
    }
    match (orig, folded) {
        (Expr::Add(a), Expr::Add(b)) | (Expr::Mul(a), Expr::Mul(b)) if a.len() == b.len() => {
            a.iter().zip(b).all(|(x, y)| const_trig_folded_equiv(x, y))
        }
        (Expr::Pow(a1, a2), Expr::Pow(b1, b2)) => {
            const_trig_folded_equiv(a1, b1) && const_trig_folded_equiv(a2, b2)
        }
        (Expr::Func(k1, a), Expr::Func(k2, b)) if k1 == k2 && a.len() == b.len() => {
            a.iter().zip(b).all(|(x, y)| const_trig_folded_equiv(x, y))
        }
        _ => false,
    }
}

/// Certifies `c1*log(U, B) op c2*log(V, B) <=> d1*log(U', B') op d2*log(V', B')`
/// when `B, B'` are certified on the same side of `1` via `rat_interval`.
fn const_log_base_equiv(l: &Expr, r: &Expr, sl: &Expr, sr: &Expr, var: &SymbolId) -> bool {
    let (Some((c1, u1, b1)), Some((c2, u2, b2))) =
        (scaled_log_parts(l, var), scaled_log_parts(r, var))
    else {
        return false;
    };
    let (Some((d1, su1, sb1)), Some((d2, su2, sb2))) =
        (scaled_log_parts(sl, var), scaled_log_parts(sr, var))
    else {
        return false;
    };
    if !const_eq(&b1, &b2)
        || !const_eq(&sb1, &sb2)
        || !c1.is_positive()
        || !c2.is_positive()
        || !d1.is_positive()
        || !d2.is_positive()
    {
        return false;
    }
    let ratio_ok = c1.checked_mul(&d2).ok() == c2.checked_mul(&d1).ok();
    let args_ok = eval::equivalent(&u1, &su1) && eval::equivalent(&u2, &su2);
    let (Some(s_orig), Some(s_sub)) = (log_base_side_certified(&b1), log_base_side_certified(&sb1))
    else {
        return false;
    };
    ratio_ok && args_ok && s_orig == s_sub
}

fn log_base_side_certified(base: &Expr) -> Option<Ordering> {
    if !base.free_symbols().is_empty() {
        return None;
    }
    let (lo, hi) = rat_interval::rat_interval(base, 0)?;
    if lo.is_positive() && hi < Rat::one() {
        Some(Ordering::Less)
    } else if lo > Rat::one() {
        Some(Ordering::Greater)
    } else {
        None
    }
}

fn scaled_log_parts(expr: &Expr, var: &SymbolId) -> Option<(Rat, Expr, Expr)> {
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    let (mut c, mut log_p) = (Rat::one(), None);
    for f in fs {
        if let Some(r) = exact_eval::constant_rational(f) {
            c = c.checked_mul(&r).ok()?;
        } else if let Expr::Func(FuncKind::Log, a) = f
            && a.len() == 2
            && a[1].free_symbols().is_empty()
            && a[0].free_symbols().contains(var)
            && log_p.is_none()
        {
            log_p = Some((&a[0], &a[1]));
        } else {
            return None;
        }
    }
    let (arg, base) = log_p?;
    match arg {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            Some((c.checked_mul(&half).ok()?, a[0].clone(), base.clone()))
        }
        _ => Some((c, arg.clone(), base.clone())),
    }
}

fn inv_trig_alg_equiv_rel(l: &Expr, r: &Expr, sl: &Expr, sr: &Expr) -> bool {
    let mut unit_args = Vec::new();
    let (Some(rl), Some(rr)) = (
        rewrite_tcb_trig_inv(l, &mut unit_args),
        rewrite_tcb_trig_inv(r, &mut unit_args),
    ) else {
        return false;
    };
    if !eval::equivalent(&rl, sl) || !eval::equivalent(&rr, sr) {
        return false;
    }
    // Every eliminated `asin(u)`/`acos(u)` must retain its `1 - u^2 >= 0` guard in `sl, sr`.
    unit_args.iter().all(|u| {
        let rad = Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), Expr::pow(u.clone(), Expr::int(2))]),
        ]);
        has_equiv_sqrt(sl, &rad) || has_equiv_sqrt(sr, &rad)
    })
}

fn inv_trig_alg_equiv_sys(op: RelOp, l: &Expr, r: &Expr, mems: &[Expr]) -> bool {
    let mut unit_args = Vec::new();
    let (Some(rl), Some(rr)) = (
        rewrite_tcb_trig_inv(l, &mut unit_args),
        rewrite_tcb_trig_inv(r, &mut unit_args),
    ) else {
        return false;
    };
    let Some((Expr::Rel(mop, ml, mr), rest)) = mems.split_first() else {
        return false;
    };
    *mop == op
        && eval::equivalent(&rl, ml)
        && eval::equivalent(&rr, mr)
        && unit_args_bounded_by(rest, &unit_args)
}

fn has_equiv_sqrt(e: &Expr, target: &Expr) -> bool {
    any_node(
        e,
        &|x| matches!(x, Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && eval::equivalent(&a[0], target)),
    )
}

fn rewrite_tcb_trig_inv(e: &Expr, unit_args: &mut Vec<Expr>) -> Option<Expr> {
    match e {
        Expr::Func(outer, args) if args.len() == 1 && is_circ(*outer) => {
            tcb_alg_trig_inv(*outer, &args[0], unit_args)
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_tcb_trig_inv(x, unit_args))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_tcb_trig_inv(x, unit_args))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, p) => Some(Expr::pow(
            rewrite_tcb_trig_inv(b, unit_args)?,
            rewrite_tcb_trig_inv(p, unit_args)?,
        )),
        Expr::Func(k, _) if is_inv_trig(*k) => None,
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|x| rewrite_tcb_trig_inv(x, unit_args))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => Some(e.clone()),
    }
}

fn tcb_alg_trig_inv(outer: FuncKind, arg: &Expr, unit_args: &mut Vec<Expr>) -> Option<Expr> {
    let (scale, inner, u) = tcb_split_scaled_inv(arg)?;
    if matches!(inner, FuncKind::Asin | FuncKind::Acos) && !unit_args.contains(&u) {
        unit_args.push(u.clone());
    }
    let rad = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), Expr::pow(u.clone(), Expr::int(2))]),
        ])],
    );
    if scale == Rat::one() {
        return match (outer, inner) {
            (FuncKind::Sin, FuncKind::Asin)
            | (FuncKind::Cos, FuncKind::Acos)
            | (FuncKind::Tan, FuncKind::Atan)
            | (FuncKind::Cot, FuncKind::Acot) => Some(u),
            (FuncKind::Cos, FuncKind::Asin) | (FuncKind::Sin, FuncKind::Acos) => Some(rad),
            _ => None,
        };
    }
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    if scale == half && inner == FuncKind::Acos {
        let num = match outer {
            FuncKind::Sin => Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), u])]),
            FuncKind::Cos => Expr::add(vec![Expr::int(1), u]),
            _ => return None,
        };
        return Some(Expr::func(
            FuncKind::Sqrt,
            vec![Expr::mul(vec![Expr::rat(1, 2), num])],
        ));
    }
    if scale == Rat::from_i64(2) && matches!(inner, FuncKind::Asin | FuncKind::Acos) {
        return tcb_double_trig_inv(outer, inner, u, rad);
    }
    None
}

fn tcb_double_trig_inv(outer: FuncKind, inner: FuncKind, u: Expr, rad: Expr) -> Option<Expr> {
    match (outer, inner) {
        (FuncKind::Cos, FuncKind::Asin) => Some(Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-2), Expr::pow(u, Expr::int(2))]),
        ])),
        (FuncKind::Cos, FuncKind::Acos) => Some(Expr::add(vec![
            Expr::mul(vec![Expr::int(2), Expr::pow(u, Expr::int(2))]),
            Expr::int(-1),
        ])),
        (FuncKind::Sin, FuncKind::Asin | FuncKind::Acos) => {
            Some(Expr::mul(vec![Expr::int(2), u, rad]))
        }
        _ => None,
    }
}

pub(super) fn tcb_split_scaled_inv(expr: &Expr) -> Option<(Rat, FuncKind, Expr)> {
    if let Expr::Func(k, a) = expr
        && is_inv_trig(*k)
        && a.len() == 1
    {
        return Some((Rat::one(), *k, a[0].clone()));
    }
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    let (mut coeff, mut found) = (Rat::one(), None);
    for f in fs {
        if let Some(r) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if found.is_none()
            && let Expr::Func(k, a) = f
            && is_inv_trig(*k)
            && a.len() == 1
        {
            found = Some((*k, a[0].clone()));
        } else {
            return None;
        }
    }
    let (k, u) = found?;
    Some((coeff, k, u))
}

fn inv_trig_mono_equiv_rel(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    sop: RelOp,
    sl: &Expr,
    sr: &Expr,
) -> bool {
    match (l, r) {
        (Expr::Func(k1, a1), Expr::Func(k2, a2))
            if k1 == k2
                && matches!(k1, FuncKind::Atan | FuncKind::Acot)
                && a1.len() == 1
                && a2.len() == 1 =>
        {
            let eff = if *k1 == FuncKind::Atan {
                op
            } else {
                flip_op(op)
            };
            sop == eff && eval::equivalent(&a1[0], sl) && eval::equivalent(&a2[0], sr)
        }
        (Expr::Func(k, a), c)
            if matches!(k, FuncKind::Atan | FuncKind::Acot)
                && a.len() == 1
                && c.free_symbols().is_empty() =>
        {
            inv_const_match(*k, &a[0], op, c, sop, sl, sr)
        }
        (c, Expr::Func(k, a))
            if matches!(k, FuncKind::Atan | FuncKind::Acot)
                && a.len() == 1
                && c.free_symbols().is_empty() =>
        {
            inv_const_match(*k, &a[0], flip_op(op), c, sop, sl, sr)
        }
        _ => false,
    }
}

fn inv_trig_mono_equiv_sys(op: RelOp, l: &Expr, r: &Expr, mems: &[Expr]) -> bool {
    let Some((Expr::Rel(mop, ml, mr), rest)) = mems.split_first() else {
        return false;
    };
    match (l, r) {
        (Expr::Func(k1, a1), Expr::Func(k2, a2))
            if k1 == k2
                && matches!(k1, FuncKind::Asin | FuncKind::Acos)
                && a1.len() == 1
                && a2.len() == 1 =>
        {
            let eff = if *k1 == FuncKind::Asin {
                op
            } else {
                flip_op(op)
            };
            *mop == eff
                && eval::equivalent(&a1[0], ml)
                && eval::equivalent(&a2[0], mr)
                && unit_args_bounded_by(rest, &[a1[0].clone(), a2[0].clone()])
        }
        (Expr::Func(k, a), c)
            if matches!(k, FuncKind::Asin | FuncKind::Acos)
                && a.len() == 1
                && c.free_symbols().is_empty() =>
        {
            inv_const_match(*k, &a[0], op, c, *mop, ml, mr)
                && unit_args_bounded_by(rest, &[a[0].clone()])
        }
        (c, Expr::Func(k, a))
            if matches!(k, FuncKind::Asin | FuncKind::Acos)
                && a.len() == 1
                && c.free_symbols().is_empty() =>
        {
            inv_const_match(*k, &a[0], flip_op(op), c, *mop, ml, mr)
                && unit_args_bounded_by(rest, &[a[0].clone()])
        }
        _ => false,
    }
}

fn inv_const_match(
    k: FuncKind,
    u: &Expr,
    op: RelOp,
    c: &Expr,
    sop: RelOp,
    sl: &Expr,
    sr: &Expr,
) -> bool {
    let (trig_k, eff) = match k {
        FuncKind::Asin => (FuncKind::Sin, op),
        FuncKind::Acos => (FuncKind::Cos, flip_op(op)),
        FuncKind::Atan => (FuncKind::Tan, op),
        FuncKind::Acot => (FuncKind::Cot, flip_op(op)),
        _ => return false,
    };
    let Some(expected) = tcb_special_trig(trig_k, c) else {
        return false;
    };
    sop == eff && eval::equivalent(u, sl) && const_eq(&expected, sr)
}

fn unit_args_bounded_by(mems: &[Expr], args: &[Expr]) -> bool {
    if mems.len() != args.len() * 2 {
        return false;
    }
    args.iter().all(|u| {
        let has_lo = mems.iter().any(|m| {
            matches!(m, Expr::Rel(RelOp::Ge, a, b) if eval::equivalent(a, u) && eval::equivalent(b, &Expr::int(-1)))
        });
        let has_hi = mems.iter().any(|m| {
            matches!(m, Expr::Rel(RelOp::Le, a, b) if eval::equivalent(a, u) && eval::equivalent(b, &Expr::int(1)))
        });
        has_lo && has_hi
    })
}
