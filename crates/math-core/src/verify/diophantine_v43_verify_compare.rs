//! Independent TCB verifier for extended `compare_real(lhs, rhs)` involving
//! special-angle trig, prime-power logarithms, nth-root lifting, and quadratic
//! `opt_min`/`opt_max` root expressions.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    Answer, Confidence, Expr, FuncKind, MathConst, RelOp, Step, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::compare_verify::prove_real_ordering;
use super::super::numeric_eval::rat_expr;
use super::super::obligations::VerificationContext;
use super::super::rat_interval;
use super::parse::{const_i64, const_rat, diff_expr};

/// Independently verifies extended `compare_real` conclusions under `NumberTheoryCheck`.
pub(super) fn check_compare_ext(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = ctx.original_problem
    else {
        return None;
    };
    if !matches!(name.as_str(), "compare" | "compare_real") || args.len() != 2 {
        return None;
    }
    let (lhs, rhs) = (&args[0], &args[1]);
    let Some(lhs_f) = fold_exact_const(lhs, 0) else {
        return Some(Err(VerifyFailure::NonZeroResidual));
    };
    let Some(rhs_f) = fold_exact_const(rhs, 0) else {
        return Some(Err(VerifyFailure::NonZeroResidual));
    };
    let Some(expected_ord) = prove_folded_ordering(&lhs_f, &rhs_f) else {
        return Some(Err(VerifyFailure::NonZeroResidual));
    };
    let want_op = match expected_ord {
        Ordering::Less => RelOp::Lt,
        Ordering::Equal => RelOp::Eq,
        Ordering::Greater => RelOp::Gt,
    };
    let want_rel = Expr::rel(want_op, lhs.clone(), rhs.clone());
    let ok = step.after == want_rel
        && match ctx.answer {
            Some(Answer::Expr(ans)) => ans == &want_rel,
            None => true,
            _ => false,
        };
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NonZeroResidual)
    })
}

fn prove_folded_ordering(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    if let Some(ord) = prove_real_ordering(lhs, rhs, 0) {
        return Some(ord);
    }
    let diff = diff_expr(lhs, rhs);
    if rat_interval::is_interval_positive(&diff) {
        return Some(Ordering::Greater);
    }
    if rat_interval::is_interval_negative(&diff) {
        return Some(Ordering::Less);
    }
    None
}

fn fold_exact_const(expr: &Expr, depth: usize) -> Option<Expr> {
    if depth > 24 {
        return None;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) => Some(expr.clone()),
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| fold_exact_const(x, depth + 1))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| fold_exact_const(x, depth + 1))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            fold_exact_const(b, depth + 1)?,
            fold_exact_const(e, depth + 1)?,
        )),
        Expr::Func(kind, args) => fold_func(*kind, args, depth + 1),
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if matches!(name.as_str(), "opt_min" | "opt_max") && args.len() == 1 => {
            fold_opt_quad_root(&args[0], name.as_str() == "opt_min")
        }
        _ => None,
    }
}

fn fold_func(kind: FuncKind, args: &[Expr], depth: usize) -> Option<Expr> {
    match (kind, args) {
        (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot, [arg]) => {
            let mult = pi_multiple_flat(arg)?;
            eval_special_trig(kind, &mult)
        }
        (FuncKind::Log, [arg, base]) => {
            let fa = fold_exact_const(arg, depth)?;
            let fb = fold_exact_const(base, depth)?;
            Some(rat_expr(&exact_log_rat(&fb, &fa)?))
        }
        (FuncKind::Sqrt, [arg]) => Some(Expr::func(
            FuncKind::Sqrt,
            vec![fold_exact_const(arg, depth)?],
        )),
        (FuncKind::Root, [deg, arg]) => Some(Expr::func(
            FuncKind::Root,
            vec![deg.clone(), fold_exact_const(arg, depth)?],
        )),
        (FuncKind::Abs, [arg]) => Some(Expr::func(
            FuncKind::Abs,
            vec![fold_exact_const(arg, depth)?],
        )),
        _ => None,
    }
}

fn pi_multiple_flat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Const(MathConst::Pi) => Some(Rat::one()),
        Expr::Add(xs) => {
            let mut acc = Rat::zero();
            for x in xs {
                acc = acc.checked_add(&pi_multiple_flat(x)?).ok()?;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut flat = Vec::new();
            flatten_mul(xs, &mut flat);
            let mut coeff = Rat::one();
            let mut pi_count = 0usize;
            for item in flat {
                if matches!(item, Expr::Const(MathConst::Pi)) {
                    pi_count += 1;
                } else {
                    coeff = coeff.checked_mul(&const_rat(item)?).ok()?;
                }
            }
            (pi_count == 1).then_some(coeff)
        }
        other => const_rat(other).filter(Rat::is_zero),
    }
}

fn flatten_mul<'a>(items: &'a [Expr], out: &mut Vec<&'a Expr>) {
    for it in items {
        if let Expr::Mul(sub) = it {
            flatten_mul(sub, out);
        } else {
            out.push(it);
        }
    }
}

fn eval_special_trig(kind: FuncKind, mult: &Rat) -> Option<Expr> {
    let scaled = mult.checked_mul(&Rat::from_i64(12)).ok()?;
    if !scaled.is_integer() {
        return None;
    }
    let idx = scaled
        .numer()
        .checked_rem_euclid(&Int::from_i64(24))
        .ok()?
        .to_i64()?;
    let (s, c) = sin_cos_12th(idx)?;
    match kind {
        FuncKind::Sin => Some(s.to_expr()),
        FuncKind::Cos => Some(c.to_expr()),
        FuncKind::Tan => (!c.is_zero())
            .then(|| s.checked_div(&c).ok())
            .flatten()
            .map(|v| v.to_expr()),
        FuncKind::Cot => (!s.is_zero())
            .then(|| c.checked_div(&s).ok())
            .flatten()
            .map(|v| v.to_expr()),
        _ => None,
    }
}

fn sin_cos_12th(idx: i64) -> Option<(QuadSurd, QuadSurd)> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let s2 = QuadSurd::new(Rat::zero(), half.clone(), Int::from_i64(2)).ok()?;
    let s3 = QuadSurd::new(Rat::zero(), half.clone(), Int::from_i64(3)).ok()?;
    let z = QuadSurd::from_rat(&Rat::zero());
    let o = QuadSurd::from_rat(&Rat::one());
    let h = QuadSurd::from_rat(&half);
    let neg = |v: &QuadSurd| QuadSurd::from_rat(&Rat::zero()).checked_sub(v).ok();
    let (s, c) = match idx % 12 {
        0 => (z, o),
        2 => (h, s3),
        3 => (s2.clone(), s2),
        4 => (s3, h),
        6 => (o, z),
        8 => (s3, neg(&h)?),
        9 => (s2.clone(), neg(&s2)?),
        10 => (h, neg(&s3)?),
        _ => return None,
    };
    if idx >= 12 {
        Some((neg(&s)?, neg(&c)?))
    } else {
        Some((s, c))
    }
}

fn exact_log_rat(base: &Expr, arg: &Expr) -> Option<Rat> {
    let mut pb = BTreeMap::new();
    let mut pa = BTreeMap::new();
    collect_prime_exps(base, &Rat::one(), &mut pb)?;
    collect_prime_exps(arg, &Rat::one(), &mut pa)?;
    pb.retain(|_, v| !v.is_zero());
    pa.retain(|_, v| !v.is_zero());
    if pb.is_empty() || pb.len() != pa.len() {
        return None;
    }
    let mut ratio: Option<Rat> = None;
    for (p, eb) in &pb {
        let ea = pa.get(p)?;
        let cur = ea.checked_div(eb).ok()?;
        match &ratio {
            None => ratio = Some(cur),
            Some(prev) if *prev != cur => return None,
            _ => {}
        }
    }
    ratio
}

fn collect_prime_exps(expr: &Expr, scale: &Rat, out: &mut BTreeMap<i64, Rat>) -> Option<()> {
    if let Some(r) = const_rat(expr) {
        if !r.is_positive() {
            return None;
        }
        factor_positive_int(r.numer().to_i64()?, scale, out)?;
        factor_positive_int(r.denom().to_i64()?, &scale.neg_val(), out)?;
        return Some(());
    }
    match expr {
        Expr::Mul(xs) => {
            for x in xs {
                collect_prime_exps(x, scale, out)?;
            }
            Some(())
        }
        Expr::Pow(b, e) => {
            let ev = const_rat(e)?;
            collect_prime_exps(b, &scale.checked_mul(&ev).ok()?, out)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            collect_prime_exps(&args[0], &scale.checked_mul(&half).ok()?, out)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let d = const_i64(&args[0])?;
            if d < 2 {
                return None;
            }
            let inv = Rat::new(Int::one(), Int::from_i64(d)).ok()?;
            collect_prime_exps(&args[1], &scale.checked_mul(&inv).ok()?, out)
        }
        _ => None,
    }
}

fn factor_positive_int(mut n: i64, scale: &Rat, out: &mut BTreeMap<i64, Rat>) -> Option<()> {
    if n <= 0 {
        return None;
    }
    let mut p = 2i64;
    while p.saturating_mul(p) <= n && p <= 10_000 {
        let mut count = 0i64;
        while n % p == 0 {
            n /= p;
            count += 1;
        }
        if count > 0 {
            let delta = scale.checked_mul(&Rat::from_i64(count)).ok()?;
            let slot = out.entry(p).or_insert_with(Rat::zero);
            *slot = slot.checked_add(&delta).ok()?;
        }
        p = if p == 2 { 3 } else { p + 2 };
    }
    if n > 1 {
        let slot = out.entry(n).or_insert_with(Rat::zero);
        *slot = slot.checked_add(scale).ok()?;
    }
    Some(())
}

/// Evaluates & certifies `opt_min`/`opt_max` quadratic root by checking `a*r^2 + b*r + c == 0`.
fn fold_opt_quad_root(set_expr: &Expr, want_min: bool) -> Option<Expr> {
    let (x_var, eq) = extract_set_builder_eq(set_expr)?;
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let poly = UniPoly::from_expr(&diff_expr(l, r), &x_var)
        .ok()
        .flatten()?;
    if poly.degree() != Some(2) {
        return None;
    }
    let (a, b, c) = (poly.coeff(2), poly.coeff(1), poly.coeff(0));
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &Rat::from_i64(4)
                .checked_mul(&a)
                .ok()?
                .checked_mul(&c)
                .ok()?,
        )
        .ok()?;
    if disc.is_negative() {
        return None;
    }
    let sd = QuadSurd::from_sqrt_rat(&disc).ok()?;
    let two_a = QuadSurd::from_rat(&a.checked_mul(&Rat::from_i64(2)).ok()?);
    let neg_b = QuadSurd::from_rat(&b.neg_val());
    let r1 = neg_b.checked_sub(&sd).ok()?.checked_div(&two_a).ok()?;
    let r2 = neg_b.checked_add(&sd).ok()?.checked_div(&two_a).ok()?;
    let chosen = match (want_min, r1.cmp_real(&r2).ok()?) {
        (true, Ordering::Less | Ordering::Equal) | (false, Ordering::Greater) => r1,
        _ => r2,
    };
    let eval = QuadSurd::from_rat(&a)
        .checked_mul(&chosen)
        .ok()?
        .checked_mul(&chosen)
        .ok()?
        .checked_add(&QuadSurd::from_rat(&b).checked_mul(&chosen).ok()?)
        .ok()?
        .checked_add(&QuadSurd::from_rat(&c))
        .ok()?;
    eval.is_zero().then(|| chosen.to_expr())
}

fn extract_set_builder_eq(set_expr: &Expr) -> Option<(SymbolId, &Expr)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = set_expr
    else {
        return None;
    };
    if name.as_str() != "set_builder" || args.len() != 2 {
        return None;
    }
    let x_var = match &args[0] {
        Expr::Symbol(s) => s.clone(),
        Expr::FuncCall {
            name: sn,
            order: 0,
            args: sargs,
        } if sn.as_str() == "set_in" && sargs.len() == 2 => match &sargs[0] {
            Expr::Symbol(s) => s.clone(),
            _ => return None,
        },
        _ => return None,
    };
    Some((x_var, &args[1]))
}
