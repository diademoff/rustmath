//! Extended exact real comparison solver for `compare_real(lhs, rhs)` involving
//! special-angle trig, prime-power logarithms, nth-root lifting, and quadratic
//! `opt_min`/`opt_max` root expressions.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, Confidence, Domain, Expr, FuncKind, MathConst, MethodId, Obligation, RelOp, Report,
    RuleId, Solution, Step, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;
use crate::verify::compare_verify::prove_real_ordering;
use crate::verify::verify;

use super::parse::{const_i64, const_rat};

/// Solves extended `compare_real(lhs, rhs)` ONLY when `compare_verify` cannot decide it.
pub(super) fn try_solve_compare_ext(
    input: &Expr,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    else {
        return Ok(None);
    };
    if !matches!(name.as_str(), "compare" | "compare_real") || args.len() != 2 {
        return Ok(None);
    }
    let (lhs, rhs) = (&args[0], &args[1]);
    if lhs.free_symbols().is_empty()
        && rhs.free_symbols().is_empty()
        && prove_real_ordering(lhs, rhs, 0).is_some()
    {
        return Ok(None);
    }
    let (Some(lhs_f), Some(rhs_f)) = (fold_exact_const(lhs, 0), fold_exact_const(rhs, 0)) else {
        return Ok(None);
    };
    let Some(ord) = prove_real_ordering(&canon(&lhs_f)?, &canon(&rhs_f)?, 0) else {
        return Ok(None);
    };
    let op = match ord {
        Ordering::Less => RelOp::Lt,
        Ordering::Equal => RelOp::Eq,
        Ordering::Greater => RelOp::Gt,
    };
    let sol = build_compare_solution(input, Expr::rel(op, lhs.clone(), rhs.clone()));
    let report = verify(&sol);
    Ok(report.passed().then_some((sol, report)))
}

fn build_compare_solution(input: &Expr, final_rel: Expr) -> Solution {
    let step = Step {
        rule: RuleId::new("kernel_eval_exact_arith"),
        before: input.clone(),
        after: final_rel.clone(),
        kind: StepKind::Conclusion,
        obligation: Obligation::NumberTheoryCheck,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail: None,
        substeps: Vec::new(),
    };
    Solution {
        problem: input.clone(),
        method: MethodId::ArithmeticStandard,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(final_rel),
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    }
}

/// Folds special-angle trig, prime-power logs, and quadratic `opt_min`/`opt_max` into exact algebraic form.
pub(super) fn fold_exact_const(expr: &Expr, depth: usize) -> Option<Expr> {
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
            let r = exact_log_rat(&fb, &fa)?;
            Some(rat_to_expr(&r))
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

/// Extracts exact rational `q` when `expr == q * pi` (flattening nested `Mul`).
pub(super) fn pi_multiple_flat(expr: &Expr) -> Option<Rat> {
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
    let twelve = Rat::from_i64(12);
    let scaled = mult.checked_mul(&twelve).ok()?;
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
    let r = |n: i64, d: i64| Rat::new(Int::from_i64(n), Int::from_i64(d)).ok();
    let half = r(1, 2)?;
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

/// Evaluates `log_base(arg)` when both `base` and `arg` are rational powers of a common prime power.
fn exact_log_rat(base: &Expr, arg: &Expr) -> Option<Rat> {
    let (pb, eb) = positive_monomial_power(base)?;
    let (pa, ea) = positive_monomial_power(arg)?;
    if eb.is_zero() || pb.is_empty() || pb.len() != pa.len() {
        return None;
    }
    let mut ratio: Option<Rat> = None;
    for (p, &b_exp) in &pb {
        let a_exp = *pa.get(p)?;
        let cur = Rat::new(Int::from_i64(a_exp), Int::from_i64(b_exp))
            .ok()?
            .checked_mul(&ea)
            .ok()?
            .checked_div(&eb)
            .ok()?;
        match &ratio {
            None => ratio = Some(cur),
            Some(prev) if *prev != cur => return None,
            _ => {}
        }
    }
    ratio
}

/// Expresses a positive radical product as `(prime -> exp_i64)` with common rational exponent scale `1/2^k`.
fn positive_monomial_power(expr: &Expr) -> Option<(std::collections::BTreeMap<i64, i64>, Rat)> {
    let mut map = std::collections::BTreeMap::new();
    collect_prime_exps(expr, &Rat::one(), &mut map)?;
    if map.is_empty() {
        return None;
    }
    let mut common_den = Int::one();
    for exp in map.values() {
        let d = exp.denom();
        let g = common_den.gcd(&d);
        common_den = common_den
            .checked_mul(&d.checked_div_euclid(&g).ok()?)
            .ok()?;
    }
    let scale = Rat::new(Int::one(), common_den.clone()).ok()?;
    let mut int_map = std::collections::BTreeMap::new();
    for (p, exp) in map {
        let scaled = exp.checked_mul(&Rat::from_int(common_den.clone())).ok()?;
        if !scaled.is_integer() {
            return None;
        }
        let v = scaled.numer().to_i64()?;
        if v != 0 {
            int_map.insert(p, v);
        }
    }
    (!int_map.is_empty()).then_some((int_map, scale))
}

fn collect_prime_exps(
    expr: &Expr,
    scale: &Rat,
    out: &mut std::collections::BTreeMap<i64, Rat>,
) -> Option<()> {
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

fn factor_positive_int(
    mut n: i64,
    scale: &Rat,
    out: &mut std::collections::BTreeMap<i64, Rat>,
) -> Option<()> {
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

/// Evaluates `opt_min` / `opt_max` over `set_builder(set_in(x, set_R(0)), a*x^2 + b*x + c = 0)`.
fn fold_opt_quad_root(set_expr: &Expr, want_min: bool) -> Option<Expr> {
    let (x_var, eq) = extract_set_builder_eq(set_expr)?;
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = Expr::add(vec![
        (**l).clone(),
        Expr::mul(vec![Expr::int(-1), (**r).clone()]),
    ]);
    let poly = UniPoly::from_expr(&diff, &x_var).ok().flatten()?;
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
    Some(chosen.to_expr())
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
