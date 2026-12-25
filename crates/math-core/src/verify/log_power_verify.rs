//! Independent TCB verification for power-log equations (`x^{P(log_B(x))} = c*x^r`)
//! and variable-base / polynomial logarithmic equations in `t = log_B(x)`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::domain_filter::rel_parts;
use super::exp_subst_common::opaque_diff_is_zero;
use super::exp_subst_eval::{
    add_scaled_vec, const_base_primes, eval_const_exp_rat, eval_const_exp_surd, prime_vec_pow_expr,
    rat_prime_vec, scale_vec, substituted_exp_surd_equal, vec_ratio,
};
use super::{interval_roots, rational_eval};

const MAX_POLY_DEG: usize = 6;
type PrimeVec = BTreeMap<i64, Rat>;
type RatPoly = (UniPoly, UniPoly);

/// Verifies a `LogSameBase` reduction produced by `log_power_eq` independently.
pub(crate) fn check_log_power_step(step: &Step) -> Option<VerifyFailure> {
    let Some((RelOp::Eq, left, right)) = rel_parts(&step.before) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some((RelOp::Eq, after_l, after_r)) = rel_parts(&step.after) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let mut syms = left.free_symbols();
    syms.extend(right.free_symbols());
    let Some(var) = (syms.len() == 1).then(|| syms.into_iter().next()).flatten() else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    // Signed powers never include zero. In the accepted monomial grammar
    // a variable in a log argument or base excludes zero intrinsically.
    if !has_variable_log(&step.before, &var) {
        return Some(VerifyFailure::NonZeroResidual);
    }
    let mut bases = Vec::new();
    collect_candidate_bases(&step.before, &mut bases);
    let alt = split_zero_diff(left, right);
    for unit in &bases {
        if verify_for_base(left, right, after_l, after_r, &var, unit) {
            return None;
        }
        if let Some((al, ar)) = &alt
            && verify_for_base(al, ar, after_l, after_r, &var, unit)
        {
            return None;
        }
    }
    Some(VerifyFailure::NonZeroResidual)
}

fn split_zero_diff(left: &Expr, right: &Expr) -> Option<(Expr, Expr)> {
    let sum = match (left, right) {
        (s, Expr::Int(v)) | (Expr::Int(v), s) if v.is_zero() => s,
        _ => return None,
    };
    let Expr::Add(items) = sum else {
        return None;
    };
    let [a, b] = items.as_slice() else {
        return None;
    };
    Some((a.clone(), Expr::mul(vec![Expr::int(-1), b.clone()])))
}

fn has_variable_log(expr: &Expr, var: &SymbolId) -> bool {
    if matches!(expr, Expr::Func(FuncKind::Log | FuncKind::Log10, _)) {
        return expr.free_symbols().contains(var);
    }
    expr.any_child(|child| has_variable_log(child, var))
}

/// Proves a substituted constant power-log or variable-base log equation holds (`left == right`).
pub(crate) fn substituted_log_power_zero(left: &Expr, right: &Expr) -> bool {
    eval_const_exp_rat(left, 0)
        .zip(eval_const_exp_rat(right, 0))
        .is_some_and(|(a, b)| a == b)
        || eval_const_exp_surd(left, 0)
            .zip(eval_const_exp_surd(right, 0))
            .is_some_and(|(a, b)| a == b)
        || substituted_exp_surd_equal(left, right)
        || const_base_primes(left)
            .zip(const_base_primes(right))
            .is_some_and(|(a, b)| a == b)
        || split_zero_diff(left, right).is_some_and(|(al, ar)| {
            substituted_exp_surd_equal(&al, &ar)
                || const_base_primes(&al)
                    .zip(const_base_primes(&ar))
                    .is_some_and(|(a, b)| a == b)
        })
}

fn rp_const(r: Rat) -> Option<RatPoly> {
    Some((
        UniPoly::from_coeffs(vec![r]).ok()?,
        UniPoly::from_coeffs(vec![Rat::one()]).ok()?,
    ))
}

fn rp_t() -> Option<RatPoly> {
    Some((
        UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?,
        UniPoly::from_coeffs(vec![Rat::one()]).ok()?,
    ))
}

fn rp_norm(n: UniPoly, d: UniPoly) -> Option<RatPoly> {
    if d.is_zero() {
        return None;
    }
    if n.is_zero() {
        return rp_const(Rat::zero());
    }
    let g = n.checked_gcd(&d).ok()?;
    let (rn, _) = n.checked_div_rem(&g).ok()?;
    let (rd, _) = d.checked_div_rem(&g).ok()?;
    if rn.degree().unwrap_or(0) > MAX_POLY_DEG || rd.degree().unwrap_or(0) > MAX_POLY_DEG {
        return None;
    }
    Some((rn, rd))
}

fn rp_add((n1, d1): &RatPoly, (n2, d2): &RatPoly) -> Option<RatPoly> {
    let num = n1
        .checked_mul(d2)
        .ok()?
        .checked_add(&n2.checked_mul(d1).ok()?)
        .ok()?;
    rp_norm(num, d1.checked_mul(d2).ok()?)
}

fn rp_sub((n1, d1): &RatPoly, (n2, d2): &RatPoly) -> Option<RatPoly> {
    let num = n1
        .checked_mul(d2)
        .ok()?
        .checked_sub(&n2.checked_mul(d1).ok()?)
        .ok()?;
    rp_norm(num, d1.checked_mul(d2).ok()?)
}

fn rp_mul((n1, d1): &RatPoly, (n2, d2): &RatPoly) -> Option<RatPoly> {
    rp_norm(n1.checked_mul(n2).ok()?, d1.checked_mul(d2).ok()?)
}

fn rp_pow((n, d): &RatPoly, exp: i32, denoms: &mut Vec<UniPoly>) -> Option<RatPoly> {
    if !(-4..=4).contains(&exp) {
        return None;
    }
    if exp == 0 {
        return rp_const(Rat::one());
    }
    let (bn, bd) = if exp < 0 {
        denoms.push(n.clone());
        (d.clone(), n.clone())
    } else {
        (n.clone(), d.clone())
    };
    let mut acc = rp_const(Rat::one())?;
    for _ in 0..exp.unsigned_abs() {
        acc = rp_mul(&acc, &(bn.clone(), bd.clone()))?;
    }
    Some(acc)
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let g = gcd_i64(a.abs(), b.abs());
    (g > 0).then(|| (a / g).checked_mul(b)).flatten()
}

fn primitive_prime_vec(vec: &PrimeVec) -> Option<PrimeVec> {
    if vec.is_empty() {
        return None;
    }
    let mut lcm_den = 1i64;
    for r in vec.values() {
        lcm_den = lcm_i64(lcm_den, r.denom().to_i64()?)?;
    }
    let mut ints = Vec::with_capacity(vec.len());
    for (p, r) in vec {
        let v = r.checked_mul(&Rat::from_i64(lcm_den)).ok()?;
        ints.push((*p, v.numer().to_i64()?));
    }
    let mut g = 0i64;
    for (_, v) in &ints {
        g = gcd_i64(g, v.abs());
    }
    if g <= 0 {
        return None;
    }
    let sign = if ints[0].1 < 0 { -1 } else { 1 };
    let mut out = BTreeMap::new();
    for (p, v) in ints {
        out.insert(p, Rat::from_i64((v / g) * sign));
    }
    Some(out)
}

fn collect_candidate_bases(expr: &Expr, out: &mut Vec<PrimeVec>) {
    let mut push = |e: &Expr| {
        if let Some(pv) = const_base_primes(e).and_then(|v| primitive_prime_vec(&v))
            && !out.contains(&pv)
        {
            out.push(pv);
        }
    };
    match expr {
        Expr::Func(FuncKind::Log10, args) => {
            if let Some(pv) = rat_prime_vec(&Rat::from_i64(10))
                && !out.contains(&pv)
            {
                out.push(pv);
            }
            args.iter().for_each(|a| collect_candidate_bases(a, out));
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            push(&args[1]);
            push(&args[0]);
            args.iter().for_each(|a| collect_candidate_bases(a, out));
        }
        Expr::Pow(b, e) => {
            push(b);
            collect_candidate_bases(b, out);
            collect_candidate_bases(e, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_candidate_bases(x, out));
        }
        Expr::Rel(_, a, b) => {
            collect_candidate_bases(a, out);
            collect_candidate_bases(b, out);
        }
        _ => {}
    }
}

fn parse_pos_monomial(expr: &Expr, var: &SymbolId) -> Option<(PrimeVec, Rat)> {
    if let Some(pv) = const_base_primes(expr) {
        return Some((pv, Rat::zero()));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some((BTreeMap::new(), Rat::one())),
        Expr::Mul(xs) => {
            let (mut pv, mut deg) = (BTreeMap::new(), Rat::zero());
            for x in xs {
                let (xp, xd) = parse_pos_monomial(x, var)?;
                add_scaled_vec(&mut pv, &xp, &Rat::one())?;
                deg = deg.checked_add(&xd).ok()?;
            }
            Some((pv, deg))
        }
        Expr::Pow(b, e) => {
            let er = eval_const_exp_rat(e, 0)?;
            let (bp, bd) = parse_pos_monomial(b, var)?;
            Some((scale_vec(&bp, &er)?, bd.checked_mul(&er).ok()?))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            let (bp, bd) = parse_pos_monomial(&args[0], var)?;
            Some((scale_vec(&bp, &half)?, bd.checked_mul(&half).ok()?))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = eval_const_exp_rat(&args[0], 0)?;
            let ni = n
                .is_integer()
                .then(|| n.numer().to_i64())
                .flatten()
                .filter(|&k| (2..=12).contains(&k))?;
            let inv = Rat::new(Int::one(), Int::from_i64(ni)).ok()?;
            let (bp, bd) = parse_pos_monomial(&args[1], var)?;
            Some((scale_vec(&bp, &inv)?, bd.checked_mul(&inv).ok()?))
        }
        _ => None,
    }
}

fn log_monomial_to_poly(
    arg: &Expr,
    base: &Expr,
    var: &SymbolId,
    unit: &PrimeVec,
    denoms: &mut Vec<UniPoly>,
) -> Option<RatPoly> {
    let (ap, ad) = parse_pos_monomial(arg, var)?;
    let (bp, bd) = parse_pos_monomial(base, var)?;
    if ad.is_zero() && bd.is_zero() {
        return rp_const(vec_ratio(&ap, &bp)?);
    }
    let aa = vec_ratio(&ap, unit)?;
    let ab = vec_ratio(&bp, unit)?;
    let num = UniPoly::from_coeffs(vec![aa, ad]).ok()?;
    let den = UniPoly::from_coeffs(vec![ab, bd]).ok()?;
    if den.is_zero() {
        return None;
    }
    if den.degree().unwrap_or(0) > 0 {
        denoms.push(den.clone());
    }
    rp_norm(num, den)
}

fn expr_to_rat_poly(
    expr: &Expr,
    var: &SymbolId,
    unit: &PrimeVec,
    denoms: &mut Vec<UniPoly>,
) -> Option<RatPoly> {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        return rp_const(r);
    }
    match expr {
        Expr::Add(xs) => xs.iter().try_fold(rp_const(Rat::zero())?, |acc, x| {
            rp_add(&acc, &expr_to_rat_poly(x, var, unit, denoms)?)
        }),
        Expr::Mul(xs) => xs.iter().try_fold(rp_const(Rat::one())?, |acc, x| {
            rp_mul(&acc, &expr_to_rat_poly(x, var, unit, denoms)?)
        }),
        Expr::Pow(b, e) => {
            let er = eval_const_exp_rat(e, 0)?;
            let ei = i32::try_from(er.is_integer().then(|| er.numer().to_i64()).flatten()?).ok()?;
            rp_pow(&expr_to_rat_poly(b, var, unit, denoms)?, ei, denoms)
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            log_monomial_to_poly(&args[0], &args[1], var, unit, denoms)
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            log_monomial_to_poly(&args[0], &Expr::int(10), var, unit, denoms)
        }
        _ => None,
    }
}

fn log_b_of_product(
    expr: &Expr,
    var: &SymbolId,
    unit: &PrimeVec,
    denoms: &mut Vec<UniPoly>,
) -> Option<RatPoly> {
    if let Some(pv) = const_base_primes(expr) {
        return rp_const(vec_ratio(&pv, unit)?);
    }
    match expr {
        Expr::Symbol(s) if s == var => rp_t(),
        Expr::Mul(xs) => xs.iter().try_fold(rp_const(Rat::zero())?, |acc, x| {
            rp_add(&acc, &log_b_of_product(x, var, unit, denoms)?)
        }),
        Expr::Pow(b, e) => {
            let lb = log_b_of_product(b, var, unit, denoms)?;
            let pe = expr_to_rat_poly(e, var, unit, denoms)?;
            rp_mul(&lb, &pe)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let half = rp_const(Rat::new(Int::one(), Int::from_i64(2)).ok()?)?;
            rp_mul(&half, &log_b_of_product(&args[0], var, unit, denoms)?)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = eval_const_exp_rat(&args[0], 0)?;
            let ni = n
                .is_integer()
                .then(|| n.numer().to_i64())
                .flatten()
                .filter(|&k| (2..=12).contains(&k))?;
            let inv = rp_const(Rat::new(Int::one(), Int::from_i64(ni)).ok()?)?;
            rp_mul(&inv, &log_b_of_product(&args[1], var, unit, denoms)?)
        }
        _ => None,
    }
}

fn build_diff_poly(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    unit: &PrimeVec,
    denoms: &mut Vec<UniPoly>,
) -> Option<RatPoly> {
    if let (Some(lp), Some(rp)) = (
        expr_to_rat_poly(left, var, unit, denoms),
        expr_to_rat_poly(right, var, unit, denoms),
    ) {
        return rp_sub(&lp, &rp);
    }
    denoms.clear();
    let lp = log_b_of_product(left, var, unit, denoms)?;
    let rp = log_b_of_product(right, var, unit, denoms)?;
    rp_sub(&lp, &rp)
}

fn verify_for_base(
    left: &Expr,
    right: &Expr,
    after_l: &Expr,
    after_r: &Expr,
    var: &SymbolId,
    unit: &PrimeVec,
) -> bool {
    let mut denoms = Vec::new();
    let Some((num, den)) = build_diff_poly(left, right, var, unit, &mut denoms) else {
        return false;
    };
    denoms.push(den);
    let Some(t_roots) = interval_roots::roots_of(&num) else {
        return false;
    };
    let Some(even_sym) = crate::ast::reflection::mirrors_log_equation(left, right, var, |e| {
        eval_const_exp_rat(e, 0)
    }) else {
        return false;
    };
    let mut x_roots: Vec<Expr> = Vec::new();
    for tr in t_roots {
        if denoms
            .iter()
            .any(|d| d.eval_surd(&tr).is_ok_and(|v| v.is_zero()))
        {
            continue;
        }
        if even_sym && !tr.b().is_zero() {
            return false;
        }
        let Some(x_val) = prime_vec_pow_expr(unit, &tr) else {
            return false;
        };
        if !x_roots.contains(&x_val) {
            x_roots.push(x_val);
        }
    }
    if x_roots.is_empty() {
        return false;
    }
    let expected = build_expected_lhs(var, &x_roots, even_sym);
    let diff_after = Expr::add(vec![
        after_l.clone(),
        Expr::mul(vec![Expr::int(-1), after_r.clone()]),
    ]);
    opaque_diff_is_zero(&diff_after, &expected)
        || opaque_diff_is_zero(
            &diff_after,
            &Expr::mul(vec![Expr::int(-1), expected.clone()]),
        )
        || rational_eval::numerators_equal((&expected, &Expr::int(0)), (after_l, after_r))
}

fn build_expected_lhs(var: &SymbolId, roots: &[Expr], even_sym: bool) -> Expr {
    let x = Expr::Symbol(var.clone());
    let mut factors: Vec<Expr> = roots
        .iter()
        .map(|r| {
            let (lhs, rhs) = if even_sym {
                (
                    Expr::pow(x.clone(), Expr::int(2)),
                    Expr::pow(r.clone(), Expr::int(2)),
                )
            } else {
                (x.clone(), r.clone())
            };
            Expr::add(vec![lhs, Expr::mul(vec![Expr::int(-1), rhs])])
        })
        .collect();
    if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    }
}
