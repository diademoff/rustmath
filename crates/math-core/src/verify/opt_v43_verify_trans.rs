//! Independent TCB verifier for transcendental 1-variable optimization:
//! weighted AM-GM Laurent radicals, monotone log composition, and homogeneous
//! exponential rational substitutions.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Constraint, Domain, Expr, FuncKind, MathConst, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::{calc_deriv_equiv, domain_check, eval, exact_eval, rat_interval, rational_eval};
use super::parse::{OptBounds, OptDomain, UnivarOpt};
use super::parse_mv::{eval_closed_matches, eval_matches, point_in_opt_bounds, rat_to_expr};
use super::sturm_cert::{rational_bound_surd_on, rational_bounds, rational_eq_count};

/// Tries transcendental 1-variable TCB certificates.
pub(super) fn verify_univar_trans(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    verify_weighted_amgm_sqrt(opt, val, witness, arg_pts)
        || verify_monotone_log_opt(opt, val, witness, arg_pts)
        || verify_exp_subst_opt(opt, val, witness, arg_pts)
}

/// Verifies `min_{x > 0} sqrt(a*x^p + b*x^(-q))` via exact weighted AM-GM.
fn verify_weighted_amgm_sqrt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let Some((a, p, b, q)) = parse_amgm_sqrt_opt(opt) else {
        return false;
    };
    let total = p + q;
    let Ok(expected_pow) = Rat::from_i64(total)
        .checked_pow(total as i32)
        .and_then(|t| t.checked_mul(&a.checked_div(&Rat::from_i64(q))?.checked_pow(q as i32)?))
        .and_then(|t| t.checked_mul(&b.checked_div(&Rat::from_i64(p))?.checked_pow(p as i32)?))
    else {
        return false;
    };
    let val_pow = Expr::pow(val.clone(), Expr::int(2 * total));
    if !rat_interval::is_interval_positive(val)
        || !eval_closed_matches(&val_pow, &rat_to_expr(&expected_pow))
    {
        return false;
    }
    let Ok(x_pow_target) = b
        .checked_mul(&Rat::from_i64(q))
        .and_then(|n| n.checked_div(&a.checked_mul(&Rat::from_i64(p))?))
    else {
        return false;
    };
    let check_w = |w: &Expr| {
        rat_interval::is_interval_positive(w)
            && eval_closed_matches(
                &Expr::pow(w.clone(), Expr::int(total)),
                &rat_to_expr(&x_pow_target),
            )
    };
    check_w(witness) && arg_pts.is_none_or(|pts| pts.len() == 1 && check_w(&pts[0]))
}

fn parse_amgm_sqrt_opt(opt: &UnivarOpt) -> Option<(Rat, i64, Rat, i64)> {
    if !opt.kind.is_min() {
        return None;
    }
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    let (Some((lo, false)), None) = (&bounds.lo, &bounds.hi) else {
        return None;
    };
    if exact_eval::constant_rational(lo) != Some(Rat::zero()) {
        return None;
    }
    let Expr::Func(FuncKind::Sqrt, args) = &opt.obj else {
        return None;
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    let mut dom = Domain::real();
    dom.insert(Constraint::positive(Expr::Symbol(opt.var.clone())));
    parse_two_term_laurent(inner, &opt.var, &dom)
}

fn parse_two_term_laurent(
    expr: &Expr,
    var: &SymbolId,
    dom: &Domain,
) -> Option<(Rat, i64, Rat, i64)> {
    let Expr::Add(xs) = expr else {
        return None;
    };
    let [t1, t2] = xs.as_slice() else {
        return None;
    };
    let (c1, e1) = monomial_term(t1, var, dom)?;
    let (c2, e2) = monomial_term(t2, var, dom)?;
    if !c1.is_positive() || !c2.is_positive() {
        return None;
    }
    if e1 > 0 && e2 < 0 && e1 - e2 <= 10 {
        Some((c1, e1, c2, -e2))
    } else if e2 > 0 && e1 < 0 && e2 - e1 <= 10 {
        Some((c2, e2, c1, -e1))
    } else {
        None
    }
}

fn monomial_term(term: &Expr, var: &SymbolId, dom: &Domain) -> Option<(Rat, i64)> {
    for exp in -6..=6i64 {
        if exp == 0 {
            continue;
        }
        let ratio = Expr::mul(vec![
            term.clone(),
            Expr::pow(Expr::Symbol(var.clone()), Expr::int(-exp)),
        ]);
        let at_one = domain_check::substitute_expr(&ratio, var, &Expr::int(1));
        if let Some(c) = exact_eval::constant_rational(&at_one)
            && !c.is_zero()
        {
            let cand = Expr::mul(vec![
                rat_to_expr(&c),
                Expr::pow(Expr::Symbol(var.clone()), Expr::int(exp)),
            ]);
            if calc_deriv_equiv::equivalent_in_domain(term, &cand, dom) {
                return Some((c, exp));
            }
        }
    }
    None
}

/// Verifies `opt_max/opt_min log_b(g(x))` via monotonicity of `log_b`.
fn verify_monotone_log_opt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
    {
        return false;
    }
    let (base, inner) = match &opt.obj {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => (&args[1], &args[0]),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => (&Expr::int(10), &args[0]),
        _ => return false,
    };
    let Some(b_rat) = exact_eval::constant_rational(base) else {
        return false;
    };
    if !b_rat.is_positive() || b_rat.is_one() {
        return false;
    }
    let Some((lo, hi)) = rational_bounds(bounds) else {
        return false;
    };
    let Some((n, d)) = rational_eval::univariate_fraction(inner, &Expr::int(0), &opt.var) else {
        return false;
    };
    let Some(target) = exact_eval::constant_expr_value(&Expr::pow(base.clone(), val.clone()))
    else {
        return false;
    };
    if target.sign_real().ok() != Some(Ordering::Greater) {
        return false;
    }
    let zero = QuadSurd::from_rat(&Rat::zero());
    let inner_is_min = opt.kind.is_min() == (b_rat > Rat::one());
    if !rational_bound_surd_on(&n, &d, &zero, true, lo.as_ref(), hi.as_ref())
        || !rational_bound_surd_on(&n, &d, &target, inner_is_min, lo.as_ref(), hi.as_ref())
    {
        return false;
    }
    arg_pts.is_none_or(|pts| {
        rational_eq_count(&n, &d, &target, bounds) == Some(pts.len())
            && pts.iter().all(|p| eval_matches(&opt.obj, &opt.var, p, val))
    })
}

/// Verifies `R(r^x)` homogeneous exponential rational functions on `R`.
fn verify_exp_subst_opt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if bounds.lo.is_some() || bounds.hi.is_some() {
        return false;
    }
    let Some(v_surd) = exact_eval::constant_expr_value(val) else {
        return false;
    };
    let Some((base_r, numer, denom)) = extract_exp_rational(&opt.obj, &opt.var) else {
        return false;
    };
    let zero_rat = Rat::zero();
    if !rational_bound_surd_on(
        &numer,
        &denom,
        &v_surd,
        opt.kind.is_min(),
        Some(&zero_rat),
        None,
    ) {
        return false;
    }
    let check_x = |x_pt: &Expr| -> bool {
        let Some(t_val) = eval_exp_base_at(&base_r, x_pt) else {
            return false;
        };
        if t_val.sign_real().ok() != Some(Ordering::Greater) {
            return false;
        }
        let (Ok(nv), Ok(dv)) = (numer.eval_surd(&t_val), denom.eval_surd(&t_val)) else {
            return false;
        };
        !dv.is_zero() && nv.checked_div(&dv).ok().as_ref() == Some(&v_surd)
    };
    if !check_x(witness) {
        return false;
    }
    let Some(pts) = arg_pts else {
        return true;
    };
    let pos_bounds = OptBounds {
        lo: Some((Expr::int(0), false)),
        hi: None,
    };
    rational_eq_count(&numer, &denom, &v_surd, &pos_bounds) == Some(pts.len())
        && pts.iter().all(check_x)
}

fn eval_exp_base_at(base: &Rat, x_pt: &Expr) -> Option<QuadSurd> {
    let pow = Expr::pow(rat_to_expr(base), x_pt.clone());
    if let Some(s) = exact_eval::constant_expr_value(&pow) {
        return Some(s);
    }
    if let Expr::Func(FuncKind::Log, args) = x_pt
        && let [arg, b] = args.as_slice()
        && exact_eval::constant_rational(b).as_ref() == Some(base)
    {
        return exact_eval::constant_expr_value(arg);
    }
    let lhs = Expr::mul(vec![x_pt.clone(), Expr::ln(rat_to_expr(base))]);
    for num in 1..=16i64 {
        for den in 1..=16i64 {
            let cand = Rat::new(Int::from_i64(num), Int::from_i64(den)).ok()?;
            let rhs = Expr::ln(rat_to_expr(&cand));
            if eval::eval_diff_is_zero(&lhs, &rhs)
                || calc_deriv_equiv::equivalent_in_domain(&lhs, &rhs, &Domain::real())
            {
                return Some(QuadSurd::from_rat(&cand));
            }
        }
    }
    None
}

fn extract_exp_rational(expr: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly, UniPoly)> {
    let mut bases = BTreeMap::new();
    collect_int_exp_bases(expr, var, &mut bases)?;
    let primes = distinct_prime_factors(&bases);
    if primes.len() != 2 {
        return None;
    }
    let (p1, p2) = (primes[0], primes[1]);
    let base_r = Rat::new(Int::from_i64(p1), Int::from_i64(p2)).ok()?;
    let (t_sym, u_sym, v_sym) = (SymbolId::new("t"), SymbolId::new("u"), SymbolId::new("v"));
    let hom = replace_exp_bases(expr, var, p1, p2, &u_sym, &v_sym)?;
    let at_t = domain_check::substitute_expr(
        &domain_check::substitute_expr(&hom, &u_sym, &Expr::Symbol(t_sym.clone())),
        &v_sym,
        &Expr::int(1),
    );
    let (n, d) = rational_eval::univariate_fraction(&at_t, &Expr::int(0), &t_sym)?;
    let ratio = Expr::mul(vec![
        Expr::Symbol(u_sym),
        Expr::pow(Expr::Symbol(v_sym), Expr::int(-1)),
    ]);
    let rebuilt = Expr::mul(vec![
        n.to_expr(&t_sym),
        Expr::pow(d.to_expr(&t_sym), Expr::int(-1)),
    ]);
    let sub_back = domain_check::substitute_expr(&rebuilt, &t_sym, &ratio);
    eval::eval_diff_is_zero(&hom, &sub_back).then_some((base_r, n, d))
}

fn distinct_prime_factors(bases: &BTreeMap<i64, ()>) -> Vec<i64> {
    let mut primes = Vec::new();
    for &b in bases.keys() {
        let (mut n, mut p) = (b, 2i64);
        while p * p <= n {
            while n % p == 0 {
                if !primes.contains(&p) {
                    primes.push(p);
                }
                n /= p;
            }
            p += 1;
        }
        if n > 1 && !primes.contains(&n) {
            primes.push(n);
        }
    }
    primes
}

fn collect_int_exp_bases(expr: &Expr, var: &SymbolId, out: &mut BTreeMap<i64, ()>) -> Option<()> {
    match expr {
        Expr::Pow(b, e) if **e == Expr::Symbol(var.clone()) => {
            let n = exact_eval::as_int(b)?
                .to_i64()
                .filter(|&v| (2..=64).contains(&v))?;
            out.insert(n, ());
            Some(())
        }
        Expr::Symbol(s) if s == var => None,
        Expr::Add(xs) | Expr::Mul(xs) => xs
            .iter()
            .try_for_each(|x| collect_int_exp_bases(x, var, out)),
        Expr::Pow(b, e) if e.free_symbols().is_empty() => collect_int_exp_bases(b, var, out),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::E | MathConst::Pi) => Some(()),
        _ => None,
    }
}

fn replace_exp_bases(
    expr: &Expr,
    var: &SymbolId,
    p1: i64,
    p2: i64,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    match expr {
        Expr::Pow(b, e) if **e == Expr::Symbol(var.clone()) => {
            let mut n = exact_eval::as_int(b)?.to_i64()?;
            let (mut e1, mut e2) = (0i64, 0i64);
            while n % p1 == 0 {
                e1 += 1;
                n /= p1;
            }
            while n % p2 == 0 {
                e2 += 1;
                n /= p2;
            }
            if n != 1 {
                return None;
            }
            let mut fs = Vec::new();
            if e1 > 0 {
                fs.push(Expr::pow(Expr::Symbol(u.clone()), Expr::int(e1)));
            }
            if e2 > 0 {
                fs.push(Expr::pow(Expr::Symbol(v.clone()), Expr::int(e2)));
            }
            Some(Expr::mul(fs))
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| replace_exp_bases(x, var, p1, p2, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| replace_exp_bases(x, var, p1, p2, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            replace_exp_bases(b, var, p1, p2, u, v)?,
            e.as_ref().clone(),
        )),
        other => Some(other.clone()),
    }
}
