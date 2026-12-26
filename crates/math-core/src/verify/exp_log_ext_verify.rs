//! Independent TCB verification for exp-log cancellation (`b^{k + c*log_{b'}(u)}`),
//! root/fractional variable bases, variable-base `LogLift`, emptiness proofs, and
//! constant exp-log root evaluation.
#![forbid(unsafe_code)]

#[path = "exp_log_ext_verify_eval.rs"]
mod eval_mod;

use std::collections::BTreeSet;

use crate::ast::{BaseSet, Domain, Expr, FuncKind, RelOp, Step, VerifyFailure};
use crate::num::Rat;

pub(super) use self::eval_mod::{
    base_log_ratio_domain, eval_const_exp_log, eval_surd_pow, log_parts, reduced_ratio_pair,
    split_eq_pair, strip_pos_root, strip_var_power, strip_var_power_rat, surd_log_ratio,
};
use self::eval_mod::{flatten_exp_terms, pow_int};
use super::domain_filter::rel_parts;
use super::exp_subst_common::opaque_diff_is_zero;
use super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, rat_expr, rat_prime_vec, scale_vec, vec_to_const_rat,
};
use super::obligations::VerificationContext;
use super::solution::difference_expr;
use super::{domain_check, eval, exact_eval, interval_roots, interval_scan, rational_eval, sturm};

fn build_arg_power(arg: &Expr, exp: &Rat) -> Option<Expr> {
    let k2 = exp.checked_mul(&Rat::from_i64(2)).ok()?;
    let k2 = k2.is_integer().then(|| k2.numer().to_i64()).flatten()?;
    if !(-8..=8).contains(&k2) || k2 == 0 {
        return None;
    }
    if let Some(r) = eval_const_exp_rat(arg, 0) {
        if !r.is_positive() {
            return None;
        }
        if let Some(v) = rat_prime_vec(&r)
            .and_then(|pv| scale_vec(&pv, exp))
            .and_then(|s| vec_to_const_rat(&s))
        {
            return Some(rat_expr(&v));
        }
    }
    if k2 % 2 == 0 {
        return Some(pow_int(arg, k2 / 2));
    }
    let sq = Expr::func(FuncKind::Sqrt, vec![arg.clone()]);
    Some(match k2 {
        1 => sq,
        -1 => Expr::pow(sq, Expr::int(-1)),
        _ => Expr::pow(sq, Expr::int(k2)),
    })
}

pub(super) fn rewrite_exp_log_in_domain(
    expr: &Expr,
    domain: &Domain,
    changed: &mut bool,
) -> Option<Expr> {
    match expr {
        Expr::Pow(b, e) => {
            let (nb, ne) = (
                rewrite_exp_log_in_domain(b, domain, changed)?,
                rewrite_exp_log_in_domain(e, domain, changed)?,
            );
            if let Some(s) = simplify_pow_tcb(&nb, &ne, domain) {
                *changed = true;
                return Some(s);
            }
            Some(Expr::pow(nb, ne))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_exp_log_in_domain(x, domain, changed))
                .collect::<Option<_>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_exp_log_in_domain(x, domain, changed))
                .collect::<Option<_>>()?,
        )),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|x| rewrite_exp_log_in_domain(x, domain, changed))
                .collect::<Option<_>>()?,
        )),
        _ => Some(expr.clone()),
    }
}

fn simplify_pow_tcb(base: &Expr, exp: &Expr, domain: &Domain) -> Option<Expr> {
    let mut terms = Vec::new();
    flatten_exp_terms(exp, &Rat::one(), &mut terms)?;
    let (mut factors, mut rem, mut c_exp, mut did_cancel) =
        (Vec::new(), Vec::new(), Rat::zero(), false);
    for (c, item) in terms {
        if item == Expr::int(1) {
            c_exp = c_exp.checked_add(&c).ok()?;
            continue;
        }
        if let Some((arg, lb)) = log_parts(&item)
            && let Some(ratio) = base_log_ratio_domain(base, &lb, domain)
        {
            if arg.free_symbols().is_empty() {
                if !eval_const_exp_rat(arg, 0)?.is_positive() {
                    return None;
                }
            } else {
                domain_check::require_positive(domain, arg).ok()?;
            }
            factors.push(build_arg_power(arg, &c.checked_mul(&ratio).ok()?)?);
            did_cancel = true;
            continue;
        }
        rem.push(if c.is_one() {
            item
        } else {
            Expr::mul(vec![rat_expr(&c), item])
        });
    }
    if !did_cancel {
        return None;
    }
    if !c_exp.is_zero() {
        if base.free_symbols().is_empty()
            && let Some(v) = const_base_primes(base)
                .and_then(|bp| scale_vec(&bp, &c_exp))
                .and_then(|s| vec_to_const_rat(&s))
        {
            factors.push(rat_expr(&v));
        } else {
            rem.push(rat_expr(&c_exp));
        }
    }
    if !rem.is_empty() {
        let e = if rem.len() == 1 {
            rem.remove(0)
        } else {
            Expr::add(rem)
        };
        factors.push(Expr::pow(base.clone(), e));
    }
    Some(match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    })
}

fn abstract_exp_atoms(expr: &Expr, atoms: &mut Vec<Expr>) -> Expr {
    let intern = |atoms: &mut Vec<Expr>, e: &Expr, eq: fn(&Expr, &Expr) -> bool| -> Expr {
        let idx = atoms.iter().position(|p| eq(p, e)).unwrap_or_else(|| {
            atoms.push(e.clone());
            atoms.len() - 1
        });
        Expr::Symbol(crate::ast::SymbolId::new(format!("#exp_pow_{idx}")))
    };
    match expr {
        Expr::Pow(_, e) if !e.free_symbols().is_empty() => intern(atoms, expr, |a, b| {
            matches!((a, b), (Expr::Pow(ab, ae), Expr::Pow(bb, be))
                if eval::eval_diff_is_zero(ab, bb) && eval::eval_diff_is_zero(ae, be))
        }),
        Expr::Func(_, _) => intern(atoms, expr, |a, b| a == b),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| abstract_exp_atoms(x, atoms)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| abstract_exp_atoms(x, atoms)).collect()),
        Expr::Pow(b, e) => Expr::pow(abstract_exp_atoms(b, atoms), abstract_exp_atoms(e, atoms)),
        _ => expr.clone(),
    }
}

fn exp_expr_equiv(a: &Expr, b: &Expr) -> bool {
    if opaque_diff_is_zero(a, b) || super::chain_equiv::chain_equiv(a, b) {
        return true;
    }
    let mut atoms = Vec::new();
    let (aa, ba) = (
        abstract_exp_atoms(a, &mut atoms),
        abstract_exp_atoms(b, &mut atoms),
    );
    !atoms.is_empty() && eval::eval_diff_is_zero(&aa, &ba)
}

/// Independently verifies an `exp_log_cancel` or cross-exp-log step (`ApplyInjective::ExpSameBase`).
pub(crate) fn check_exp_log_cancel_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<VerifyFailure> {
    let (Some((RelOp::Eq, bl, br)), Some((RelOp::Eq, al, ar))) =
        (rel_parts(&step.before), rel_parts(&step.after))
    else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let mut changed = false;
    if let (Some(el), Some(er)) = (
        rewrite_exp_log_in_domain(bl, ctx.active_domain, &mut changed),
        rewrite_exp_log_in_domain(br, ctx.active_domain, &mut changed),
    ) && changed
        && ((exp_expr_equiv(&el, al) && exp_expr_equiv(&er, ar))
            || (exp_expr_equiv(&el, ar) && exp_expr_equiv(&er, al)))
    {
        return None;
    }
    check_cross_exp_log_step(ctx, step)
}

pub(super) fn parse_pow_log_side_tcb(expr: &Expr) -> Option<(Expr, Rat, Expr, Expr)> {
    let Expr::Pow(base, exp) = expr else {
        return None;
    };
    let (mut coeff, mut found) = (Rat::one(), None);
    for x in match exp.as_ref() {
        Expr::Mul(xs) => xs.as_slice(),
        o => core::slice::from_ref(o),
    } {
        if let Some(r) = eval_const_exp_rat(x, 0) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if found.is_none()
            && let Some((a, lb)) = log_parts(x)
        {
            found = Some((a.clone(), lb));
        } else {
            return None;
        }
    }
    let (a, lb) = found?;
    (!coeff.is_zero()).then_some((base.as_ref().clone(), coeff, a, lb))
}

fn expected_cross_exp_log(bl: &Expr, br: &Expr, domain: &Domain) -> Option<Expr> {
    let (l, r) = split_eq_pair(bl, br);
    let ((p, k1, r1, b1), (q, k2, r2, b2)) =
        (parse_pow_log_side_tcb(&l)?, parse_pow_log_side_tcb(&r)?);
    let ratio = base_log_ratio_domain(&b1, &b2, domain)?;
    let (n1, n2) = reduced_ratio_pair(&k1, &k2.checked_mul(&ratio).ok()?, 4)?;
    for e in [&p, &q, &r1, &r2] {
        if !e.free_symbols().is_empty() {
            domain_check::require_positive(domain, e).ok()?;
        }
    }
    let eq = eval::eval_diff_is_zero;
    let (common, a_s, b_s) = if eq(&r1, &q) {
        (&q, &p, &r2)
    } else if eq(&p, &r2) {
        (&p, &r1, &q)
    } else if eq(&p, &q) {
        (&p, &r1, &r2)
    } else if eq(&r1, &r2) {
        (&r1, &p, &q)
    } else {
        return None;
    };
    let (f1, pa, pb) = (
        Expr::add(vec![common.clone(), Expr::int(-1)]),
        pow_int(a_s, n1),
        pow_int(b_s, n2.abs()),
    );
    let f2 = if n2 > 0 {
        difference_expr(&pa, &pb)
    } else {
        Expr::add(vec![Expr::mul(vec![pa, pb]), Expr::int(-1)])
    };
    Some(Expr::mul(vec![f1, f2]))
}

fn check_cross_exp_log_step(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    let (Some((RelOp::Eq, bl, br)), Some((RelOp::Eq, al, ar))) =
        (rel_parts(&step.before), rel_parts(&step.after))
    else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if let Err(f) = domain_check::check_domain(ctx.active_domain, bl, br) {
        return Some(f);
    }
    let Some(expected) = expected_cross_exp_log(bl, br, ctx.active_domain) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let ok = rational_eval::numerators_equal((&expected, &Expr::int(0)), (al, ar))
        || opaque_diff_is_zero(&difference_expr(al, ar), &expected);
    (!ok).then_some(VerifyFailure::NonZeroResidual)
}

fn expected_var_log_lift(log_side: &Expr, other: &Expr) -> Option<(Expr, Expr)> {
    let (arg, base) = log_parts(log_side)?;
    let c = eval_const_exp_rat(other, 0)?;
    if !c.denom().to_i64().is_some_and(|d| (1..=4).contains(&d))
        || c.numer().abs().to_i64().is_none_or(|n| n > 8)
    {
        return None;
    }
    let ((u, ae), (v, be)) = (strip_pos_root(arg), strip_pos_root(&base));
    if c.is_zero() {
        return Some((u, Expr::int(1)));
    }
    let (m, n) = reduced_ratio_pair(&ae, &be.checked_mul(&c).ok()?, 6)?;
    let (up, vp) = (pow_int(&u, m), pow_int(&v, n.abs()));
    Some(if n > 0 {
        (up, vp)
    } else {
        (Expr::mul(vec![up, vp]), Expr::int(1))
    })
}

/// Independently verifies variable-base and RHS-log `ApplyInjective::LogLift` steps.
pub(crate) fn check_log_lift_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<VerifyFailure> {
    let (Some((RelOp::Eq, bl, br)), Some((RelOp::Eq, al, ar))) =
        (rel_parts(&step.before), rel_parts(&step.after))
    else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    if let Err(f) = domain_check::check_domain(ctx.active_domain, bl, br) {
        return Some(f);
    }
    let pair_ok = |el: &Expr, er: &Expr| -> bool {
        rational_eval::numerators_equal((el, er), (al, ar))
            || (eval::equivalent(el, al) && eval::equivalent(er, ar))
            || (eval::equivalent(el, ar) && eval::equivalent(er, al))
    };
    for (ls, os) in [(bl, br), (br, bl)] {
        if let Some((arg, base)) = log_parts(ls)
            && exact_eval::valid_exp_base(&base)
            && pair_ok(arg, &Expr::pow(base, os.clone()))
        {
            return None;
        }
        if let Some((el, er)) = expected_var_log_lift(ls, os)
            && pair_ok(&el, &er)
        {
            return None;
        }
    }
    Some(VerifyFailure::NonZeroResidual)
}

/// Independently certifies `NoSolution` for exp-log cancel, variable-base `LogLift`,
/// and cross-exp-log equations using ONLY intrinsic domain constraints.
pub(crate) fn proves_empty_exp_log(ctx: &VerificationContext<'_>) -> bool {
    let Some((RelOp::Eq, bl, br)) = rel_parts(ctx.original_problem) else {
        return false;
    };
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let mut req = BTreeSet::new();
    domain_check::collect_required(ctx.original_problem, BaseSet::Real, &mut req);
    let intrinsic = Domain {
        base_set: BaseSet::Real,
        constraints: req,
    };
    let mut changed = false;
    let pair = match (
        rewrite_exp_log_in_domain(bl, &intrinsic, &mut changed),
        rewrite_exp_log_in_domain(br, &intrinsic, &mut changed),
    ) {
        (Some(el), Some(er)) if changed => Some((el, er)),
        _ => expected_var_log_lift(bl, br)
            .or_else(|| expected_var_log_lift(br, bl))
            .or_else(|| expected_cross_exp_log(bl, br, &intrinsic).map(|e| (e, Expr::int(0)))),
    };
    let Some((el, er)) = pair else { return false };
    let Some((numer, _)) = rational_eval::univariate_fraction(&el, &er, &var) else {
        return false;
    };
    if numer.is_zero() {
        return false;
    }
    if sturm::real_root_count(&numer) == Ok(0) {
        return true;
    }
    let Some(roots) = interval_roots::roots_of(&numer) else {
        return false;
    };
    sturm::real_root_count(&numer) == Ok(roots.len())
        && roots
            .iter()
            .all(|r| !interval_scan::in_intrinsic_domain(ctx, &var, r))
}

/// Proves a substituted constant exponential-log equality holds (`left == right`).
pub(crate) fn substituted_exp_log_zero(left: &Expr, right: &Expr) -> bool {
    if let (Some(lv), Some(rv)) = (eval_const_exp_log(left, 0), eval_const_exp_log(right, 0))
        && lv == rv
    {
        return true;
    }
    super::log_atom_subst_verify::substituted_log_lift_or_cross_zero(left, right)
}
