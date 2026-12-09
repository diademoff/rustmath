//! Extended exact log-difference verification and rational-interval positivity proofs.

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::num::{Int, Rat};

use super::obligations::VerificationContext;
use super::{domain_check, exact_eval, rational_eval, trig_equiv};

/// Splits `b^(u + c)` into `b^u * b^c` for a valid positive rational base and small integer `c`.
pub(crate) fn split_shifted_power(base: &Expr, exponent: &Expr) -> Option<Expr> {
    if !exact_eval::valid_exp_base(base) {
        return None;
    }
    let Expr::Add(items) = exponent else {
        return None;
    };
    if items.len() < 2 {
        return None;
    }
    let mut shift = 0i64;
    let mut rest = Vec::new();
    for item in items {
        if let Some(val) = exact_eval::constant_rational(item)
            && val.is_integer()
            && let Some(n) = val.numer().to_i64()
        {
            shift = shift.checked_add(n)?;
        } else {
            rest.push(item.clone());
        }
    }
    if shift == 0 || shift.abs() > 16 || rest.is_empty() {
        return None;
    }
    let rest_exp = if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::add(rest)
    };
    Some(Expr::mul(vec![
        Expr::pow(base.clone(), rest_exp),
        Expr::pow(base.clone(), Expr::int(shift)),
    ]))
}

/// Recursively expands shifted powers `b^(u + c) -> b^u * b^c` for positive constant bases.
pub(crate) fn expand_shifted_powers(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(base, exponent) => {
            let base_exp = expand_shifted_powers(base);
            let exp_exp = expand_shifted_powers(exponent);
            split_shifted_power(&base_exp, &exp_exp).unwrap_or_else(|| Expr::pow(base_exp, exp_exp))
        }
        Expr::Add(items) => Expr::add(items.iter().map(expand_shifted_powers).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(expand_shifted_powers).collect()),
        Expr::Func(kind, args) => {
            Expr::func(*kind, args.iter().map(expand_shifted_powers).collect())
        }
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            expand_shifted_powers(left),
            expand_shifted_powers(right),
        ),
        other => other.clone(),
    }
}

/// Proves `expr > 0` via certified exact `Rat` interval arithmetic with `e ∈ (2.718281828, 2.718281829)`.
pub(crate) fn is_interval_positive(expr: &Expr) -> bool {
    expr.free_symbols().is_empty() && rat_interval(expr, 0).is_some_and(|(lo, _)| lo.is_positive())
}

/// Proves `log_b(u1) - log_b(u2) = k` at `var = root` via `u1 > 0, u2 > 0, u1 == b^k * u2`.
pub(crate) fn diff_linear_log_zero(problem: &Expr, var: &SymbolId, root: &Expr) -> bool {
    let Some((base, arg1, arg2, k_rat)) = parse_diff_log(problem) else {
        return false;
    };
    let sub1 = domain_check::substitute_expr(&arg1, var, root);
    let sub2 = domain_check::substitute_expr(&arg2, var, root);
    if !exact_eval::is_provably_positive_const(&sub1)
        || !exact_eval::is_provably_positive_const(&sub2)
    {
        return false;
    }
    let target = if k_rat.is_zero() {
        Expr::int(1)
    } else if k_rat.is_one() {
        base
    } else {
        Expr::pow(base, rat_expr(&k_rat))
    };
    trig_equiv::equivalent(&sub1, &Expr::mul(vec![target, sub2]))
}

/// Proves extended logarithmic or equal-radical equations have no real solution.
pub(crate) fn diff_linear_log_empty(
    ctx: &VerificationContext<'_>,
    left: &Expr,
    right: &Expr,
) -> bool {
    if same_base_power_log_empty(ctx, left, right) || equal_sqrt_empty(ctx, left, right) {
        return true;
    }
    if let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem)
        && super::domain_filter_log_quad::single_log_quad_empty(left, right, &var)
    {
        return true;
    }
    let eq = Expr::rel(RelOp::Eq, left.clone(), right.clone());
    let Some((base, arg1, arg2, k_rat)) = parse_diff_log(&eq) else {
        return false;
    };
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let (Some((p1, q1)), Some((p2, q2))) = (linear_rat(&arg1, &var), linear_rat(&arg2, &var))
    else {
        return false;
    };
    let Some((t_lo, t_hi)) = rat_interval(&Expr::pow(base, rat_expr(&k_rat)), 0) else {
        return false;
    };
    let (prod_lo, prod_hi) = match (p2.checked_mul(&t_lo), p2.checked_mul(&t_hi)) {
        (Ok(a), Ok(b)) if a <= b => (a, b),
        (Ok(a), Ok(b)) => (b, a),
        _ => return false,
    };
    let denom_ord = if p1 > prod_hi {
        Ordering::Greater
    } else if p1 < prod_lo {
        Ordering::Less
    } else if prod_lo == prod_hi && p1 == prod_lo {
        Ordering::Equal
    } else {
        return false;
    };
    let Ok(det) = p1
        .checked_mul(&q2)
        .and_then(|lhs| p2.checked_mul(&q1).and_then(|rhs| lhs.checked_sub(&rhs)))
    else {
        return false;
    };
    if denom_ord == Ordering::Equal {
        return !det.is_zero();
    }
    det.is_zero() || (det.is_positive() != (denom_ord == Ordering::Greater))
}

/// Proves `c1 * log_b(u1) = c2 * log_b(u2)` has no real solution in its positivity domain.
fn same_base_power_log_empty(ctx: &VerificationContext<'_>, left: &Expr, right: &Expr) -> bool {
    let (Some((c1, b1, u1)), Some((c2, b2, u2))) = (pos_int_log(left), pos_int_log(right)) else {
        return false;
    };
    if b1 != b2 || !exact_eval::valid_exp_base(&b1) {
        return false;
    }
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let lhs = Expr::pow(u1, Expr::int(c1));
    let rhs = Expr::pow(u2, Expr::int(c2));
    let Some((numer, _)) = rational_eval::univariate_fraction(&lhs, &rhs, &var) else {
        return false;
    };
    if numer.is_zero() {
        return false;
    }
    if super::sturm::real_root_count(&numer) == Ok(0) {
        return true;
    }
    let Some(roots) = super::interval_scan::roots_of(&numer) else {
        return false;
    };
    super::sturm::real_root_count(&numer) == Ok(roots.len())
        && roots.iter().all(|root| {
            domain_check::violated_constraint(ctx.active_domain, ctx.original_problem, &var, root)
                .is_some()
        })
}

fn pos_int_log(expr: &Expr) -> Option<(i64, Expr, Expr)> {
    if let Some((b, a)) = log_parts(expr) {
        return Some((1, b, a));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut found = None;
    for item in items {
        if let Some(val) = exact_eval::constant_rational(item) {
            coeff = coeff.checked_mul(&val).ok()?;
        } else if let Some((b, a)) = log_parts(item) {
            if found.is_some() {
                return None;
            }
            found = Some((b, a));
        } else {
            return None;
        }
    }
    let (b, a) = found?;
    let n = coeff
        .is_integer()
        .then(|| coeff.numer().to_i64())
        .flatten()?;
    (1..=4).contains(&n).then_some((n, b, a))
}

/// Proves `sqrt(A) = sqrt(B)` has no real solution when `A = B` has no valid roots.
fn equal_sqrt_empty(ctx: &VerificationContext<'_>, left: &Expr, right: &Expr) -> bool {
    let (Expr::Func(FuncKind::Sqrt, la), Expr::Func(FuncKind::Sqrt, ra)) = (left, right) else {
        return false;
    };
    let ([a], [b]) = (la.as_slice(), ra.as_slice()) else {
        return false;
    };
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let Some((numer, _)) = rational_eval::univariate_fraction(a, b, &var) else {
        return false;
    };
    if numer.is_zero() {
        return false;
    }
    if super::sturm::real_root_count(&numer) == Ok(0) {
        return true;
    }
    let Some(roots) = super::interval_scan::roots_of(&numer) else {
        return false;
    };
    super::sturm::real_root_count(&numer) == Ok(roots.len())
        && roots.iter().all(|root| {
            domain_check::violated_constraint(ctx.active_domain, ctx.original_problem, &var, root)
                .is_some()
        })
}

fn parse_diff_log(problem: &Expr) -> Option<(Expr, Expr, Expr, Rat)> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    let (log_side, const_side, flipped) = if right.free_symbols().is_empty() {
        (left.as_ref(), right.as_ref(), false)
    } else if left.free_symbols().is_empty() {
        (right.as_ref(), left.as_ref(), true)
    } else {
        return None;
    };
    let k_rat = exact_eval::constant_rational(const_side)?;
    let mut terms = Vec::new();
    flatten_add(log_side, &mut terms);
    if terms.len() != 2 {
        return None;
    }
    let (mut pos, mut neg) = (None, None);
    for term in terms {
        let (sign, base, arg) = signed_log_term(term)?;
        if sign == 1 && pos.is_none() {
            pos = Some((base, arg));
        } else if sign == -1 && neg.is_none() {
            neg = Some((base, arg));
        } else {
            return None;
        }
    }
    let ((b1, arg1), (b2, arg2)) = (pos?, neg?);
    if b1 != b2 || !exact_eval::valid_exp_base(&b1) {
        return None;
    }
    let k = if flipped { k_rat.neg_val() } else { k_rat };
    Some((b1, arg1, arg2, k))
}

fn signed_log_term(expr: &Expr) -> Option<(i8, Expr, Expr)> {
    if let Some((b, a)) = log_parts(expr) {
        return Some((1, b, a));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut sign = 1i8;
    let mut found = None;
    for item in items {
        if let Some(val) = exact_eval::constant_rational(item) {
            if val.is_one() {
                continue;
            }
            if val.neg_val().is_one() {
                sign = -sign;
                continue;
            }
            return None;
        }
        if found.is_some() {
            return None;
        }
        found = log_parts(item);
        found.as_ref()?;
    }
    let (b, a) = found?;
    Some((sign, b, a))
}

fn log_parts(expr: &Expr) -> Option<(Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((Expr::Const(MathConst::E), args[0].clone()))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            Some((Expr::int(10), args[0].clone()))
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            Some((args[1].clone(), args[0].clone()))
        }
        _ => None,
    }
}

fn linear_rat(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let poly = super::eval::polynomial(expr).ok()??;
    let coeffs = rational_eval::univariate(&poly, var)?;
    if coeffs.keys().next_back().copied().unwrap_or(0) > 1 {
        return None;
    }
    let (mut p, mut q) = (Rat::zero(), Rat::zero());
    for (deg, surd) in coeffs {
        if !surd.b().is_zero() {
            return None;
        }
        if deg == 1 {
            p = surd.a().clone();
        } else {
            q = surd.a().clone();
        }
    }
    (!p.is_zero()).then_some((p, q))
}

fn rat_interval(expr: &Expr, depth: usize) -> Option<(Rat, Rat)> {
    if depth > 32 {
        return None;
    }
    match expr {
        Expr::Int(v) => {
            let r = Rat::from_int(v.clone());
            Some((r.clone(), r))
        }
        Expr::Rat(r) => Some((r.clone(), r.clone())),
        Expr::Const(MathConst::E) => Some((
            Rat::new(Int::from_i64(2_718_281_828), Int::from_i64(1_000_000_000)).ok()?,
            Rat::new(Int::from_i64(2_718_281_829), Int::from_i64(1_000_000_000)).ok()?,
        )),
        Expr::Add(items) => {
            let (mut lo, mut hi) = (Rat::zero(), Rat::zero());
            for item in items {
                let (a, b) = rat_interval(item, depth + 1)?;
                lo = lo.checked_add(&a).ok()?;
                hi = hi.checked_add(&b).ok()?;
            }
            Some((lo, hi))
        }
        Expr::Mul(items) => {
            let (mut lo, mut hi) = (Rat::one(), Rat::one());
            for item in items {
                let (a, b) = rat_interval(item, depth + 1)?;
                let products = [
                    lo.checked_mul(&a).ok()?,
                    lo.checked_mul(&b).ok()?,
                    hi.checked_mul(&a).ok()?,
                    hi.checked_mul(&b).ok()?,
                ];
                lo = products.iter().min()?.clone();
                hi = products.iter().max()?.clone();
            }
            Some((lo, hi))
        }
        Expr::Pow(base, exp) => {
            let k = exact_eval::constant_rational(exp)?;
            let n = k.is_integer().then(|| k.numer().to_i64()).flatten()?;
            if n.unsigned_abs() > 16 {
                return None;
            }
            let (a, b) = rat_interval(base, depth + 1)?;
            interval_pow(&a, &b, i32::try_from(n).ok()?)
        }
        _ => None,
    }
}

fn interval_pow(lo: &Rat, hi: &Rat, n: i32) -> Option<(Rat, Rat)> {
    if n == 0 {
        return (!lo.is_negative() || hi.is_negative()).then_some((Rat::one(), Rat::one()));
    }
    if n < 0 {
        if !lo.is_positive() && !hi.is_negative() {
            return None;
        }
        let (p_lo, p_hi) = interval_pow(lo, hi, -n)?;
        if !p_lo.is_positive() && !p_hi.is_negative() {
            return None;
        }
        return Some((
            Rat::one().checked_div(&p_hi).ok()?,
            Rat::one().checked_div(&p_lo).ok()?,
        ));
    }
    let a = lo.checked_pow(n).ok()?;
    let b = hi.checked_pow(n).ok()?;
    if n % 2 == 0 && lo.is_negative() && hi.is_positive() {
        Some((Rat::zero(), a.max(b)))
    } else if a <= b {
        Some((a, b))
    } else {
        Some((b, a))
    }
}

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add(item, out);
            }
        }
        other => out.push(other),
    }
}
