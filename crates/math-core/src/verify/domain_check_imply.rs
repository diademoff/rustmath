//! Domain implication helpers for the compositional M3 checkers.
//!
//! Extends the structural guard check with a small set of sound implications
//! (`NonZero(a*b)`, `Positive(|u|)`, `NonZero(ln(c))`, `Positive(u^2 + c)`) so a
//! step can reuse facts the scope already established without trusting rule
//! metadata.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, MathConst, VerifyFailure};
use crate::num::Int;

use super::domain_check;
use super::{eval, exact_eval};

pub(crate) use super::domain_check_const::reject_unsatisfiable_const;

/// Maximum implication nesting before the checker gives up.
const MAX_IMPLY_DEPTH: usize = 4;

/// Checks that `active` covers every constraint in `required`.
pub(crate) fn covers_set(
    active: &Domain,
    required: &BTreeSet<Constraint>,
) -> Result<(), VerifyFailure> {
    for constraint in required {
        if !implies(active, constraint, 0) {
            return Err(VerifyFailure::MissingDomainGuard(constraint.clone()));
        }
    }
    Ok(())
}

fn implies(active: &Domain, needed: &Constraint, depth: usize) -> bool {
    if depth > MAX_IMPLY_DEPTH {
        return false;
    }
    if domain_check::covers(active, needed) {
        return true;
    }
    let next = depth + 1;
    match needed {
        Constraint::NonZero(expr) => implies_nonzero(active, expr, next),
        Constraint::Positive(expr) => implies_positive(active, expr, next),
        Constraint::NonNegative(expr) => implies_nonnegative(active, expr, next),
        Constraint::Negative(_) | Constraint::Zero(_) => false,
    }
}

fn implies_nonzero(active: &Domain, expr: &Expr, depth: usize) -> bool {
    if let Expr::Mul(items) = expr {
        return items
            .iter()
            .all(|item| implies(active, &Constraint::NonZero(item.clone()), depth));
    }
    if let Expr::Pow(base, exponent) = expr
        && exact_eval::constant_rational(exponent).is_some_and(|value| value.is_integer())
    {
        return implies(active, &Constraint::NonZero(base.as_ref().clone()), depth);
    }
    if let Some(inner) = negated(expr)
        && implies(active, &Constraint::NonZero(inner.clone()), depth)
    {
        return true;
    }
    for constraint in &active.constraints {
        let Constraint::NonZero(present) = constraint else {
            continue;
        };
        if super::trig_equiv::equivalent(present, expr) {
            return true;
        }
        if let Some(factors) = product_factors(present)
            && factors.iter().any(|factor| eval::equivalent(factor, expr))
        {
            return true;
        }
    }
    if let Expr::Func(FuncKind::Ln, args) = expr
        && let [argument] = args.as_slice()
    {
        let positive = implies(active, &Constraint::Positive(argument.clone()), depth);
        let away_from_one = implies(
            active,
            &Constraint::NonZero(Expr::add(vec![argument.clone(), Expr::int(-1)])),
            depth,
        );
        return positive && away_from_one;
    }
    if let Expr::Func(FuncKind::Abs, args) = expr
        && let [argument] = args.as_slice()
    {
        return implies(active, &Constraint::NonZero(argument.clone()), depth);
    }
    if rational_fraction_nonzero(active, expr, depth)
        || poly_divisibility_nonzero(active, expr)
        || multivar_divisibility_nonzero(active, expr)
    {
        return true;
    }
    constant_nonzero(expr)
}

/// Proves `P(x) != 0` when `P` divides a guarded polynomial (`A*B != 0 => A != 0`)
/// or factors completely into guarded polynomials (`A != 0 && B != 0 => A*B != 0`).
fn poly_divisibility_nonzero(active: &Domain, expr: &Expr) -> bool {
    let symbols = expr.free_symbols();
    if symbols.len() != 1 {
        return false;
    }
    let Some(var) = symbols.into_iter().next() else {
        return false;
    };
    let Some((target, den)) = super::rational_eval::univariate_fraction(expr, &Expr::int(0), &var)
    else {
        return false;
    };
    if target.is_zero() || den.degree() != Some(0) {
        return false;
    }
    let mut guards = Vec::new();
    for constraint in &active.constraints {
        if let Constraint::NonZero(present) = constraint
            && let Some((g, g_den)) =
                super::rational_eval::univariate_fraction(present, &Expr::int(0), &var)
            && g_den.degree() == Some(0)
            && g.degree().is_some_and(|d| d >= 1)
        {
            if let Ok((_, rem)) = g.checked_div_rem(&target)
                && rem.is_zero()
            {
                return true;
            }
            guards.push(g);
        }
    }
    let mut rem_poly = target;
    for _ in 0..8 {
        if rem_poly.degree() == Some(0) {
            return !rem_poly.is_zero();
        }
        let mut divided = false;
        for g in &guards {
            if let Ok((q, r)) = rem_poly.checked_div_rem(g)
                && r.is_zero()
            {
                rem_poly = q;
                divided = true;
                break;
            }
        }
        if !divided {
            break;
        }
    }
    rem_poly.degree() == Some(0) && !rem_poly.is_zero()
}

/// Proves multivariate `P != 0` from guarded rational/polynomial `G != 0` via exact
/// graded-lex division (`P | num(G) => P != 0`, and `G1 != 0 && G2 != 0 => G1*G2 != 0`).
fn multivar_divisibility_nonzero(active: &Domain, expr: &Expr) -> bool {
    let Some((target, den)) = super::rational_eval::fraction(expr) else {
        return false;
    };
    if target.is_empty() || eval::constant_of(&den).is_none() {
        return false;
    }
    let mut guards = Vec::new();
    for constraint in &active.constraints {
        if let Constraint::NonZero(present) = constraint
            && let Some((g_num, _)) = super::rational_eval::fraction(present)
            && !g_num.is_empty()
        {
            if poly_divides(&g_num, &target) {
                return true;
            }
            if eval::constant_of(&g_num).is_none() {
                guards.push(g_num);
            }
        }
    }
    let mut rem = target;
    for _ in 0..8 {
        if eval::constant_of(&rem).is_some() {
            return !rem.is_empty();
        }
        let mut divided = false;
        for g in &guards {
            if let Some(q) = exact_div_surd_poly(&rem, g) {
                rem = q;
                divided = true;
                break;
            }
        }
        if !divided {
            break;
        }
    }
    eval::constant_of(&rem).is_some() && !rem.is_empty()
}

fn poly_divides(dividend: &eval::Polynomial, divisor: &eval::Polynomial) -> bool {
    exact_div_surd_poly(dividend, divisor).is_some()
}

fn exact_div_surd_poly(
    dividend: &eval::Polynomial,
    divisor: &eval::Polynomial,
) -> Option<eval::Polynomial> {
    if divisor.is_empty() || dividend.is_empty() {
        return None;
    }
    let (d_mon, d_coeff) = lead_surd_term(divisor)?;
    let mut rem = dividend.clone();
    let mut quot = eval::Polynomial::new();
    for _ in 0..64 {
        let Some((r_mon, r_coeff)) = lead_surd_term(&rem) else {
            let check = eval::mul_poly(&quot, divisor).ok()?;
            return (check == *dividend).then_some(quot);
        };
        let q_mon = sub_monomial_i32(r_mon, d_mon)?;
        let q_coeff = r_coeff.checked_div(d_coeff).ok()?;
        let mut term = eval::Polynomial::new();
        term.insert(q_mon, q_coeff);
        quot = eval::add_poly(&quot, &term).ok()?;
        let prod = eval::mul_poly(&term, divisor).ok()?;
        rem = eval::sub_poly(&rem, &prod).ok()?;
        if rem.len() > 64 {
            return None;
        }
    }
    None
}

fn lead_surd_term(
    poly: &eval::Polynomial,
) -> Option<(&eval::Monomial, &crate::canon::surd::QuadSurd)> {
    poly.iter().max_by(|(l, _), (r, _)| cmp_monomial_i32(l, r))
}

fn cmp_monomial_i32(a: &eval::Monomial, b: &eval::Monomial) -> core::cmp::Ordering {
    let deg_a: i64 = a.values().map(|&v| i64::from(v)).sum();
    let deg_b: i64 = b.values().map(|&v| i64::from(v)).sum();
    deg_a.cmp(&deg_b).then_with(|| {
        let (mut ia, mut ib) = (a.iter().peekable(), b.iter().peekable());
        loop {
            match (ia.peek(), ib.peek()) {
                (None, None) => return core::cmp::Ordering::Equal,
                (Some(_), None) => return core::cmp::Ordering::Greater,
                (None, Some(_)) => return core::cmp::Ordering::Less,
                (Some(&(ka, va)), Some(&(kb, vb))) => match ka.cmp(kb) {
                    core::cmp::Ordering::Less => return core::cmp::Ordering::Greater,
                    core::cmp::Ordering::Greater => return core::cmp::Ordering::Less,
                    core::cmp::Ordering::Equal => {
                        if va != vb {
                            return va.cmp(vb);
                        }
                        ia.next();
                        ib.next();
                    }
                },
            }
        }
    })
}

fn sub_monomial_i32(a: &eval::Monomial, b: &eval::Monomial) -> Option<eval::Monomial> {
    let mut out = a.clone();
    for (var, &exp) in b {
        let have = out.get(var).copied().unwrap_or(0);
        if exp < 0 || have < exp {
            return None;
        }
        let rem = have - exp;
        if rem == 0 {
            out.remove(var);
        } else {
            out.insert(var.clone(), rem);
        }
    }
    Some(out)
}

fn rational_fraction_nonzero(active: &Domain, expr: &Expr, depth: usize) -> bool {
    let symbols = expr.free_symbols();
    if symbols.len() != 1 {
        return false;
    }
    let Some(var) = symbols.into_iter().next() else {
        return false;
    };
    let Some((numer, denom)) = super::rational_eval::univariate_fraction(expr, &Expr::int(0), &var)
    else {
        return false;
    };
    if !denom.degree().is_some_and(|degree| degree >= 1) || numer.is_zero() {
        return false;
    }
    implies(active, &Constraint::NonZero(numer.to_expr(&var)), depth)
        && implies(active, &Constraint::NonZero(denom.to_expr(&var)), depth)
}

fn implies_positive(active: &Domain, expr: &Expr, depth: usize) -> bool {
    if constant_positive(expr) {
        return true;
    }
    if !matches!(active.base_set, BaseSet::Real | BaseSet::Integer) {
        return false;
    }
    if let Expr::Func(FuncKind::Abs, args) = expr
        && let [argument] = args.as_slice()
        && implies(active, &Constraint::NonZero(argument.clone()), depth)
    {
        return true;
    }
    if is_positive_square(active, expr, depth) {
        return true;
    }
    match expr {
        Expr::Add(items) => {
            !items.is_empty()
                && items
                    .iter()
                    .all(|item| is_square(item) || constant_nonnegative(item))
                && items
                    .iter()
                    .any(|item| constant_positive(item) || is_positive_square(active, item, depth))
        }
        _ => false,
    }
}

fn implies_nonnegative(active: &Domain, expr: &Expr, depth: usize) -> bool {
    if !matches!(active.base_set, BaseSet::Real | BaseSet::Integer) {
        return false;
    }
    if matches!(expr, Expr::Func(FuncKind::Abs, args) if args.len() == 1) {
        return true;
    }
    if constant_nonnegative(expr) || is_square(expr) {
        return true;
    }
    match expr {
        Expr::Add(items) => items
            .iter()
            .all(|item| is_square(item) || constant_nonnegative(item)),
        Expr::Pow(_, _) => is_positive_square(active, expr, depth),
        _ => false,
    }
}

fn is_positive_square(active: &Domain, expr: &Expr, depth: usize) -> bool {
    let Expr::Pow(base, exponent) = expr else {
        return false;
    };
    is_even_positive(exponent)
        && implies(active, &Constraint::NonZero(base.as_ref().clone()), depth)
}

fn is_square(expr: &Expr) -> bool {
    matches!(expr, Expr::Pow(_, exponent) if is_even_positive(exponent))
}

fn is_even_positive(exponent: &Expr) -> bool {
    exact_eval::constant_rational(exponent).is_some_and(|value| {
        value.is_integer() && value.numer().to_i64().is_some_and(|n| n > 0 && n % 2 == 0)
    })
}

fn product_factors(expr: &Expr) -> Option<Vec<&Expr>> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    Some(items.iter().filter(|item| !is_minus_one(item)).collect())
}

fn negated(expr: &Expr) -> Option<&Expr> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    match items.as_slice() {
        [first, second] if is_minus_one(first) => Some(second),
        _ => None,
    }
}

fn is_minus_one(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if *value == Int::from_i64(-1))
}

fn constant_nonzero(expr: &Expr) -> bool {
    if exact_eval::constant_expr_value(expr).is_some_and(|value| value != eval::zero_surd()) {
        return true;
    }
    constant_positive_power_minus_one(expr)
}

/// Proves `r^q - 1 != 0` when `r > 0`, `r != 1`, and rational `q != 0` (including `root(n, r)`).
fn constant_positive_power_minus_one(expr: &Expr) -> bool {
    let Expr::Add(items) = expr else {
        return false;
    };
    let [first, second] = items.as_slice() else {
        return false;
    };
    let candidate = if is_minus_one(first) {
        second
    } else if is_minus_one(second) {
        first
    } else {
        return false;
    };
    match candidate {
        Expr::Pow(base, exponent) => {
            exact_eval::constant_positive_non_one(base)
                && exact_eval::constant_rational(exponent).is_some_and(|q| !q.is_zero())
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            exact_eval::constant_rational(&args[0])
                .is_some_and(|d| d.is_integer() && d.numer().to_i64().is_some_and(|n| n >= 2))
                && exact_eval::constant_positive_non_one(&args[1])
        }
        _ => false,
    }
}

fn constant_positive(expr: &Expr) -> bool {
    if matches!(expr, Expr::Const(MathConst::E | MathConst::Pi)) {
        return true;
    }
    if exact_eval::is_provably_positive_const(expr) {
        return true;
    }
    if exact_eval::constant_expr_value(expr)
        .is_some_and(|value| value.sign_real().ok() == Some(Ordering::Greater))
    {
        return true;
    }
    match expr {
        Expr::Pow(base, exponent) => {
            constant_positive(base) && exact_eval::constant_rational(exponent).is_some()
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            exact_eval::constant_rational(&args[0])
                .is_some_and(|d| d.is_integer() && d.numer().to_i64().is_some_and(|n| n >= 2))
                && constant_positive(&args[1])
        }
        _ => false,
    }
}

fn constant_nonnegative(expr: &Expr) -> bool {
    exact_eval::constant_expr_value(expr).is_some_and(|value| {
        matches!(
            value.sign_real().ok(),
            Some(Ordering::Greater | Ordering::Equal)
        )
    })
}
