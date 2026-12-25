//! Independent log-linear normal form for logarithm identities.
//!
//! An expression is represented as a rational constant plus a rational linear
//! combination of `ln(atom)` terms. Two expressions with the same normal form
//! are equal on the shared positive domain; the step-level domain check still
//! requires every `ln` argument to be guarded positive.

use std::collections::BTreeMap;

use crate::ast::{Constraint, Domain, Expr, FuncKind, MathConst};
use crate::num::Rat;

use super::exact_eval::as_rat;

const MAX_DEPTH: usize = 64;

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer().clone())
    } else {
        Expr::Rat(value.clone())
    }
}

type Coeffs = BTreeMap<Expr, Rat>;
type Pair = (Rat, Coeffs);

/// Returns the log-linear form of `expr`, or `None` when it is not affine in logs.
pub(crate) fn linear(expr: &Expr) -> Option<Pair> {
    let (constant, coeffs) = linear_at(expr, None, 0)?;
    normalize((constant, coeffs))
}

/// True when `left = right` follows from the log-linear forms under `domain`.
pub(crate) fn identity_under(left: &Expr, right: &Expr, domain: &Domain) -> bool {
    if domain.base_set == crate::ast::BaseSet::Complex
        || super::domain_check::check_domain(domain, left, right).is_err()
        || !(logs_guarded(left, domain, 0) && logs_guarded(right, domain, 0))
    {
        return false;
    }
    let (Some(left), Some(right)) = (
        linear_at(left, Some(domain), 0),
        linear_at(right, Some(domain), 0),
    ) else {
        return false;
    };
    matches!(
        (normalize(left), normalize(right)),
        (Some(first), Some(second)) if first == second
    )
}

/// Checks `slope * got_expr * ln(base) == ln(t)` via exact log-linear normal form.
pub(crate) fn log_base_equiv(
    t: &crate::canon::surd::QuadSurd,
    base: &Expr,
    slope: &Rat,
    got_expr: &Expr,
    domain: &Domain,
) -> bool {
    if !t.b().is_zero() || !t.a().is_positive() {
        return false;
    }
    let Some(lhs) = scale_by_ln_base(got_expr, base) else {
        return false;
    };
    let lhs_scaled = Expr::mul(vec![rat_expr(slope), lhs]);
    identity_under(&lhs_scaled, &Expr::ln(rat_expr(t.a())), domain)
}

fn scale_by_ln_base(expr: &Expr, base: &Expr) -> Option<Expr> {
    match expr {
        Expr::Add(items) => items
            .iter()
            .map(|item| scale_by_ln_base(item, base))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(items) => {
            let mut log_idx = None;
            for (i, item) in items.iter().enumerate() {
                if is_log_of_base(item, base).is_some() {
                    if log_idx.is_some() {
                        return None;
                    }
                    log_idx = Some(i);
                }
            }
            if let Some(idx) = log_idx {
                let mut out = items.clone();
                let arg = is_log_of_base(&items[idx], base)?;
                out[idx] = Expr::ln(arg);
                Some(Expr::mul(out))
            } else {
                let mut out = items.clone();
                out.push(Expr::ln(base.clone()));
                Some(Expr::mul(out))
            }
        }
        other => match is_log_of_base(other, base) {
            Some(arg) => Some(Expr::ln(arg)),
            None => Some(Expr::mul(vec![other.clone(), Expr::ln(base.clone())])),
        },
    }
}

fn is_log_of_base(expr: &Expr, base: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let same = args[1] == *base
                || super::exact_eval::constant_rational(&args[1])
                    .zip(super::exact_eval::constant_rational(base))
                    .is_some_and(|(a, b)| a == b);
            same.then(|| args[0].clone())
        }
        Expr::Func(FuncKind::Ln, args)
            if args.len() == 1 && matches!(base, Expr::Const(MathConst::E)) =>
        {
            Some(args[0].clone())
        }
        Expr::Func(FuncKind::Log10, args)
            if args.len() == 1
                && super::exact_eval::constant_rational(base) == Some(Rat::from_i64(10)) =>
        {
            Some(args[0].clone())
        }
        _ => None,
    }
}

/// Every logarithm in `expr` must be defined on `domain`.
pub(crate) fn logs_guarded(expr: &Expr, domain: &Domain, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            positive_under(domain, &args[0]) && logs_guarded(&args[0], domain, next)
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            positive_under(domain, &args[0])
                && positive_under(domain, &args[1])
                && nonzero_under(domain, &Expr::add(vec![args[1].clone(), Expr::int(-1)]))
                && logs_guarded(&args[0], domain, next)
                && logs_guarded(&args[1], domain, next)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) | Expr::Func(_, items) => {
            items.iter().all(|item| logs_guarded(item, domain, next))
        }
        Expr::Pow(base, exponent) => {
            logs_guarded(base, domain, next) && logs_guarded(exponent, domain, next)
        }
        Expr::Rel(_, left, right) => {
            logs_guarded(left, domain, next) && logs_guarded(right, domain, next)
        }
        _ => true,
    }
}

fn positive_under(domain: &Domain, expr: &Expr) -> bool {
    super::domain_check::covers(domain, &Constraint::positive(expr.clone()))
        || super::exact_eval::is_provably_positive_const(expr)
        || matches!(
            expr,
            Expr::Mul(items) if !items.is_empty() && items.iter().all(|item| positive_under(domain, item))
        )
}

fn nonzero_under(domain: &Domain, expr: &Expr) -> bool {
    super::domain_check::covers(domain, &Constraint::non_zero(expr.clone()))
        || super::exact_eval::constant_rational(expr).is_some_and(|v| !v.is_zero())
}

fn nonnegative_under(domain: Option<&Domain>, expr: &Expr) -> bool {
    domain.is_some_and(|domain| {
        super::domain_check::covers(domain, &Constraint::non_negative(expr.clone()))
    })
}

/// Merges `ln(q)` atoms with rational `q` into a single `ln(product)`.
fn normalize(pair: Pair) -> Option<Pair> {
    let (constant, coeffs) = pair;
    let mut product = Rat::one();
    let mut rest = Coeffs::new();
    for (atom, coefficient) in coeffs {
        if let Some(value) = as_rat(&atom)
            && value.is_positive()
            && coefficient.is_integer()
            && let Some(power) = coefficient.numer().to_i64()
            && let Ok(power) = i32::try_from(power)
        {
            product = product.checked_mul(&value.checked_pow(power).ok()?).ok()?;
        } else {
            let slot = rest.entry(atom).or_insert_with(Rat::zero);
            *slot = slot.checked_add(&coefficient).ok()?;
        }
    }
    if product != Rat::one() {
        let slot = rest.entry(rat_expr(&product)).or_insert_with(Rat::zero);
        *slot = slot.checked_add(&Rat::one()).ok()?;
    }
    rest.retain(|_, coefficient| !coefficient.is_zero());
    Some((constant, rest))
}

fn sum(items: &[Expr], domain: Option<&Domain>, depth: usize) -> Option<Pair> {
    if depth > MAX_DEPTH {
        return None;
    }
    let mut constant = Rat::zero();
    let mut coeffs = Coeffs::new();
    for item in items {
        let (value, map) = linear_at(item, domain, depth + 1)?;
        constant = constant.checked_add(&value).ok()?;
        add_scaled(&mut coeffs, &map, &Rat::one())?;
    }
    Some((constant, coeffs))
}

fn product(items: &[Expr], domain: Option<&Domain>, depth: usize) -> Option<Pair> {
    if depth > MAX_DEPTH {
        return None;
    }
    let mut scalar = Rat::one();
    let mut log_part: Option<Pair> = None;
    for item in items {
        let (value, map) = linear_at(item, domain, depth + 1)?;
        if map.is_empty() {
            scalar = scalar.checked_mul(&value).ok()?;
        } else if log_part.is_none() {
            log_part = Some((value, map));
        } else {
            return None;
        }
    }
    match log_part {
        None => Some((scalar, Coeffs::new())),
        Some((value, map)) => {
            if scalar.is_zero() && domain.is_none() {
                return None;
            }
            let constant = scalar.checked_mul(&value).ok()?;
            let mut coeffs = Coeffs::new();
            add_scaled(&mut coeffs, &map, &scalar)?;
            Some((constant, coeffs))
        }
    }
}

fn linear_at(expr: &Expr, domain: Option<&Domain>, depth: usize) -> Option<Pair> {
    if depth > MAX_DEPTH {
        return None;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) => Some((as_rat(expr)?, Coeffs::new())),
        Expr::Add(items) => sum(items, domain, depth),
        Expr::Mul(items) => product(items, domain, depth),
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => ln_expand(&args[0], domain, depth),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            base_log_expand(&args[0], &Expr::int(10), domain, depth)
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 && args[1].free_symbols().is_empty() => {
            base_log_expand(&args[0], &args[1], domain, depth)
        }
        Expr::Pow(base, exponent) if matches!(base.as_ref(), Expr::Const(MathConst::E)) => {
            let pair = linear_at(exponent, domain, depth + 1)?;
            let (constant, coeffs) = normalize(pair)?;
            (coeffs.is_empty() && constant.is_zero()).then_some((Rat::one(), Coeffs::new()))
        }
        _ => None,
    }
}

/// Expands `ln(arg)` into `constant + sum(coeff * ln(atom))`.
fn ln_expand(arg: &Expr, domain: Option<&Domain>, depth: usize) -> Option<Pair> {
    if depth > MAX_DEPTH {
        return None;
    }
    if arg.free_symbols().is_empty() {
        let positive = super::exact_eval::is_provably_positive_const(arg)
            || super::exact_eval::constant_expr_value(arg)
                .is_some_and(|v| v.sign_real().ok() == Some(core::cmp::Ordering::Greater));
        if !positive {
            return None;
        }
    } else if domain.is_none() {
        return None;
    }
    if matches!(arg, Expr::Int(value) if value.is_one()) {
        return Some((Rat::zero(), Coeffs::new()));
    }
    if matches!(arg, Expr::Const(MathConst::E)) {
        return Some((Rat::one(), Coeffs::new()));
    }
    match arg {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            // `|u| = u` once the domain proves `u >= 0`.
            if nonnegative_under(domain, &args[0]) {
                ln_expand(&args[0], domain, depth + 1)
            } else {
                atom(arg)
            }
        }
        Expr::Pow(base, exponent) => ln_expand_pow(arg, base, exponent, domain, depth),
        Expr::Mul(items) => {
            if let Some(active) = domain {
                if items.iter().any(|item| {
                    super::domain_check::check_domain(active, item, &Expr::int(0)).is_err()
                }) {
                    return atom(arg);
                }
            } else if !items.iter().all(|item| {
                matches!(item, Expr::Const(MathConst::E | MathConst::Pi))
                    || as_rat(item).is_some_and(|v| v.is_positive())
            }) {
                return atom(arg);
            }
            let mut constant = Rat::zero();
            let mut coeffs = Coeffs::new();
            for item in items {
                let (value, map) = ln_expand(item, domain, depth + 1)?;
                constant = constant.checked_add(&value).ok()?;
                add_scaled(&mut coeffs, &map, &Rat::one())?;
            }
            Some((constant, coeffs))
        }
        _ => atom(arg),
    }
}

fn ln_expand_pow(
    arg: &Expr,
    base: &Expr,
    exponent: &Expr,
    domain: Option<&Domain>,
    depth: usize,
) -> Option<Pair> {
    if matches!(base, Expr::Const(MathConst::E)) {
        return as_rat(exponent).map(|value| (value, Coeffs::new()));
    }
    let power = as_rat(exponent)?;
    if !power.is_integer() {
        return atom(arg);
    }
    if power.is_zero() {
        let nonzero = domain.is_some_and(|d| nonzero_under(d, base))
            || as_rat(base).is_some_and(|v| !v.is_zero())
            || matches!(base, Expr::Const(MathConst::E | MathConst::Pi));
        return nonzero.then(|| (Rat::zero(), Coeffs::new()));
    }
    let even = power
        .numer()
        .checked_rem_euclid(&crate::num::Int::from_i64(2))
        .is_ok_and(|rem| rem.is_zero());
    let inner = if even && !nonnegative_under(domain, base) {
        ln_of_abs(base, domain, depth + 1)?
    } else {
        ln_expand(base, domain, depth + 1)?
    };
    scale(inner, &power)
}

/// Expands `ln(|arg|)`.
fn ln_of_abs(arg: &Expr, domain: Option<&Domain>, depth: usize) -> Option<Pair> {
    if depth > MAX_DEPTH {
        return None;
    }
    if matches!(arg, Expr::Int(value) if value.is_one()) {
        return Some((Rat::zero(), Coeffs::new()));
    }
    if matches!(arg, Expr::Const(MathConst::E)) {
        return Some((Rat::one(), Coeffs::new()));
    }
    match arg {
        Expr::Func(FuncKind::Abs, _) => ln_expand(arg, domain, depth + 1),
        Expr::Mul(items) => {
            let mut constant = Rat::zero();
            let mut coeffs = Coeffs::new();
            for item in items {
                let (value, map) = ln_of_abs(item, domain, depth + 1)?;
                constant = constant.checked_add(&value).ok()?;
                add_scaled(&mut coeffs, &map, &Rat::one())?;
            }
            Some((constant, coeffs))
        }
        Expr::Pow(base, exponent) => {
            let Some(power) = as_rat(exponent).filter(Rat::is_integer) else {
                return atom(&abs_expr(arg));
            };
            if power.is_zero() {
                let nonzero = domain.is_some_and(|d| nonzero_under(d, base))
                    || as_rat(base).is_some_and(|v| !v.is_zero())
                    || matches!(base.as_ref(), Expr::Const(MathConst::E | MathConst::Pi));
                return nonzero.then(|| (Rat::zero(), Coeffs::new()));
            }
            scale(ln_of_abs(base, domain, depth + 1)?, &power)
        }
        _ => atom(&abs_expr(arg)),
    }
}

fn atom(arg: &Expr) -> Option<Pair> {
    let mut coeffs = Coeffs::new();
    coeffs.insert(arg.clone(), Rat::one());
    Some((Rat::zero(), coeffs))
}

fn base_log_expand(arg: &Expr, base: &Expr, domain: Option<&Domain>, depth: usize) -> Option<Pair> {
    if depth > MAX_DEPTH || !as_rat(base).is_some_and(|b| b.is_positive() && !b.is_one()) {
        return None;
    }
    if matches!(arg, Expr::Int(value) if value.is_one()) {
        return Some((Rat::zero(), Coeffs::new()));
    }
    if arg == base {
        return Some((Rat::one(), Coeffs::new()));
    }
    match arg {
        Expr::Mul(items) if domain.is_some_and(|d| items.iter().all(|i| positive_under(d, i))) => {
            let mut constant = Rat::zero();
            let mut coeffs = Coeffs::new();
            for item in items {
                let (value, map) = base_log_expand(item, base, domain, depth + 1)?;
                constant = constant.checked_add(&value).ok()?;
                add_scaled(&mut coeffs, &map, &Rat::one())?;
            }
            Some((constant, coeffs))
        }
        Expr::Pow(inner, exp)
            if domain.is_some_and(|d| positive_under(d, inner))
                && as_rat(exp).is_some_and(|r| r.is_integer()) =>
        {
            let power = as_rat(exp)?;
            scale(base_log_expand(inner, base, domain, depth + 1)?, &power)
        }
        _ => {
            let mut coeffs = Coeffs::new();
            coeffs.insert(Expr::log(arg.clone(), base.clone()), Rat::one());
            Some((Rat::zero(), coeffs))
        }
    }
}

fn abs_expr(expr: &Expr) -> Expr {
    if matches!(expr, Expr::Func(FuncKind::Abs, _)) {
        expr.clone()
    } else {
        Expr::func(FuncKind::Abs, vec![expr.clone()])
    }
}

fn scale(pair: Pair, factor: &Rat) -> Option<Pair> {
    let (constant, map) = pair;
    let constant = constant.checked_mul(factor).ok()?;
    let mut coeffs = Coeffs::new();
    add_scaled(&mut coeffs, &map, factor)?;
    Some((constant, coeffs))
}

fn add_scaled(target: &mut Coeffs, source: &Coeffs, factor: &Rat) -> Option<()> {
    for (atom, coefficient) in source {
        let scaled = coefficient.checked_mul(factor).ok()?;
        let slot = target.entry(atom.clone()).or_insert_with(Rat::zero);
        *slot = slot.checked_add(&scaled).ok()?;
    }
    target.retain(|_, coefficient| !coefficient.is_zero());
    Some(())
}
