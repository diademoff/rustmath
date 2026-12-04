//! The closed M1 and M2 predicate vocabulary used by rule `require` sections.

use core::cmp::Ordering;

use serde::Deserialize;

use crate::ast::{Constraint, Domain, Expr, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, NumError, Rat};
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::MAX_POLY_DEGREE;

use super::RuleError;
use super::matcher::Bindings;
use super::schema::PredicateCall;

/// The eleven predicates available to M1 rules.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[serde(rename_all = "snake_case")]
#[non_exhaustive]
pub enum PredicateKind {
    /// Expression is an exact integer.
    IsInteger,
    /// Expression is an exact integer or rational.
    IsRational,
    /// Expression contains no variables.
    IsConstant,
    /// Expression canonicalizes to zero.
    IsZero,
    /// Expression is provably nonzero under the active domain.
    IsNonzero,
    /// The variable does not occur in the expression.
    IsFreeOf,
    /// The variable occurs at least once.
    ContainsVar,
    /// Both integers have `gcd(|a|, |b|) > 1`.
    GcdGtOne,
    /// Non-negative number with an exact rational square root.
    IsPerfectSquare,
    /// Polynomial degree in the variable equals the literal.
    DegreeEq,
    /// The quadratic discriminant is a non-negative rational square.
    HasRationalRoots,
    IsPositive,
    IsNegative,
    IsRationalExpr,
    IsEvenInt,
    IsOddInt,
}

impl PredicateKind {
    /// Returns true when `arity` arguments are accepted.
    #[must_use]
    pub fn accepts_arity(self, arity: usize) -> bool {
        match self {
            Self::IsFreeOf | Self::ContainsVar | Self::GcdGtOne | Self::IsRationalExpr => {
                arity == 2
            }
            Self::DegreeEq | Self::HasRationalRoots => arity == 3,
            Self::IsInteger
            | Self::IsRational
            | Self::IsConstant
            | Self::IsZero
            | Self::IsNonzero
            | Self::IsPerfectSquare
            | Self::IsPositive
            | Self::IsNegative
            | Self::IsEvenInt
            | Self::IsOddInt => arity == 1,
        }
    }
}

/// Evaluates one predicate call; errors cover arity, bindings and polynomial shape.
pub fn eval_predicate(
    call: &PredicateCall,
    env: &Bindings,
    domain: &Domain,
) -> Result<bool, RuleError> {
    if !call.pred.accepts_arity(call.args.len()) {
        return Err(invalid(call, format!("wrong arity {}", call.args.len())));
    }
    let args: Vec<Expr> = call
        .args
        .iter()
        .map(|text| resolve_arg(text, env))
        .collect::<Result<_, _>>()?;
    let args = args.as_slice();
    match call.pred {
        PredicateKind::IsInteger => Ok(matches!(args[0], Expr::Int(_))),
        PredicateKind::IsRational => Ok(matches!(args[0], Expr::Int(_) | Expr::Rat(_))),
        PredicateKind::IsConstant => Ok(!contains_unknown(&args[0])),
        PredicateKind::IsZero => Ok(is_zero(&args[0])?),
        PredicateKind::IsNonzero => provably_nonzero(&args[0], domain),
        PredicateKind::IsFreeOf => is_free_of(&args[0], &args[1], call),
        PredicateKind::ContainsVar => contains_var(&args[0], &args[1], call),
        PredicateKind::GcdGtOne => Ok(gcd_gt_one(&args[0], &args[1])),
        PredicateKind::IsPerfectSquare => is_perfect_square(&args[0], call),
        PredicateKind::DegreeEq => degree_eq(&args[0], &args[1], &args[2], call),
        PredicateKind::HasRationalRoots => has_rational_roots(&args[0], &args[1], &args[2], call),
        PredicateKind::IsPositive => sign_holds(&args[0], domain, Ordering::Greater),
        PredicateKind::IsNegative => sign_holds(&args[0], domain, Ordering::Less),
        PredicateKind::IsRationalExpr => is_rational_expr(&args[0], &args[1], call),
        PredicateKind::IsEvenInt => Ok(int_parity(&args[0], true)),
        PredicateKind::IsOddInt => Ok(int_parity(&args[0], false)),
    }
}

/// Evaluates a `require` list; every predicate must hold.
///
/// # Errors
///
/// Propagates evaluation failures from [`eval_predicate`].
pub fn eval_require(
    calls: &[PredicateCall],
    env: &Bindings,
    domain: &Domain,
) -> Result<bool, RuleError> {
    for call in calls {
        if !eval_predicate(call, env, domain)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn invalid(call: &PredicateCall, detail: impl Into<String>) -> RuleError {
    RuleError::InvalidPredicate {
        rule: String::new(),
        pred: call.pred,
        detail: detail.into(),
    }
}
fn canon_error(error: Unsupported) -> RuleError {
    RuleError::Canon(format!("{error:?}"))
}
fn num_error(call: &PredicateCall, error: NumError) -> RuleError {
    invalid(call, format!("numeric error: {error}"))
}

fn resolve_arg(text: &str, env: &Bindings) -> Result<Expr, RuleError> {
    if text.starts_with('$') {
        return env
            .get(text)
            .cloned()
            .ok_or_else(|| RuleError::UnboundMetavar {
                rule: String::new(),
                name: text.to_string(),
            });
    }
    if let Ok(value) = Int::parse_decimal(text) {
        return Ok(Expr::Int(value));
    }
    Ok(Expr::sym(text))
}

fn contains_unknown(expr: &Expr) -> bool {
    match expr {
        Expr::Symbol(_) | Expr::Opaque(_) => true,
        Expr::Pow(base, exponent) => contains_unknown(base) || contains_unknown(exponent),
        Expr::Mul(items) | Expr::Add(items) | Expr::Func(_, items) | Expr::System(items) => {
            items.iter().any(contains_unknown)
        }
        Expr::Rel(_, left, right) => contains_unknown(left) || contains_unknown(right),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) => false,
    }
}

fn contains_symbol(expr: &Expr, name: &SymbolId) -> bool {
    match expr {
        Expr::Symbol(found) => found == name,
        Expr::Pow(base, exponent) => contains_symbol(base, name) || contains_symbol(exponent, name),
        Expr::Mul(items) | Expr::Add(items) | Expr::Func(_, items) | Expr::System(items) => {
            items.iter().any(|item| contains_symbol(item, name))
        }
        Expr::Rel(_, left, right) => contains_symbol(left, name) || contains_symbol(right, name),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Opaque(_) => false,
    }
}

fn symbol_arg(expr: &Expr, call: &PredicateCall) -> Result<SymbolId, RuleError> {
    match expr {
        Expr::Symbol(name) => Ok(name.clone()),
        _ => Err(invalid(call, "expected a variable symbol")),
    }
}

fn is_zero(expr: &Expr) -> Result<bool, RuleError> {
    let canonical = canon(expr).map_err(canon_error)?;
    Ok(matches!(canonical, Expr::Int(value) if value.is_zero()))
}

fn provably_nonzero(expr: &Expr, domain: &Domain) -> Result<bool, RuleError> {
    let canonical = canon(expr).map_err(canon_error)?;
    match &canonical {
        Expr::Int(value) => return Ok(!value.is_zero()),
        Expr::Rat(value) => return Ok(!value.is_zero()),
        _ => {}
    }
    Ok(domain
        .constraints
        .iter()
        .any(|constraint| match constraint {
            Constraint::NonZero(target)
            | Constraint::Positive(target)
            | Constraint::Negative(target) => target == expr || target == &canonical,
            Constraint::NonNegative(_) | Constraint::Zero(_) => false,
        }))
}

fn is_free_of(expr: &Expr, var: &Expr, call: &PredicateCall) -> Result<bool, RuleError> {
    let name = symbol_arg(var, call)?;
    Ok(!contains_symbol(expr, &name))
}

fn contains_var(expr: &Expr, var: &Expr, call: &PredicateCall) -> Result<bool, RuleError> {
    let name = symbol_arg(var, call)?;
    Ok(contains_symbol(expr, &name))
}

fn gcd_gt_one(left: &Expr, right: &Expr) -> bool {
    match (left, right) {
        (Expr::Int(left), Expr::Int(right)) => left.gcd(right).abs() > Int::one(),
        _ => false,
    }
}

fn is_perfect_square(expr: &Expr, call: &PredicateCall) -> Result<bool, RuleError> {
    let Some(value) = as_rat(expr) else {
        return Ok(false);
    };
    if value.is_negative() {
        return Ok(false);
    }
    value
        .checked_exact_sqrt()
        .map(|root| root.is_some())
        .map_err(|error| num_error(call, error))
}

fn degree(expr: &Expr, var: &SymbolId) -> Option<u8> {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) => Some(0),
        Expr::Symbol(name) => Some(u8::from(name == var)),
        Expr::Add(items) => items
            .iter()
            .map(|item| degree(item, var))
            .try_fold(0, |best, item| item.map(|value| best.max(value))),
        Expr::Mul(items) => items.iter().try_fold(0u8, |total, item| {
            let value = degree(item, var)?;
            total.checked_add(value)
        }),
        Expr::Pow(base, exponent) => {
            if !contains_symbol(base, var) && !contains_symbol(exponent, var) {
                return Some(0);
            }
            let Expr::Int(power) = exponent.as_ref() else {
                return None;
            };
            let power = u8::try_from(power.to_i64()?).ok()?;
            degree(base, var)?.checked_mul(power)
        }
        Expr::Func(_, args) => {
            if args.iter().any(|arg| contains_symbol(arg, var)) {
                None
            } else {
                Some(0)
            }
        }
        Expr::Rel(_, _, _) | Expr::System(_) | Expr::Opaque(_) => None,
    }
}

fn degree_eq(
    expr: &Expr,
    var: &Expr,
    literal: &Expr,
    call: &PredicateCall,
) -> Result<bool, RuleError> {
    let name = symbol_arg(var, call)?;
    let expected = match literal {
        Expr::Int(value) => value
            .to_i64()
            .and_then(|value| u8::try_from(value).ok())
            .ok_or_else(|| invalid(call, "degree literal must fit in u8"))?,
        _ => return Err(invalid(call, "degree literal must be an integer")),
    };
    Ok(degree(expr, &name) == Some(expected))
}

fn has_rational_roots(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    call: &PredicateCall,
) -> Result<bool, RuleError> {
    let (Some(a), Some(b), Some(c)) = (as_rat(a), as_rat(b), as_rat(c)) else {
        return Ok(false);
    };
    let four = Rat::from_i64(4);
    let discriminant = b
        .checked_mul(&b)
        .and_then(|value| {
            a.checked_mul(&c)
                .and_then(|ac| ac.checked_mul(&four))
                .and_then(|scaled| value.checked_sub(&scaled))
        })
        .map_err(|error| num_error(call, error))?;
    if discriminant.is_negative() {
        return Ok(false);
    }
    discriminant
        .checked_exact_sqrt()
        .map(|root| root.is_some())
        .map_err(|error| num_error(call, error))
}

fn sign_holds(expr: &Expr, domain: &Domain, want: Ordering) -> Result<bool, RuleError> {
    if let Some(surd) = QuadSurd::try_from_expr(expr).map_err(canon_error)?
        && surd.sign_real().map_err(canon_error)? == want
    {
        return Ok(true);
    }
    let canonical = canon(expr).map_err(canon_error)?;
    Ok(domain.constraints.iter().any(|c| {
        matches!(
            (want, c),
            (Ordering::Greater, Constraint::Positive(t))
            | (Ordering::Less, Constraint::Negative(t)) if t == expr || t == &canonical
        )
    }))
}

fn is_rational_expr(expr: &Expr, var: &Expr, call: &PredicateCall) -> Result<bool, RuleError> {
    let name = symbol_arg(var, call)?;
    let Some(form) = extract_rational(expr, &name).map_err(canon_error)? else {
        return Ok(false);
    };
    let bounded = |degree: Option<usize>| degree.is_none_or(|d| d <= MAX_POLY_DEGREE);
    Ok(form.denom.degree().is_some_and(|d| d >= 1)
        && bounded(form.denom.degree())
        && bounded(form.numer.degree()))
}

fn int_parity(expr: &Expr, even: bool) -> bool {
    matches!(expr, Expr::Int(value)
        if value.checked_rem_euclid(&Int::from_i64(2)).is_ok_and(|r| r.is_zero() == even))
}
