//! Radical-equation isolation, squaring and extraneous-root filtering.

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, Root, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};

use super::alg_eq::{self, difference, equation_parts};

/// Verified roots plus rejected extraneous candidates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RadicalSolution {
    /// Roots satisfying the original radical equation.
    pub(crate) kept: Vec<Root>,
    /// Candidates rejected by the original equation or its domain.
    pub(crate) discarded: Vec<Expr>,
}

/// One raise-both-sides rewrite, or a decision to skip it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Raise {
    /// The equation is already refuted without raising.
    Skip,
    /// Non-equivalent squaring that a later domain filter must close.
    Implication(Expr),
    /// Odd roots are injective, so the rewrite is an equivalence.
    Injective(Expr),
}

enum Form {
    SingleSqrt {
        radicand: Expr,
        other: Expr,
    },
    TwoSqrt {
        first: Expr,
        second: Expr,
        other: Expr,
    },
    Root {
        degree: i64,
        radicand: Expr,
        other: Expr,
    },
}

/// Collects every required radicand guard of the equation.
pub(crate) fn radical_guards(problem: &Expr, var: &SymbolId) -> Vec<Constraint> {
    let mut guards = Vec::new();
    if let Some((left, right)) = equation_parts(problem) {
        collect_guards(left, var, &mut guards);
        collect_guards(right, var, &mut guards);
    }
    guards
}

fn collect_guards(expr: &Expr, var: &SymbolId, guards: &mut Vec<Constraint>) {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) => {
            if let [radicand] = args.as_slice()
                && radicand.free_symbols().contains(var)
            {
                push_guard(guards, Constraint::non_negative(radicand.clone()));
            }
            for arg in args {
                collect_guards(arg, var, guards);
            }
        }
        Expr::Func(FuncKind::Root, args) => {
            if let [degree, radicand] = args.as_slice()
                && int_of(degree).is_none_or(|value| value % 2 == 0)
                && radicand.free_symbols().contains(var)
            {
                push_guard(guards, Constraint::non_negative(radicand.clone()));
            }
            for arg in args {
                collect_guards(arg, var, guards);
            }
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_guards(item, var, guards);
            }
        }
        Expr::Pow(base, _) => collect_guards(base, var, guards),
        _ => {}
    }
}

fn push_guard(guards: &mut Vec<Constraint>, guard: Constraint) {
    if !guards.contains(&guard) {
        guards.push(guard);
    }
}

/// Parses `sqrt(A) = B`, `sqrt(A) + sqrt(B) = C`, or `root(n, A) = B`.
fn parse(problem: &Expr) -> Option<Form> {
    let (left, right) = equation_parts(problem)?;
    parse_side(left, right).or_else(|| parse_side(right, left))
}

fn parse_side(left: &Expr, right: &Expr) -> Option<Form> {
    match left {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(Form::SingleSqrt {
            radicand: args[0].clone(),
            other: right.clone(),
        }),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => Some(Form::Root {
            degree: int_of(&args[0])?,
            radicand: args[1].clone(),
            other: right.clone(),
        }),
        Expr::Add(items) if items.len() == 2 => Some(Form::TwoSqrt {
            first: sqrt_argument(&items[0])?.clone(),
            second: sqrt_argument(&items[1])?.clone(),
            other: right.clone(),
        }),
        _ => None,
    }
}

fn int_of(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(value) => value.to_i64(),
        _ => None,
    }
}

fn sqrt_argument(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => args.first(),
        _ => None,
    }
}

/// Returns the polynomial whose roots are the candidates after raising.
fn target_polynomial(form: &Form) -> Result<Option<Expr>, Unsupported> {
    match form {
        Form::SingleSqrt { radicand, other } => Ok(Some(difference(
            radicand,
            &Expr::pow(other.clone(), Expr::int(2)),
        ))),
        Form::TwoSqrt {
            first,
            second,
            other,
        } => {
            let square = Expr::pow(other.clone(), Expr::int(2));
            let inner = Expr::add(vec![
                first.clone(),
                Expr::mul(vec![Expr::int(-1), second.clone()]),
                Expr::mul(vec![Expr::int(-1), square.clone()]),
            ]);
            let left = Expr::pow(inner, Expr::int(2));
            let right = Expr::mul(vec![Expr::int(4), second.clone(), square]);
            Ok(Some(difference(&left, &right)))
        }
        Form::Root {
            degree,
            radicand,
            other,
        } => {
            let degree =
                u32::try_from(*degree).map_err(|_| Unsupported::OutOfScope("nested_radicals"))?;
            let power = Expr::pow(other.clone(), Expr::int(i64::from(degree)));
            Ok(Some(difference(radicand, &power)))
        }
    }
}

/// Builds the raise-both-sides step for the classified radical equation.
///
/// # Errors
///
/// Returns `"nested_radicals"` for unsupported radical shapes.
pub(crate) fn raise_both_sides(problem: &Expr, _var: &SymbolId) -> Result<Raise, Unsupported> {
    let Some(form) = parse(problem) else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    if refuted_without_raising(&form)? {
        return Ok(Raise::Skip);
    }
    if let Form::Root {
        degree,
        radicand,
        other,
    } = &form
        && *degree % 2 != 0
    {
        if !(3..=8).contains(degree) {
            return Err(Unsupported::OutOfScope("nested_radicals"));
        }
        let power = canon(&Expr::pow(other.clone(), Expr::int(*degree)))?;
        return Ok(Raise::Injective(Expr::rel(
            RelOp::Eq,
            radicand.clone(),
            power,
        )));
    }
    let Some(target) = target_polynomial(&form)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    Ok(Raise::Implication(Expr::rel(
        RelOp::Eq,
        canon_expand(&target)?,
        Expr::int(0),
    )))
}

fn refuted_without_raising(form: &Form) -> Result<bool, Unsupported> {
    let other = match form {
        Form::SingleSqrt { other, .. } => other,
        Form::TwoSqrt { other, .. } => other,
        Form::Root { degree, other, .. } => {
            if *degree % 2 != 0 {
                return Ok(false);
            }
            other
        }
    };
    Ok(constant_sign(other)? == Some(Ordering::Less))
}

fn constant_sign(expr: &Expr) -> Result<Option<Ordering>, Unsupported> {
    let Some(value) = QuadSurd::try_from_expr(&canon(expr)?)? else {
        return Ok(None);
    };
    Ok(value.sign_real().ok())
}

/// Solves the raised polynomial and filters every candidate.
///
/// # Errors
///
/// Returns `"nested_radicals"` when a root is not exactly representable.
pub(crate) fn radical_solution(
    problem: &Expr,
    var: &SymbolId,
) -> Result<RadicalSolution, Unsupported> {
    let Some(form) = parse(problem) else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    let Some(target) = target_polynomial(&form)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    let Some(poly) = alg_eq::expression_unipoly(&target, var)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    if poly.is_zero() {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    }
    let extraction = alg_eq::real_roots(&poly)?;
    if extraction.unresolved_real {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    }
    let mut kept = Vec::new();
    let mut discarded = Vec::new();
    for (expr, multiplicity) in extraction.roots {
        if satisfies_form(&form, problem, var, &expr)? {
            kept.push(Root { expr, multiplicity });
        } else {
            discarded.push(expr);
        }
    }
    discarded.sort();
    discarded.dedup();
    Ok(RadicalSolution { kept, discarded })
}

fn satisfies_form(
    form: &Form,
    problem: &Expr,
    var: &SymbolId,
    root: &Expr,
) -> Result<bool, Unsupported> {
    if let Some(point) = QuadSurd::try_from_expr(root)? {
        return satisfies_surd(form, var, &point);
    }
    let Some((left, right)) = equation_parts(problem) else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    let Some(val) = alg_eq::value_at(&difference(left, right), var, root)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    if alg_eq::is_zero_value(&val) {
        return Ok(true);
    }
    if matches!(val, Expr::Int(_) | Expr::Rat(_)) {
        return Ok(false);
    }
    Err(Unsupported::OutOfScope("nested_radicals"))
}

fn eval_poly_surd(expr: &Expr, var: &SymbolId, point: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    let Some(poly) = alg_eq::expression_unipoly(expr, var)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    poly.eval_surd(point)
}

fn is_non_negative(value: &QuadSurd) -> Result<bool, Unsupported> {
    Ok(value.sign_real()? != Ordering::Less)
}

fn satisfies_surd(form: &Form, var: &SymbolId, point: &QuadSurd) -> Result<bool, Unsupported> {
    match form {
        Form::SingleSqrt { radicand, other } => {
            let rad = eval_poly_surd(radicand, var, point)?;
            let rhs = eval_poly_surd(other, var, point)?;
            if !is_non_negative(&rad)? || !is_non_negative(&rhs)? {
                return Ok(false);
            }
            Ok(rad == rhs.checked_pow(2)?)
        }
        Form::TwoSqrt {
            first,
            second,
            other,
        } => {
            let a = eval_poly_surd(first, var, point)?;
            let b = eval_poly_surd(second, var, point)?;
            let c = eval_poly_surd(other, var, point)?;
            if !is_non_negative(&a)? || !is_non_negative(&b)? || !is_non_negative(&c)? {
                return Ok(false);
            }
            let rem = c.checked_pow(2)?.checked_sub(&a)?.checked_sub(&b)?;
            if !is_non_negative(&rem)? {
                return Ok(false);
            }
            let four = QuadSurd::from_rat(&crate::num::Rat::from_i64(4));
            Ok(rem.checked_pow(2)? == four.checked_mul(&a)?.checked_mul(&b)?)
        }
        Form::Root {
            degree,
            radicand,
            other,
        } => {
            let deg =
                u32::try_from(*degree).map_err(|_| Unsupported::OutOfScope("nested_radicals"))?;
            let rad = eval_poly_surd(radicand, var, point)?;
            let rhs = eval_poly_surd(other, var, point)?;
            if deg.is_multiple_of(2) && (!is_non_negative(&rad)? || !is_non_negative(&rhs)?) {
                return Ok(false);
            }
            Ok(rad == rhs.checked_pow(deg)?)
        }
    }
}
