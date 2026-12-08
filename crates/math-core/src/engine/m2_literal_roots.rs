//! Literal-formula roots and discriminant branches.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, Condition, Expr, FuncKind, Guard, MathConst, Obligation, Root, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::parametric_helpers::Branch;
use super::poly_extract::num_error;

pub(super) fn definitely_nonzero(
    poly: &MultiPoly,
    constants: &BTreeMap<SymbolId, MathConst>,
) -> bool {
    if let Some(value) = poly.as_constant() {
        return !value.is_zero();
    }
    let mut sign = None;
    for (monomial, coefficient) in poly.terms() {
        if !monomial.keys().all(|var| constants.contains_key(var)) {
            return false;
        }
        let current = coefficient.is_positive();
        if coefficient.is_zero() || sign.is_some_and(|previous| previous != current) {
            return false;
        }
        sign = Some(current);
    }
    sign.is_some()
}

pub(super) fn linear_branches(a: &MultiPoly, b: &MultiPoly) -> Result<Vec<Branch>, Unsupported> {
    let root = ratio(&b.checked_neg()?, a)?;
    Ok(vec![Branch {
        condition: Condition::empty(),
        answer: root_set(vec![(root, 1)]),
        obligation: Obligation::RootIsolation { degree: 1 },
    }])
}

pub(super) fn quadratic_branches(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
) -> Result<Vec<Branch>, Unsupported> {
    let square = b.checked_mul(b)?;
    let four = MultiPoly::constant(Rat::from_i64(4));
    let discriminant = square.checked_sub(&four.checked_mul(&a.checked_mul(c)?)?)?;
    if let Some(value) = discriminant.as_constant() {
        let branch = if value.is_negative() {
            Branch {
                condition: Condition::empty(),
                answer: Answer::NoSolution {
                    base_set: crate::ast::BaseSet::Real,
                },
                obligation: Obligation::NoSolutionProof,
            }
        } else if value.is_zero() {
            Branch {
                condition: Condition::empty(),
                answer: double_root(a, b)?,
                obligation: Obligation::RootIsolation { degree: 2 },
            }
        } else {
            Branch {
                condition: Condition::empty(),
                answer: two_roots(a, b, &discriminant)?,
                obligation: Obligation::RootIsolation { degree: 2 },
            }
        };
        return Ok(vec![branch]);
    }
    let disc = discriminant.to_expr();
    Ok(vec![
        Branch {
            condition: Condition::from_guards([Guard::negative(disc.clone())]),
            answer: Answer::NoSolution {
                base_set: crate::ast::BaseSet::Real,
            },
            obligation: Obligation::NoSolutionProof,
        },
        Branch {
            condition: Condition::from_guards([Guard::zero(disc.clone())]),
            answer: double_root(a, b)?,
            obligation: Obligation::RootIsolation { degree: 2 },
        },
        Branch {
            condition: Condition::from_guards([Guard::positive(disc)]),
            answer: two_roots(a, b, &discriminant)?,
            obligation: Obligation::RootIsolation { degree: 2 },
        },
    ])
}

fn double_root(a: &MultiPoly, b: &MultiPoly) -> Result<Answer, Unsupported> {
    let denominator = a.checked_scale(&Rat::from_i64(2))?;
    let root = ratio(&b.checked_neg()?, &denominator)?;
    Ok(root_set(vec![(root, 2)]))
}

fn two_roots(
    a: &MultiPoly,
    b: &MultiPoly,
    discriminant: &MultiPoly,
) -> Result<Answer, Unsupported> {
    let denominator = a.checked_scale(&Rat::from_i64(2))?;
    let minus_b = b.checked_neg()?.to_expr();
    let root = Expr::func(FuncKind::Sqrt, vec![discriminant.to_expr()]);
    let plus = divide_expr(
        &Expr::add(vec![minus_b.clone(), root.clone()]),
        &denominator,
    )?;
    let minus = divide_expr(
        &Expr::add(vec![minus_b, Expr::mul(vec![Expr::int(-1), root])]),
        &denominator,
    )?;
    let mut roots = vec![(plus, 1), (minus, 1)];
    roots.sort_by(|left, right| left.0.cmp(&right.0));
    Ok(root_set(roots))
}

fn divide_expr(numerator: &Expr, denominator: &MultiPoly) -> Result<Expr, Unsupported> {
    if let Some(value) = denominator.as_constant() {
        let inverse = Rat::one().checked_div(value).map_err(num_error)?;
        return canon(&Expr::mul(vec![
            numerator.clone(),
            super::poly_extract::rat_expr(&inverse),
        ]));
    }
    canon(&Expr::mul(vec![
        numerator.clone(),
        Expr::pow(denominator.to_expr(), Expr::int(-1)),
    ]))
}

fn ratio(numerator: &MultiPoly, denominator: &MultiPoly) -> Result<Expr, Unsupported> {
    if let Some(quotient) = numerator.exact_div_by(denominator)? {
        return Ok(quotient.to_expr());
    }
    if let Some(value) = denominator.as_constant() {
        let inverse = Rat::one().checked_div(value).map_err(num_error)?;
        return Ok(numerator.checked_scale(&inverse)?.to_expr());
    }
    canon(&Expr::mul(vec![
        numerator.to_expr(),
        Expr::pow(denominator.to_expr(), Expr::int(-1)),
    ]))
}

fn root_set(roots: Vec<(Expr, u8)>) -> Answer {
    Answer::RootSet {
        roots: roots
            .into_iter()
            .map(|(expr, multiplicity)| Root { expr, multiplicity })
            .collect(),
        completeness: crate::ast::Completeness::Complete,
    }
}
