//! Additive textbook rewrites for M1 arithmetic and quadratic methods.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, Obligation, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::kernels::{KernelOutcome, outcome};
use super::plan;
use super::poly_extract::{self, rat_expr};

pub(crate) struct ChainStep {
    pub(crate) rule: &'static str,
    pub(crate) after: Expr,
    pub(crate) obligation: Obligation,
    pub(crate) args: Vec<Expr>,
}

fn chain(rule: &'static str, after: Expr, args: Vec<Expr>) -> ChainStep {
    ChainStep {
        rule,
        after,
        obligation: Obligation::ExprIdentity,
        args,
    }
}

struct Fraction {
    numer: Expr,
    denom: Expr,
}

fn split_fraction(expr: &Expr) -> Option<Fraction> {
    match expr {
        Expr::Int(_) | Expr::Symbol(_) => Some(Fraction {
            numer: expr.clone(),
            denom: Expr::int(1),
        }),
        Expr::Rat(value) => Some(Fraction {
            numer: Expr::int(value.numer().to_i64()?),
            denom: Expr::int(value.denom().to_i64()?),
        }),
        Expr::Pow(base, exponent) if exponent.as_ref() == &Expr::int(-1) => {
            if let Expr::Rat(value) = base.as_ref() {
                Some(Fraction {
                    numer: Expr::int(value.denom().to_i64()?),
                    denom: Expr::int(value.numer().to_i64()?),
                })
            } else {
                Some(Fraction {
                    numer: Expr::int(1),
                    denom: base.as_ref().clone(),
                })
            }
        }
        Expr::Mul(factors) => {
            let mut numer = Vec::new();
            let mut denom = Vec::new();
            for factor in factors {
                let part = split_fraction(factor)?;
                numer.push(part.numer);
                if part.denom != Expr::int(1) {
                    denom.push(part.denom);
                }
            }
            Some(Fraction {
                numer: product(numer),
                denom: product(denom),
            })
        }
        _ => Some(Fraction {
            numer: expr.clone(),
            denom: Expr::int(1),
        }),
    }
}

fn product(mut factors: Vec<Expr>) -> Expr {
    match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    }
}

fn fraction(numer: Expr, denom: Expr) -> Expr {
    if denom == Expr::int(1) {
        numer
    } else {
        Expr::mul(vec![numer, Expr::pow(denom, Expr::int(-1))])
    }
}

fn evaluated(expr: &Expr) -> Result<Expr, Unsupported> {
    let Some(part) = split_fraction(expr) else {
        return Ok(expr.clone());
    };
    let numer = canon(&part.numer)?;
    let denom = canon(&part.denom)?;
    Ok(fraction(numer, denom))
}

fn numerator_term(parts: &[Fraction], index: usize) -> Expr {
    let mut factors = vec![parts[index].numer.clone()];
    for (position, part) in parts.iter().enumerate() {
        if position != index {
            factors.push(part.denom.clone());
        }
    }
    product(factors)
}

pub(crate) fn arithmetic_chain(problem: &Expr) -> Result<Vec<ChainStep>, Unsupported> {
    if matches!(problem, Expr::Rel(_, _, _) | Expr::System(_)) {
        return Ok(Vec::new());
    }
    match problem {
        Expr::Add(terms) if terms.len() >= 2 => add_chain(terms),
        Expr::Mul(factors) if factors.len() >= 2 => mul_chain(factors),
        _ => Ok(Vec::new()),
    }
}

fn add_chain(terms: &[Expr]) -> Result<Vec<ChainStep>, Unsupported> {
    let Some(parts) = terms.iter().map(split_fraction).collect::<Option<Vec<_>>>() else {
        return Ok(Vec::new());
    };
    let common = product(parts.iter().map(|part| part.denom.clone()).collect());
    if common == Expr::int(1) {
        return Ok(Vec::new());
    }
    let numerators = parts
        .iter()
        .enumerate()
        .map(|(index, _)| numerator_term(&parts, index))
        .collect::<Vec<_>>();
    let combined = fraction(Expr::add(numerators), common.clone());
    let reduced = evaluated(&combined)?;
    let mut steps = vec![chain("kernel_combine_fractions", combined, vec![common])];
    if reduced != steps[0].after {
        steps.push(chain("kernel_eval_exact_arith", reduced, Vec::new()));
    }
    Ok(steps)
}

fn mul_chain(factors: &[Expr]) -> Result<Vec<ChainStep>, Unsupported> {
    let Some(parts) = factors
        .iter()
        .map(split_fraction)
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(Vec::new());
    };
    if parts.iter().all(|part| part.denom == Expr::int(1)) {
        return Ok(Vec::new());
    }
    let numer = product(parts.iter().map(|part| part.numer.clone()).collect());
    let denom = product(parts.iter().map(|part| part.denom.clone()).collect());
    let combined = fraction(numer, denom);
    let reduced = evaluated(&combined)?;
    let mut steps = vec![chain("kernel_reduce_fractions", combined, Vec::new())];
    if reduced != steps[0].after {
        steps.push(chain("kernel_eval_exact_arith", reduced, Vec::new()));
    }
    Ok(steps)
}

pub(crate) fn identify_coeffs(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    let after = Expr::rel(
        RelOp::Eq,
        standard_form_terms(var, &a, &b, &c),
        Expr::int(0),
    );
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::EqAddSub,
        None,
        vec![rat_expr(&a), rat_expr(&b), rat_expr(&c)],
    )))
}

fn standard_form_terms(var: &SymbolId, a: &Rat, b: &Rat, c: &Rat) -> Expr {
    let square = if a.is_one() {
        Expr::pow(Expr::Symbol(var.clone()), Expr::int(2))
    } else {
        Expr::mul(vec![
            rat_expr(a),
            Expr::pow(Expr::Symbol(var.clone()), Expr::int(2)),
        ])
    };
    let linear = if b.is_one() {
        Expr::Symbol(var.clone())
    } else {
        Expr::mul(vec![rat_expr(b), Expr::Symbol(var.clone())])
    };
    Expr::add(vec![square, linear, rat_expr(c)])
}

pub(crate) fn discriminant_step(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    let discriminant = plan::discriminant(&a, &b, &c)?;
    let left = Expr::add(vec![
        Expr::mul(vec![
            rat_expr(&a),
            Expr::pow(Expr::Symbol(var.clone()), Expr::int(2)),
        ]),
        Expr::mul(vec![rat_expr(&b), Expr::Symbol(var.clone())]),
    ]);
    let after = Expr::rel(RelOp::Eq, left, rat_expr(&c.neg_val()));
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::EqAddSub,
        None,
        vec![
            rat_expr(&a),
            rat_expr(&b),
            rat_expr(&c),
            rat_expr(&discriminant),
        ],
    )))
}

pub(crate) fn formula_step(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    let discriminant = plan::discriminant(&a, &b, &c)?;
    if discriminant.is_negative() {
        return Ok(None);
    }
    let roots = plan::quadratic_roots(&a, &b, &discriminant)?;
    let after = Expr::rel(RelOp::Eq, plan::surd_product(var, &a, &roots), Expr::int(0));
    if after == *current {
        return Ok(None);
    }
    let mut args = vec![rat_expr(&discriminant)];
    args.push(Expr::func(FuncKind::Sqrt, vec![rat_expr(&discriminant)]));
    for (root, _) in &roots {
        args.push(root.to_expr());
    }
    Ok(Some(outcome(after, Obligation::EqAddSub, None, args)))
}

pub(crate) fn simplify_radicals(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    if a.is_one() || a.is_zero() {
        return Ok(None);
    }
    let discriminant = plan::discriminant(&a, &b, &c)?;
    if discriminant.is_negative() {
        return Ok(None);
    }
    let roots = plan::quadratic_roots(&a, &b, &discriminant)?;
    let after = Expr::rel(
        RelOp::Eq,
        plan::surd_product(var, &Rat::one(), &roots),
        Expr::int(0),
    );
    if after == *current {
        return Ok(None);
    }
    let factor = Rat::one()
        .checked_div(&a)
        .map_err(poly_extract::num_error)?;
    Ok(Some(outcome(
        after,
        Obligation::EqScale {
            factor: rat_expr(&factor),
        },
        None,
        roots.iter().map(|(root, _)| root.to_expr()).collect(),
    )))
}
