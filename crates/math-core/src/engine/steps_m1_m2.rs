//! Additive textbook rewrites for M1 arithmetic.
#![forbid(unsafe_code)]

use crate::ast::{Answer, CalcKind, CalcLine, Confidence, Expr, StepDetail, StepKind, Unsupported};
use crate::num::Rat;

pub(crate) use super::m1_mixed::{expand_mixed_step, has_mixed_zero_denominator};
use super::poly_extract::rat_expr;
use super::runner::flatten_assoc;
pub(crate) use super::steps_m1_arith::{ChainStep, arithmetic_final};
use super::steps_m1_arith::{answer_last, chain, eval_chain, gcd, integer_value, lcm, numeric};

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

fn single_fraction(expr: &Expr) -> Option<(Rat, i64)> {
    let Expr::Mul(factors) = expr else {
        return None;
    };
    let mut numer = Rat::one();
    let mut denom = None;
    for factor in factors {
        match factor {
            Expr::Pow(base, exponent) if exponent.as_ref() == &Expr::int(-1) => {
                let value = integer_value(base)?;
                if denom.is_some() {
                    return None;
                }
                denom = Some(value);
            }
            other => numer = numer.checked_mul(&numeric(other)?).ok()?,
        }
    }
    let denom = denom?;
    (denom != 0).then_some((numer, denom))
}

fn reduce_factor(numer: &Rat, denom: i64) -> Expr {
    let numerator = numer.numer().to_i64().unwrap_or(0);
    let value = gcd(numerator, denom);
    if value > 1 {
        Expr::int(value)
    } else {
        rat_expr(numer)
    }
}

fn reduce_single_fraction(expr: &Expr) -> Option<ChainStep> {
    let (numer, denom) = single_fraction(expr)?;
    let value = numer.checked_div(&Rat::from_i64(denom)).ok()?;
    let after = rat_expr(&value);
    if after == *expr {
        return None;
    }
    let line = CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain: vec![expr.clone(), after.clone()],
        confidence: Confidence::Proved,
    };
    let mut step = chain("reduce_fraction", after, vec![reduce_factor(&numer, denom)]);
    step.detail = Some(StepDetail::Calculations(vec![line]));
    step.kind = StepKind::Conclusion;
    step.answer = Some(Answer::Expr(step.after.clone()));
    Some(step)
}

pub(crate) fn arithmetic_chain(problem: &Expr) -> Result<Vec<ChainStep>, Unsupported> {
    if has_mixed_zero_denominator(problem) {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    if let Some(step) = expand_mixed_step(problem) {
        let converted = step.after.clone();
        let mut steps = vec![step];
        steps.extend(arithmetic_chain(&converted)?);
        return Ok(steps);
    }
    if matches!(problem, Expr::Rel(_, _, _) | Expr::System(_)) {
        return Ok(Vec::new());
    }
    if let Some(step) = super::m1_number_theory::percent_step(problem) {
        let rewritten = step.after.clone();
        let mut steps = vec![step];
        steps.extend(arithmetic_chain(&rewritten)?);
        return Ok(steps);
    }
    if let Some(steps) = super::m1_number_theory::number_theory_chain(problem) {
        return Ok(steps);
    }
    if let Some(steps) = super::m2_radicals::radical_chain(problem) {
        return Ok(steps);
    }
    let flat = flatten_assoc(problem);
    let steps = match &flat {
        Expr::Add(terms) if terms.len() >= 2 => add_chain(terms)?,
        Expr::Mul(factors) if factors.len() >= 2 => {
            if let Some(step) = reduce_single_fraction(&flat) {
                return Ok(vec![step]);
            }
            mul_chain(factors)?
        }
        _ => Vec::new(),
    };
    if steps.is_empty() && problem.free_symbols().is_empty() {
        return eval_chain(&flat);
    }
    Ok(steps)
}

fn add_chain(terms: &[Expr]) -> Result<Vec<ChainStep>, Unsupported> {
    let Some(parts) = terms.iter().map(split_fraction).collect::<Option<Vec<_>>>() else {
        return Ok(Vec::new());
    };
    let Some(denoms) = parts
        .iter()
        .map(|part| integer_value(&part.denom))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(Vec::new());
    };
    let common = denoms.iter().fold(1, |acc, value| lcm(acc, *value));
    if common == 1 {
        return Ok(Vec::new());
    }
    let Some(scaled) = scaled_numerators(&parts, &denoms, common) else {
        return Ok(Vec::new());
    };
    let mut steps = Vec::new();
    if denoms.iter().any(|denom| *denom != common) {
        let terms = scaled
            .iter()
            .map(|numer| fraction(rat_expr(numer), Expr::int(common)))
            .collect::<Vec<_>>();
        steps.push(chain(
            "kernel_combine_fractions",
            Expr::add(terms),
            vec![Expr::int(common)],
        ));
    }
    finish_add(&mut steps, &scaled, common)?;
    Ok(steps)
}

fn scaled_numerators(parts: &[Fraction], denoms: &[i64], common: i64) -> Option<Vec<Rat>> {
    parts
        .iter()
        .zip(denoms)
        .map(|(part, denom)| {
            let numer = numeric(&part.numer)?;
            numer.checked_mul(&Rat::from_i64(common / denom)).ok()
        })
        .collect()
}

fn finish_add(steps: &mut Vec<ChainStep>, scaled: &[Rat], common: i64) -> Result<(), Unsupported> {
    let mut sum = Rat::zero();
    for value in scaled {
        let Ok(next) = sum.checked_add(value) else {
            return Ok(());
        };
        sum = next;
    }
    let combined = fraction(
        Expr::add(scaled.iter().map(rat_expr).collect()),
        Expr::int(common),
    );
    steps.push(chain("kernel_combine_fractions", combined, Vec::new()));
    let evaluated = fraction(rat_expr(&sum), Expr::int(common));
    if steps.last().map(|step| &step.after) != Some(&evaluated) {
        steps.push(chain(
            "kernel_eval_exact_arith",
            evaluated.clone(),
            Vec::new(),
        ));
    }
    let Ok(value) = sum.checked_div(&Rat::from_i64(common)) else {
        return Ok(());
    };
    let reduced = rat_expr(&value);
    if steps.last().map(|step| &step.after) != Some(&reduced) {
        steps.push(chain("kernel_reduce_fractions", reduced, Vec::new()));
    }
    answer_last(steps);
    Ok(())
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
    let (Some(numer), Some(denom)) = (
        parts
            .iter()
            .map(|part| numeric(&part.numer))
            .collect::<Option<Vec<_>>>()
            .and_then(|values| {
                values
                    .into_iter()
                    .try_fold(Rat::one(), |total, value| total.checked_mul(&value).ok())
            }),
        parts
            .iter()
            .map(|part| integer_value(&part.denom))
            .collect::<Option<Vec<_>>>()
            .and_then(|values| values.into_iter().try_fold(1i64, i64::checked_mul)),
    ) else {
        return Ok(Vec::new());
    };
    let combined = fraction(
        product(parts.iter().map(|part| part.numer.clone()).collect()),
        product(parts.iter().map(|part| part.denom.clone()).collect()),
    );
    let evaluated = fraction(rat_expr(&numer), rat_expr(&Rat::from_i64(denom)));
    let original = Expr::mul(factors.to_vec());
    let mut steps = Vec::new();
    if crate::display_ast::expr_to_display(&original)
        != crate::display_ast::expr_to_display(&combined)
    {
        steps.push(chain("kernel_reduce_fractions", combined, Vec::new()));
    }
    if steps.last().map(|step| &step.after) != Some(&evaluated) && evaluated != original {
        steps.push(chain(
            "kernel_eval_exact_arith",
            evaluated.clone(),
            Vec::new(),
        ));
    }
    let Ok(value) = numer.checked_div(&Rat::from_i64(denom)) else {
        return Ok(steps);
    };
    let reduced = rat_expr(&value);
    if steps.last().map(|step| &step.after) != Some(&reduced) {
        steps.push(chain("kernel_reduce_fractions", reduced, Vec::new()));
    }
    answer_last(&mut steps);
    Ok(steps)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    fn fraction_expr(numer: i64, denom: i64) -> Expr {
        Expr::mul(vec![
            Expr::int(numer),
            Expr::pow(Expr::int(denom), Expr::int(-1)),
        ])
    }
    #[test]
    fn single_fraction_detects_nested_mul_and_signs() {
        let flat = Expr::mul(vec![
            Expr::int(-1),
            Expr::int(6),
            Expr::pow(Expr::int(8), Expr::int(-1)),
        ]);
        assert_eq!(single_fraction(&flat), Some((Rat::from_i64(-6), 8)));
        for (numer, denom, expected) in [
            (6, 8, Expr::rat(3, 4)),
            (-6, 8, Expr::rat(-3, 4)),
            (6, -8, Expr::rat(-3, 4)),
            (-6, -8, Expr::rat(3, 4)),
        ] {
            let step = reduce_single_fraction(&fraction_expr(numer, denom)).unwrap();
            assert_eq!((step.rule, step.after), ("reduce_fraction", expected));
        }
    }
    #[test]
    fn add_chain_uses_the_least_common_multiple() {
        let steps = add_chain(&[Expr::rat(2, 3), Expr::rat(5, 6)]).unwrap();
        assert_eq!(
            steps.first().unwrap().after,
            Expr::add(vec![
                fraction(Expr::int(4), Expr::int(6)),
                fraction(Expr::int(5), Expr::int(6)),
            ])
        );
        assert_eq!(steps.last().unwrap().after, Expr::rat(3, 2));
    }
}
