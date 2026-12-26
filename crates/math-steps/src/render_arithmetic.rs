//! Short arithmetic bridges for closed forms in verified steps.

use crate::render_spans::render_confidence;
use crate::{CalcLineCard, Locale, StepDetailCard};
use math_core::display_ast::expr_to_display;
use math_core::poly::UniPoly;
use math_core::{
    Answer, Expr, FuncKind, LimitDir, RelOp, SeriesTestKind, Step, StepKind, StepReport, canon,
};

pub(super) fn calculations(
    steps: &[Step],
    step: &Step,
    answer: Option<&Answer>,
    locale: Locale,
    report: Option<&StepReport>,
) -> Option<StepDetailCard> {
    if step.detail.is_some() {
        return None;
    }
    let rows = match (step.rule.as_str(), &steps.first()?.before) {
        ("comb_cancel_factors", Expr::Func(FuncKind::Choose, args)) => choose(args, &step.after)?,
        ("sum_finite_eval", _) => finite(&step.before, &step.after)?,
        ("series_convergence_test", input) => geometric(input, answer?)?,
        _ if steps.len() == 1
            && report.is_some_and(|r| {
                r.rule == step.rule && r.effective_confidence() == Some(step.confidence)
            })
            && (step.kind == StepKind::Conclusion
                || matches!(
                    step.rule.as_str(),
                    "kernel_eval_exact_arith" | "opt_extremum_cert"
                ))
            && step.substeps.is_empty() =>
        {
            let answer = answer?;
            crate::render_school_parameters::rows(step)
                .or_else(|| crate::render_school_inequalities::rows(step, answer))
                .or_else(|| crate::render_school_trig::rows(step, answer))
                .or_else(|| crate::render_school_exact::rows(step, answer))?
        }
        _ => return None,
    };
    let lines = rows
        .into_iter()
        .filter_map(|expressions| {
            let mut chain: Vec<_> = expressions.iter().map(expr_to_display).collect();
            chain.dedup();
            if chain.len() < 2 && !matches!(expressions.first(), Some(Expr::Rel(..))) {
                return None;
            }
            Some(CalcLineCard {
                lhs: None,
                indeterminate: None,
                indeterminate_display: None,
                formula: None,
                chain,
                confidence: step.confidence,
                confidence_label: render_confidence(step.confidence, locale),
            })
        })
        .collect::<Vec<_>>();
    (!lines.is_empty()).then_some(StepDetailCard::Calculations { lines })
}

fn choose(args: &[Expr], after: &Expr) -> Option<Vec<Vec<Expr>>> {
    let [Expr::Int(n), Expr::Int(k)] = args else {
        return None;
    };
    let (n, k) = (n.to_i64()?, k.to_i64()?);
    let k = k.min(n.checked_sub(k)?);
    if !(2..=12).contains(&k) {
        return None;
    }
    let numerator = Expr::mul((n - k + 1..=n).map(Expr::int).collect());
    let denominator = Expr::mul((2..=k).map(Expr::int).collect());
    let quotient = |d| Expr::mul(vec![numerator.clone(), Expr::pow(d, Expr::int(-1))]);
    let divisor = (2..=k).product::<i64>();
    let mut rows = vec![vec![
        quotient(denominator),
        quotient(Expr::int(divisor)),
        after.clone(),
    ]];
    // Highlight whole numerator factors that cancel the factorial together.
    let mut remaining = divisor;
    let mut factors = Vec::new();
    for value in (n - k + 1..=n).rev() {
        if remaining % value == 0 {
            factors.push(Expr::int(value));
            remaining /= value;
        }
    }
    if remaining == 1 && factors.len() > 1 {
        rows.push(vec![Expr::mul(factors), Expr::int(divisor)]);
    }
    Some(rows)
}

fn finite(before: &Expr, after: &Expr) -> Option<Vec<Vec<Expr>>> {
    let Expr::Sum {
        body,
        var,
        lower,
        upper,
    } = before
    else {
        return None;
    };
    let (Expr::Int(lo), Expr::Int(hi)) = (&**lower, &**upper) else {
        return None;
    };
    let count = Expr::int(hi.to_i64()?.checked_sub(lo.to_i64()?)?.checked_add(1)?);
    let poly = UniPoly::from_expr(body, var).ok()??;
    if poly.degree() != Some(1) {
        return None;
    }
    let index = Expr::sum(
        Expr::Symbol(var.clone()),
        var.clone(),
        *lower.clone(),
        *upper.clone(),
    );
    let endpoints = Expr::add(vec![*lower.clone(), *upper.clone()]);
    let sum = Expr::mul(vec![count.clone(), endpoints, Expr::rat(1, 2)]);
    let mut rows = vec![vec![index.clone(), sum.clone()]];
    if !poly.coeff(0).is_zero() || !poly.coeff(1).is_one() {
        let offset = canon(&Expr::mul(vec![Expr::Rat(poly.coeff(0)), count])).ok()?;
        let slope = canon(&Expr::Rat(poly.coeff(1))).ok()?;
        let affine = |term| {
            let scaled = if poly.coeff(1).is_one() {
                term
            } else {
                Expr::mul(vec![slope.clone(), term])
            };
            if poly.coeff(0).is_zero() {
                scaled
            } else {
                Expr::add(vec![scaled, offset.clone()])
            }
        };
        rows.push(vec![affine(index), affine(sum), after.clone()]);
    }
    Some(rows)
}

fn geometric(input: &Expr, answer: &Answer) -> Option<Vec<Vec<Expr>>> {
    let Expr::Sum {
        body,
        var,
        lower,
        upper,
    } = input
    else {
        return None;
    };
    let Answer::Series(series) = answer else {
        return None;
    };
    let Expr::Pow(base, exponent) = &**body else {
        return None;
    };
    let index = Expr::Symbol(var.clone());
    if series.test != SeriesTestKind::RootTest || **exponent != index || !upper.is_pos_infinity() {
        return None;
    }
    let total = series.sum.as_ref()?;
    let ratio = canon(base).ok()?;
    let Expr::Rat(r) = &ratio else { return None };
    let root = Expr::root(index, Expr::func(FuncKind::Abs, vec![*body.clone()]));
    let limit = Expr::limit(root, Some(var.clone()), Expr::infinity(), LimitDir::Both);
    let magnitude = Expr::Rat(r.abs());
    let first = canon(&Expr::pow(ratio.clone(), *lower.clone())).ok()?;
    let denominator = Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), ratio])]);
    let sum = Expr::mul(vec![first, Expr::pow(denominator, Expr::int(-1))]);
    Some(vec![
        vec![limit, magnitude.clone()],
        vec![Expr::rel(RelOp::Lt, magnitude, Expr::int(1))],
        vec![sum, total.clone()],
    ])
}
