//! Verified nested-radical denesting and binomial-surds rationalization.

#![forbid(unsafe_code)]

use crate::ast::{CalcKind, CalcLine, Confidence, Expr, FuncKind, StepDetail};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::steps_m1_arith::{ChainStep, chain};

/// Builds a verified radical rewrite chain, or `None` when no pattern applies.
pub(crate) fn radical_chain(problem: &Expr) -> Option<Vec<ChainStep>> {
    denest_chain(problem).or_else(|| rationalize_chain(problem))
}

fn denest_chain(problem: &Expr) -> Option<Vec<ChainStep>> {
    let Expr::Func(FuncKind::Sqrt, args) = problem else {
        return None;
    };
    let [radicand] = args.as_slice() else {
        return None;
    };
    let (a, b, c) = split_surd_binomial(radicand)?;
    let d = a
        .checked_mul(&a)
        .ok()?
        .checked_sub(
            &b.checked_mul(&b)
                .ok()?
                .checked_mul(&Rat::from_int(c.clone()))
                .ok()?,
        )
        .ok()?;
    if d.is_negative() {
        return None;
    }
    let root_d = d.checked_exact_sqrt().ok()??;
    let two = Rat::from_i64(2);
    let plus = a.checked_add(&root_d).ok()?.checked_div(&two).ok()?;
    let minus = a.checked_sub(&root_d).ok()?.checked_div(&two).ok()?;
    if plus.is_negative() || minus.is_negative() {
        return None;
    }
    let rhs = denested_rhs(&plus, &minus, &b)?;
    let squared = Expr::pow(rhs.clone(), Expr::int(2));
    let middle = Expr::func(FuncKind::Sqrt, vec![squared]);
    let mut steps = vec![transform("radical_denest", middle)];
    steps.push(transform("radical_denest", rhs));
    Some(steps)
}

fn denested_rhs(plus: &Rat, minus: &Rat, b: &Rat) -> Option<Expr> {
    let first = sqrt_of_rat(plus)?;
    let second = sqrt_of_rat(minus)?;
    let mut terms = vec![first];
    if second != Expr::int(0) {
        terms.push(if b.is_negative() {
            negate(second)
        } else {
            second
        });
    }
    Some(match terms.len() {
        1 => terms.remove(0),
        _ => Expr::add(terms),
    })
}

fn split_surd_binomial(radicand: &Expr) -> Option<(Rat, Rat, Int)> {
    let Expr::Add(terms) = radicand else {
        return None;
    };
    let [first, second] = terms.as_slice() else {
        return None;
    };
    if let Some(a) = as_rat(first) {
        let (b, c) = surd_term(second)?;
        return Some((a, b, c));
    }
    let (b, c) = surd_term(first)?;
    Some((as_rat(second)?, b, c))
}

fn surd_term(term: &Expr) -> Option<(Rat, Int)> {
    let mut factors = Vec::new();
    flatten_factors(term, &mut factors);
    let mut coefficient = Rat::one();
    let mut radicand = None;
    for factor in factors {
        if let Expr::Func(FuncKind::Sqrt, args) = factor
            && let [Expr::Int(value)] = args.as_slice()
            && value.is_positive()
        {
            if radicand.is_some() {
                return None;
            }
            radicand = Some(value.clone());
            continue;
        }
        coefficient = coefficient.checked_mul(&as_rat(factor)?).ok()?;
    }
    Some((coefficient, radicand?))
}
fn flatten_factors<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_factors(item, out);
            }
        }
        _ => out.push(expr),
    }
}
fn as_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ => None,
    }
}
fn sqrt_of_rat(value: &Rat) -> Option<Expr> {
    if value.is_negative() {
        return None;
    }
    match value.checked_exact_sqrt().ok()? {
        Some(root) => Some(rat_expr(&root)),
        None => Some(Expr::func(FuncKind::Sqrt, vec![rat_expr(value)])),
    }
}
fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}
fn negate(expr: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr])
}

/// Rationalizes `n / (c1*sqrt(p) + c2*sqrt(q))` into exact `(n*c1/D)*sqrt(p) - (n*c2/D)*sqrt(q)`.
fn rationalize_two_sqrts(numerator: &Expr, denominator: &Expr) -> Option<Expr> {
    let numer = as_rat(numerator)?;
    let Expr::Add(terms) = denominator else {
        return None;
    };
    let [first, second] = terms.as_slice() else {
        return None;
    };
    let (c1, p) = surd_term(first)?;
    let (c2, q) = surd_term(second)?;
    let d1 = c1
        .checked_mul(&c1)
        .ok()?
        .checked_mul(&Rat::from_int(p.clone()))
        .ok()?;
    let d2 = c2
        .checked_mul(&c2)
        .ok()?
        .checked_mul(&Rat::from_int(q.clone()))
        .ok()?;
    let denom = d1.checked_sub(&d2).ok()?;
    if denom.is_zero() {
        return None;
    }
    let s1 = numer.checked_mul(&c1).ok()?.checked_div(&denom).ok()?;
    let s2 = numer
        .checked_mul(&c2)
        .ok()?
        .neg_val()
        .checked_div(&denom)
        .ok()?;
    let t1 = Expr::mul(vec![
        rat_expr(&s1),
        Expr::func(FuncKind::Sqrt, vec![Expr::Int(p)]),
    ]);
    let t2 = Expr::mul(vec![
        rat_expr(&s2),
        Expr::func(FuncKind::Sqrt, vec![Expr::Int(q)]),
    ]);
    crate::canon::canon(&Expr::add(vec![t1, t2])).ok()
}

fn rationalize_chain(problem: &Expr) -> Option<Vec<ChainStep>> {
    let (numerator, denominator) = split_quotient(problem)?;
    let conjugate = conjugate_of(&denominator)?;
    let final_form = QuadSurd::try_from_expr(problem)
        .ok()
        .flatten()
        .map(|s| s.to_expr())
        .or_else(|| rationalize_two_sqrts(&numerator, &denominator))?;
    let product = Expr::mul(vec![denominator.clone(), conjugate.clone()]);
    let middle = Expr::mul(vec![
        numerator,
        conjugate,
        Expr::pow(product, Expr::int(-1)),
    ]);
    if crate::display_ast::expr_to_display(&middle) == crate::display_ast::expr_to_display(problem)
        || crate::display_ast::expr_to_display(&final_form)
            == crate::display_ast::expr_to_display(problem)
    {
        return None;
    }
    let line = CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain: vec![problem.clone(), middle.clone()],
        confidence: Confidence::Proved,
    };
    let mut steps = Vec::new();
    let mut first = chain("kernel_eval_exact_arith", middle, Vec::new());
    first.detail = Some(StepDetail::Calculations(vec![line]));
    steps.push(first);
    steps.push(transform("kernel_eval_exact_arith", final_form));
    Some(steps)
}

fn split_quotient(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut numerator = Vec::new();
    let mut denominator = None;
    for item in items {
        match item {
            Expr::Pow(base, exponent) if exponent.as_ref() == &Expr::int(-1) => {
                if denominator.is_some() {
                    return None;
                }
                denominator = Some(base.as_ref().clone());
            }
            other => numerator.push(other.clone()),
        }
    }
    Some((product(numerator), denominator?))
}
fn product(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
    }
}

fn conjugate_of(denominator: &Expr) -> Option<Expr> {
    let Expr::Add(terms) = denominator else {
        return None;
    };
    let [first, second] = terms.as_slice() else {
        return None;
    };
    Some(Expr::add(vec![first.clone(), negate_term(second)]))
}
fn negate_term(term: &Expr) -> Expr {
    if let Expr::Mul(items) = term
        && let Some((Expr::Int(value), rest)) = items.split_first()
        && *value == Int::from_i64(-1)
    {
        return product(rest.to_vec());
    }
    negate(term.clone())
}
fn transform(rule: &'static str, after: Expr) -> ChainStep {
    chain(rule, after, Vec::new())
}
