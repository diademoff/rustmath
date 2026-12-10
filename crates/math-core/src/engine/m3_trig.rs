//! Symbolic trigonometric identities and exact closed evaluation.
//!
//! Runs on the flattened input before canonicalization: the raw form keeps the
//! textbook rewrite visible while the verifier independently proves it.

use crate::ast::{Answer, Expr, FuncKind, MathConst, Obligation, Unsupported};
use crate::canon::canon;

use super::kernels::{self, KernelOutcome};

const MAX_REWRITE_PASSES: usize = 8;

/// Evaluates an already pole-checked trigonometric expression.
pub(crate) fn evaluate(
    current: &Expr,
    canonical: Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if current.free_symbols().is_empty() {
        return exact(current, canonical);
    }
    symbolic(current)
}

fn exact(current: &Expr, canonical: Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if same_visible(current, &canonical) || crate::verify::is_no_op(current, &canonical) {
        if let Some(outcome) = super::m3_trig_inv::evaluate_exact(current)? {
            return Ok(Some(outcome));
        }
        if let Some(outcome) = super::m3_trig_identities::evaluate_exact(current)? {
            return Ok(Some(outcome));
        }
        return Err(Unsupported::OutOfScope("trig_not_exact"));
    }
    let answer = Answer::Expr(canonical.clone());
    Ok(Some(kernels::outcome(
        canonical,
        Obligation::TrigIdentity,
        Some(answer),
        vec![current.clone()],
    )))
}

fn symbolic(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(rewritten) = rewrite_all(current) {
        let after = canon(&rewritten)?;
        if !same_visible(current, &after) {
            let mut result = kernels::outcome(
                after.clone(),
                Obligation::TrigIdentity,
                Some(Answer::Expr(after)),
                vec![current.clone()],
            );
            super::deriv::collect_pole_guards(current, &mut result.guards);
            return Ok(Some(result));
        }
    }
    if let Some(outcome) = super::m3_trig_rat::simplify(current)? {
        return Ok(Some(outcome));
    }
    Err(Unsupported::OutOfScope("trig_not_exact"))
}

fn same_visible(left: &Expr, right: &Expr) -> bool {
    left == right
        || crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}

fn rewrite_all(expr: &Expr) -> Option<Expr> {
    let mut current = expr.clone();
    let mut changed = false;
    for _ in 0..MAX_REWRITE_PASSES {
        let Some(next) = rewrite_once(&current) else {
            break;
        };
        current = next;
        changed = true;
    }
    changed.then_some(current)
}

fn rewrite_once(expr: &Expr) -> Option<Expr> {
    if let Some(next) = rewrite_node(expr) {
        return Some(next);
    }
    match expr {
        Expr::Add(items) => rewrite_list(items, Expr::add),
        Expr::Mul(items) => rewrite_list(items, Expr::mul),
        Expr::Pow(base, exponent) => rewrite_once(base)
            .map(|value| Expr::pow(value, exponent.as_ref().clone()))
            .or_else(|| {
                rewrite_once(exponent).map(|value| Expr::pow(base.as_ref().clone(), value))
            }),
        Expr::Func(kind, args) => rewrite_list(args, |values| Expr::func(*kind, values)),
        _ => None,
    }
}

fn rewrite_list(items: &[Expr], build: impl Fn(Vec<Expr>) -> Expr) -> Option<Expr> {
    for (index, item) in items.iter().enumerate() {
        if let Some(next) = rewrite_once(item) {
            let mut copy = items.to_vec();
            copy[index] = next;
            return Some(build(copy));
        }
    }
    None
}

fn rewrite_node(expr: &Expr) -> Option<Expr> {
    parity(expr)
        .or_else(|| cofunction(expr))
        .or_else(|| sum_identity(expr))
        .or_else(|| product_identity(expr))
        .or_else(|| super::m3_trig_identities::symbolic_rewrite(expr))
}

fn parity(expr: &Expr) -> Option<Expr> {
    let Expr::Func(kind, args) = expr else {
        return None;
    };
    let [argument] = args.as_slice() else {
        return None;
    };
    let even = match kind {
        FuncKind::Cos | FuncKind::Sec | FuncKind::Cosh | FuncKind::Sech => true,
        FuncKind::Sin
        | FuncKind::Tan
        | FuncKind::Cot
        | FuncKind::Csc
        | FuncKind::Sinh
        | FuncKind::Tanh
        | FuncKind::Coth
        | FuncKind::Csch => false,
        _ => return None,
    };
    let inner = negated(argument)?;
    let base = Expr::func(*kind, vec![inner]);
    Some(if even { base } else { neg(base) })
}

fn cofunction(expr: &Expr) -> Option<Expr> {
    let Expr::Func(kind, args) = expr else {
        return None;
    };
    let [argument] = args.as_slice() else {
        return None;
    };
    let inner = pi_half_minus(argument)?;
    let co = match kind {
        FuncKind::Sin => FuncKind::Cos,
        FuncKind::Cos => FuncKind::Sin,
        FuncKind::Tan => FuncKind::Cot,
        FuncKind::Cot => FuncKind::Tan,
        _ => return None,
    };
    Some(Expr::func(co, vec![inner]))
}

fn sum_identity(expr: &Expr) -> Option<Expr> {
    let Expr::Add(items) = expr else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let left = classify(&items[0])?;
    let right = classify(&items[1])?;
    pair_identity(&left, &right).or_else(|| pair_identity(&right, &left))
}

fn product_identity(expr: &Expr) -> Option<Expr> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    if items.len() != 3 || !items.iter().any(|item| is_int(item, 2)) {
        return None;
    }
    let a = items
        .iter()
        .find_map(|item| func_arg(item, FuncKind::Sin))?;
    let b = items
        .iter()
        .find_map(|item| func_arg(item, FuncKind::Cos))?;
    (a == b).then(|| Expr::func(FuncKind::Sin, vec![double(a)]))
}

#[derive(Clone)]
enum Term {
    One,
    Square(FuncKind, Expr),
    NegSquare(FuncKind, Expr),
}

fn classify(expr: &Expr) -> Option<Term> {
    if is_int(expr, 1) {
        return Some(Term::One);
    }
    if let Some((kind, argument)) = square(expr) {
        return Some(Term::Square(kind, argument.clone()));
    }
    let inner = negated(expr)?;
    let (kind, argument) = square(&inner)?;
    Some(Term::NegSquare(kind, argument.clone()))
}

fn pair_identity(left: &Term, right: &Term) -> Option<Expr> {
    match (left, right) {
        (Term::Square(FuncKind::Sin, a), Term::Square(FuncKind::Cos, b)) if a == b => {
            Some(Expr::int(1))
        }
        (Term::Square(FuncKind::Cos, a), Term::NegSquare(FuncKind::Sin, b)) if a == b => {
            Some(Expr::func(FuncKind::Cos, vec![double(a)]))
        }
        (Term::Square(FuncKind::Cosh, a), Term::NegSquare(FuncKind::Sinh, b)) if a == b => {
            Some(Expr::int(1))
        }
        (Term::Square(FuncKind::Sec, a), Term::NegSquare(FuncKind::Tan, b)) if a == b => {
            Some(Expr::int(1))
        }
        (Term::Square(FuncKind::Csc, a), Term::NegSquare(FuncKind::Cot, b)) if a == b => {
            Some(Expr::int(1))
        }
        (Term::One, Term::NegSquare(FuncKind::Sin, a)) => {
            Some(Expr::pow(cos(a.clone()), Expr::int(2)))
        }
        (Term::One, Term::NegSquare(FuncKind::Cos, a)) => {
            Some(Expr::pow(sin(a.clone()), Expr::int(2)))
        }
        (Term::One, Term::Square(FuncKind::Tan, a)) => {
            Some(Expr::pow(cos(a.clone()), Expr::int(-2)))
        }
        (Term::One, Term::Square(FuncKind::Cot, a)) => {
            Some(Expr::pow(sin(a.clone()), Expr::int(-2)))
        }
        _ => None,
    }
}

fn square(expr: &Expr) -> Option<(FuncKind, &Expr)> {
    let Expr::Pow(base, exponent) = expr else {
        return None;
    };
    if !is_int(exponent, 2) {
        return None;
    }
    let Expr::Func(kind, args) = base.as_ref() else {
        return None;
    };
    let [argument] = args.as_slice() else {
        return None;
    };
    Some((*kind, argument))
}

fn func_arg(expr: &Expr, kind: FuncKind) -> Option<&Expr> {
    let Expr::Func(actual, args) = expr else {
        return None;
    };
    let [argument] = args.as_slice() else {
        return None;
    };
    (*actual == kind).then_some(argument)
}

fn pi_half_minus(expr: &Expr) -> Option<Expr> {
    let Expr::Add(items) = expr else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    if is_half_pi(&items[0]) {
        return negated(&items[1]);
    }
    if is_half_pi(&items[1]) {
        return negated(&items[0]);
    }
    None
}

fn is_half_pi(expr: &Expr) -> bool {
    let half = Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]);
    match canon(&Expr::add(vec![expr.clone(), neg(half)])) {
        Ok(Expr::Int(value)) => value.is_zero(),
        Ok(Expr::Rat(value)) => value.is_zero(),
        _ => false,
    }
}

fn negated(expr: &Expr) -> Option<Expr> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut rest = Vec::new();
    let mut found = false;
    for item in items {
        if is_int(item, -1) && !found {
            found = true;
        } else {
            rest.push(item.clone());
        }
    }
    found.then(|| match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    })
}

fn is_int(expr: &Expr, expected: i64) -> bool {
    matches!(expr, Expr::Int(value) if value.to_i64() == Some(expected))
}

fn double(expr: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(2), expr.clone()])
}

fn cos(expr: Expr) -> Expr {
    Expr::func(FuncKind::Cos, vec![expr])
}

fn sin(expr: Expr) -> Expr {
    Expr::func(FuncKind::Sin, vec![expr])
}

fn neg(expr: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr])
}
