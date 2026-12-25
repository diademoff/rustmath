//! Pedagogical conversion of mixed fractions into improper fractions.

use std::collections::BTreeMap;

use crate::ast::{CalcKind, CalcLine, Confidence, Expr, FuncKind, Obligation, RelOp, StepDetail};

use super::steps_m1_arith::{ChainStep, chain, integer_value};

/// Builds the first arithmetic step converting every mixed fraction in `expr`.
///
/// Returns `None` when `expr` contains no convertible mixed fraction.
pub(crate) fn expand_mixed_step(expr: &Expr) -> Option<ChainStep> {
    // Each inequality member has its own verified conversion in the intersection proof.
    if super::m2_ineq_system::is_system(expr) {
        return None;
    }
    let mut found = Vec::new();
    collect_mixed(expr, &mut found);
    if found.is_empty() {
        return None;
    }
    let mut replacements = BTreeMap::new();
    let mut lines = Vec::new();
    for mixed in found {
        let Expr::Func(FuncKind::Mixed, args) = &mixed else {
            continue;
        };
        let Some((forms, improper)) = mixed_forms(args) else {
            continue;
        };
        replacements.insert(mixed.clone(), improper);
        lines.push(CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(mixed),
            var: None,
            formula: None,
            chain: forms,
            confidence: Confidence::Proved,
        });
    }
    if lines.is_empty() {
        return None;
    }
    let after = replace_mixed(expr, &replacements);
    if after == *expr {
        return None;
    }
    let mut step = chain("arith_mixed_to_improper", after, Vec::new());
    step.detail = Some(StepDetail::Calculations(lines));
    step.obligation = match expr {
        Expr::Rel(RelOp::Eq, _, _) => Obligation::EqAddSub,
        Expr::Rel(RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt, _, _) => {
            Obligation::InequalityPreserved {
                scale: None,
                flipped: false,
            }
        }
        Expr::System(_) => Obligation::SystemEquivStep,
        _ => Obligation::ExprIdentity,
    };
    Some(step)
}

/// True when the tree contains a mixed fraction with a literal zero denominator.
pub(crate) fn has_mixed_zero_denominator(expr: &Expr) -> bool {
    let mut found = Vec::new();
    collect_mixed(expr, &mut found);
    found.iter().any(|mixed| match mixed {
        Expr::Func(FuncKind::Mixed, args) => args
            .get(2)
            .and_then(integer_value)
            .is_some_and(|den| den == 0),
        _ => false,
    })
}

fn collect_mixed(expr: &Expr, out: &mut Vec<Expr>) {
    if let Expr::Func(FuncKind::Mixed, args) = expr
        && args.len() == 3
        && !out.contains(expr)
    {
        out.push(expr.clone());
    }
    let _ = expr.any_child(|child| {
        collect_mixed(child, out);
        false
    });
}

/// Builds the verified intermediate chain and its improper-fraction endpoint.
fn mixed_forms(args: &[Expr]) -> Option<(Vec<Expr>, Expr)> {
    let [whole, num, den] = args else {
        return None;
    };
    if let (Some(whole_i), Some(num_i), Some(den_i)) =
        (integer_value(whole), integer_value(num), integer_value(den))
    {
        if den_i <= 0 || whole_i < 0 || num_i < 0 {
            return None;
        }
        let scaled = whole_i.checked_mul(den_i)?;
        let total = scaled.checked_add(num_i)?;
        let reciprocal = Expr::pow(den.clone(), Expr::int(-1));
        let forms = vec![
            Expr::mixed(whole.clone(), num.clone(), den.clone()),
            Expr::mul(vec![
                Expr::add(vec![
                    Expr::mul(vec![whole.clone(), den.clone()]),
                    num.clone(),
                ]),
                reciprocal.clone(),
            ]),
            Expr::mul(vec![
                Expr::add(vec![Expr::int(scaled), num.clone()]),
                reciprocal.clone(),
            ]),
            Expr::mul(vec![Expr::int(total), reciprocal]),
        ];
        let mut forms = forms;
        forms.dedup();
        let improper = forms.last()?.clone();
        return Some((forms, improper));
    }
    if integer_value(den) == Some(0) {
        return None;
    }
    let improper = Expr::mul(vec![
        Expr::add(vec![
            Expr::mul(vec![whole.clone(), den.clone()]),
            num.clone(),
        ]),
        Expr::pow(den.clone(), Expr::int(-1)),
    ]);
    Some((
        vec![
            Expr::mixed(whole.clone(), num.clone(), den.clone()),
            improper.clone(),
        ],
        improper,
    ))
}

fn replace_mixed(expr: &Expr, replacements: &BTreeMap<Expr, Expr>) -> Expr {
    if let Some(replacement) = replacements.get(expr) {
        return replacement.clone();
    }
    match expr {
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| replace_mixed(item, replacements))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| replace_mixed(item, replacements))
                .collect(),
        ),
        Expr::Pow(base, exponent) => Expr::pow(
            replace_mixed(base, replacements),
            replace_mixed(exponent, replacements),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| replace_mixed(arg, replacements))
                .collect(),
        ),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            replace_mixed(left, replacements),
            replace_mixed(right, replacements),
        ),
        Expr::System(items) => Expr::system(
            items
                .iter()
                .map(|item| replace_mixed(item, replacements))
                .collect(),
        ),
        other => other.clone(),
    }
}
