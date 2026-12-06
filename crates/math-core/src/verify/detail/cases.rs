//! Verification of `StepDetail::CaseSplit` items.
use super::super::obligations::VerificationContext;
use super::{DetailOutcome, eval, nonzero_scalar_multiple, residual_expr, residual_polynomial};
use crate::ast::{
    Answer, BranchConnector, CaseItem, CaseSplitKind, Confidence, Expr, Root, Step, SubProof,
    VerifyFailure,
};
use std::collections::BTreeMap;
/// Verifies every case item and the split-specific structural claims.
pub(super) fn verify(
    ctx: &VerificationContext<'_>,
    step: &Step,
    kind: &CaseSplitKind,
    _connector: BranchConnector,
    items: &[CaseItem],
    depth: usize,
) -> DetailOutcome {
    if items.is_empty() {
        return (
            None,
            vec![VerifyFailure::InvalidStepDetail("empty_case_split")],
            BTreeMap::new(),
        );
    }
    let zero_product = matches!(kind, CaseSplitKind::ZeroProduct { .. });
    let mut failures = Vec::new();
    let mut confidence: Option<Confidence> = None;
    for item in items {
        let value = verify_item(ctx, item, depth, zero_product, &mut failures);
        confidence = combine(confidence, value);
    }
    if let CaseSplitKind::ZeroProduct { multiplicities } = kind {
        check_zero_product(ctx, step, items, multiplicities, &mut failures);
    }
    let confidence = if failures.is_empty() {
        confidence.or(Some(Confidence::Proved))
    } else {
        None
    };
    (confidence, failures, BTreeMap::new())
}
fn combine(left: Option<Confidence>, right: Option<Confidence>) -> Option<Confidence> {
    match (left, right) {
        (Some(left), Some(right)) => Some(left.combine(right)),
        (None, Some(right)) => Some(right),
        _ => left,
    }
}
fn verify_item(
    ctx: &VerificationContext<'_>,
    item: &CaseItem,
    depth: usize,
    zero_product: bool,
    failures: &mut Vec<VerifyFailure>,
) -> Option<Confidence> {
    match item {
        CaseItem::Branch { guard: _, subproof } => {
            if zero_product && subproof.role != crate::ast::SubProofRole::FactorBranch {
                failures.push(VerifyFailure::InvalidStepDetail("zero_product_role"));
            }
            let (confidence, mut detail_failures, _) =
                super::subproof::verify(ctx, subproof, depth);
            failures.append(&mut detail_failures);
            confidence
        }
        CaseItem::Group { guard: _, children } => {
            let mut confidence: Option<Confidence> = None;
            for child in children {
                confidence = combine(
                    confidence,
                    verify_item(ctx, child, depth, zero_product, failures),
                );
            }
            confidence
        }
        CaseItem::ConditionalLeaf { branch_index } => {
            check_leaf(ctx, *branch_index, failures);
            Some(Confidence::Proved)
        }
    }
}
fn check_leaf(
    ctx: &VerificationContext<'_>,
    branch_index: usize,
    failures: &mut Vec<VerifyFailure>,
) {
    if let Some(Answer::Conditional { branches }) = ctx.answer
        && branch_index >= branches.len()
    {
        failures.push(VerifyFailure::ParametricBranchInvalid { branch_index });
    }
}
fn check_zero_product(
    ctx: &VerificationContext<'_>,
    step: &Step,
    items: &[CaseItem],
    multiplicities: &[u8],
    failures: &mut Vec<VerifyFailure>,
) {
    if multiplicities.len() != items.len() {
        failures.push(VerifyFailure::InvalidStepDetail(
            "zero_product_multiplicity_count",
        ));
        return;
    }
    if multiplicities.contains(&0) {
        failures.push(VerifyFailure::InvalidStepDetail(
            "zero_product_zero_multiplicity",
        ));
        return;
    }
    let Some(proofs) = factor_proofs(items) else {
        failures.push(VerifyFailure::InvalidStepDetail("zero_product_non_branch"));
        return;
    };
    let factors: Vec<Expr> = proofs
        .iter()
        .map(|proof| residual_expr(&proof.problem))
        .collect();
    let product = product_expr(&factors, multiplicities);
    let Some(left) = residual_polynomial(&product) else {
        failures.push(VerifyFailure::InvalidStepDetail("zero_product_unreadable"));
        return;
    };
    let Some(right) = residual_polynomial(&step.before) else {
        failures.push(VerifyFailure::InvalidStepDetail("zero_product_unreadable"));
        return;
    };
    if !nonzero_scalar_multiple(&left, &right) {
        failures.push(VerifyFailure::InvalidStepDetail(
            "zero_product_factor_mismatch",
        ));
    }
    if let Some(Answer::RootSet { roots, .. }) = ctx.answer
        && !roots_match(&proofs, multiplicities, roots)
    {
        failures.push(VerifyFailure::InvalidStepDetail(
            "zero_product_roots_mismatch",
        ));
    }
}
fn factor_proofs(items: &[CaseItem]) -> Option<Vec<&SubProof>> {
    items
        .iter()
        .map(|item| match item {
            CaseItem::Branch { subproof, .. } => Some(subproof.as_ref()),
            CaseItem::Group { .. } | CaseItem::ConditionalLeaf { .. } => None,
        })
        .collect()
}
fn product_expr(factors: &[Expr], multiplicities: &[u8]) -> Expr {
    Expr::mul(
        factors
            .iter()
            .zip(multiplicities)
            .map(|(factor, multiplicity)| {
                if *multiplicity == 1 {
                    factor.clone()
                } else {
                    Expr::pow(factor.clone(), Expr::int(i64::from(*multiplicity)))
                }
            })
            .collect(),
    )
}
fn roots_match(proofs: &[&SubProof], multiplicities: &[u8], expected: &[Root]) -> bool {
    let mut actual = Vec::new();
    for (proof, multiplicity) in proofs.iter().zip(multiplicities) {
        let Some(roots) = branch_roots(&proof.answer) else {
            return false;
        };
        for root in roots {
            let Some(scaled) = root.multiplicity.checked_mul(*multiplicity) else {
                return false;
            };
            actual.push(Root {
                expr: root.expr,
                multiplicity: scaled,
            });
        }
    }
    multiset_matches(&actual, expected)
}
fn branch_roots(answer: &Answer) -> Option<Vec<Root>> {
    match answer {
        Answer::RootSet { roots, .. } => Some(roots.clone()),
        Answer::Expr(expr) => Some(vec![Root {
            expr: expr.clone(),
            multiplicity: 1,
        }]),
        _ => None,
    }
}
fn multiset_matches(actual: &[Root], expected: &[Root]) -> bool {
    if actual.len() != expected.len() {
        return false;
    }
    let mut used = vec![false; expected.len()];
    actual.iter().all(|root| {
        expected
            .iter()
            .enumerate()
            .position(|(index, candidate)| {
                !used[index]
                    && root.multiplicity == candidate.multiplicity
                    && eval::equivalent(&root.expr, &candidate.expr)
            })
            .is_some_and(|index| {
                used[index] = true;
                true
            })
    })
}
