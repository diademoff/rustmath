//! Verification of `StepDetail::CaseSplit` items.
use super::super::obligations::VerificationContext;
use super::super::param_partition::MAX_GUARDS_PER_BRANCH;
use super::{DetailOutcome, eval, nonzero_scalar_multiple, residual_expr, residual_polynomial};
use crate::ast::{
    Answer, BaseSet, BranchConnector, CaseItem, CaseSplitKind, Confidence, Expr, Root, Step,
    SubProof, VerifyFailure,
};
use crate::ast::{ConditionalBranch, Guard, Obligation};
use std::collections::{BTreeMap, BTreeSet};

/// Each displayed guard path must name precisely the branch whose certificate
/// was checked, and every branch must occur once, even below shared prefixes.
fn covers<'a>(
    items: &'a [CaseItem],
    branches: &[ConditionalBranch],
    path: &mut Vec<&'a Guard>,
    seen: &mut BTreeSet<usize>,
) -> bool {
    !items.is_empty()
        && items.iter().all(|item| match item {
            CaseItem::Group { guard, children } if path.len() < MAX_GUARDS_PER_BRANCH => {
                path.push(guard);
                let valid = covers(children, branches, path, seen);
                path.pop();
                valid
            }
            CaseItem::ConditionalLeaf { branch_index } => {
                branches.get(*branch_index).is_some_and(|b| {
                    b.condition.guards().iter().eq(path.iter().copied())
                        && seen.insert(*branch_index)
                })
            }
            _ => false,
        })
}

fn check_tree(
    ctx: &VerificationContext<'_>,
    step: &Step,
    connector: BranchConnector,
    items: &[CaseItem],
) -> DetailOutcome {
    let mut seen = BTreeSet::new();
    if let Some(Answer::Conditional { branches }) = ctx.answer
        && matches!(step.obligation, Obligation::ParametricCaseSplit)
        && connector == BranchConnector::Or
        && covers(items, branches, &mut Vec::new(), &mut seen)
        && seen.len() == branches.len()
    {
        (Some(Confidence::Proved), Vec::new(), BTreeMap::new())
    } else {
        (
            None,
            vec![VerifyFailure::InvalidStepDetail("parameter_guard_path")],
            BTreeMap::new(),
        )
    }
}

/// Verifies every case item and the split-specific structural claims.
pub(super) fn verify(
    ctx: &VerificationContext<'_>,
    step: &Step,
    kind: &CaseSplitKind,
    connector: BranchConnector,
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
    if matches!(kind, CaseSplitKind::ParametricTree) {
        return check_tree(ctx, step, connector, items);
    }
    let zero_product = matches!(kind, CaseSplitKind::ZeroProduct { .. });
    let mut failures = Vec::new();
    if matches!(kind, CaseSplitKind::AbsSplit)
        && matches!(step.obligation, crate::ast::Obligation::ImplicationStep)
        && (connector != BranchConnector::Or || !valid_abs_cases(&step.before, items))
    {
        failures.push(VerifyFailure::InvalidStepDetail("invalid_abs_cases"));
    }
    let mut confidence: Option<Confidence> = None;
    for item in items {
        let value = verify_item(item, depth, zero_product, &mut failures);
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
fn valid_abs_cases(before: &Expr, items: &[CaseItem]) -> bool {
    use super::super::chain_equiv::chain_equiv;
    use crate::ast::{FuncKind, RelOp};
    let Expr::Rel(RelOp::Eq, a, b) = before else {
        return false;
    };
    let [positive, negative] = items else {
        return false;
    };
    [(a, b), (b, a)].into_iter().any(|(lhs, rhs)| {
        let Expr::Func(FuncKind::Abs, args) = lhs.as_ref() else {
            return false;
        };
        let [inner] = args.as_slice() else {
            return false;
        };
        [(positive, RelOp::Ge), (negative, RelOp::Lt)]
            .into_iter()
            .all(|(item, sign)| {
                let CaseItem::Branch {
                    guard: Some(guard),
                    subproof,
                } = item
                else {
                    return false;
                };
                let Expr::Rel(RelOp::Eq, x, target) = &subproof.problem else {
                    return false;
                };
                let expected = if sign == RelOp::Ge {
                    rhs.as_ref().clone()
                } else {
                    Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()])
                };
                matches!(guard, Expr::Rel(op, e, zero) if *op == sign && **zero == Expr::int(0)
                    && chain_equiv(e,inner))
                    && chain_equiv(x, inner)
                    && eval::eval_diff_is_zero(target, &expected)
            })
    }) || valid_general_abs_cases(before, positive, negative)
}

fn valid_general_abs_cases(before: &Expr, positive: &CaseItem, negative: &CaseItem) -> bool {
    use super::super::chain_equiv::chain_equiv;
    use super::super::interval_roots::{replace_abs, single_abs_arg};
    use crate::ast::RelOp;
    let Some(arg) = single_abs_arg(before, None) else {
        return false;
    };
    let neg_arg = Expr::mul(vec![Expr::int(-1), arg.clone()]);
    [(positive, RelOp::Ge, &arg), (negative, RelOp::Lt, &neg_arg)]
        .into_iter()
        .all(|(item, sign, repl)| {
            let CaseItem::Branch {
                guard: Some(guard),
                subproof,
            } = item
            else {
                return false;
            };
            let expected = replace_abs(before, &arg, repl);
            matches!(guard, Expr::Rel(op, e, zero) if *op == sign && **zero == Expr::int(0)
                && chain_equiv(e, &arg))
                && chain_equiv(&subproof.problem, &expected)
        })
}
fn combine(left: Option<Confidence>, right: Option<Confidence>) -> Option<Confidence> {
    match (left, right) {
        (Some(left), Some(right)) => Some(left.combine(right)),
        (None, Some(right)) => Some(right),
        _ => left,
    }
}
fn verify_item(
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
                super::subproof::verify(None, subproof, depth);
            failures.append(&mut detail_failures);
            confidence
        }
        CaseItem::Group { guard: _, children } => {
            let mut confidence: Option<Confidence> = None;
            for child in children {
                confidence = combine(
                    confidence,
                    verify_item(child, depth, zero_product, failures),
                );
            }
            confidence
        }
        CaseItem::ConditionalLeaf { .. } => {
            failures.push(VerifyFailure::InvalidStepDetail(
                "unexpected_parameter_leaf",
            ));
            None
        }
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
        && !roots_match(&proofs, multiplicities, roots, ctx.active_domain.base_set)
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
fn roots_match(
    proofs: &[&SubProof],
    multiplicities: &[u8],
    expected: &[Root],
    base_set: BaseSet,
) -> bool {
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
    multiset_matches(&actual, expected, base_set)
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
fn multiset_matches(actual: &[Root], expected: &[Root], base_set: BaseSet) -> bool {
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
                    && (eval::equivalent(&root.expr, &candidate.expr)
                        || (base_set == BaseSet::Complex
                            && super::super::complex_verify_core::equivalent(
                                &root.expr,
                                &candidate.expr,
                            )))
            })
            .is_some_and(|index| {
                used[index] = true;
                true
            })
    })
}
