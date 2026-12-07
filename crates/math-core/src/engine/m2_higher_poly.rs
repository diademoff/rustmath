//! Textbook multi-step solving for higher-degree polynomial equations.
//!
//! Factors the standard form with the rational-root theorem, then concludes
//! with a verified zero-product case split over the linear factors.

use crate::ast::{
    Answer, BranchConnector, CaseItem, CaseSplitKind, Completeness, Confidence, Domain, Expr,
    MethodId, Obligation, RelOp, Root, RuleId, Step, StepDetail, StepKind, SubProof, SubProofRole,
    SymbolId, Unsupported,
};
use crate::poly::factor::{Factor, Factorization, factor_unipoly};

use super::alg_eq;
use super::kernels::{KernelOutcome, no_solution, outcome};
use super::poly_extract::{self, rat_expr};

/// Factors the left-hand polynomial of `P(x) = 0` into its exact product form.
pub(crate) fn factor_step(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Expr::Rel(RelOp::Eq, left, right) = current else {
        return Ok(None);
    };
    if !is_zero(right) {
        return Ok(None);
    }
    let Some(factored) = poly_extract::factored_expression(left, var)? else {
        return Ok(None);
    };
    if factored == **left {
        return Ok(None);
    }
    let mut result = outcome(
        Expr::rel(RelOp::Eq, factored, Expr::int(0)),
        Obligation::EqAddSub,
        None,
        Vec::new(),
    );
    result.step.rule = Some("poly_higher_factor_roots");
    Ok(Some(result))
}

/// Concludes the root set with a verified zero-product case split.
pub(crate) fn zero_product_step(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(coefficients) = poly_extract::polynomial_coefficients(problem, var)? else {
        return Ok(None);
    };
    let poly = alg_eq::unipoly_from_map(&coefficients)?;
    if poly.is_zero() {
        return Ok(None);
    }
    let factorization = factor_unipoly(&poly)?;
    let Some(items) = branches(&factorization, var) else {
        return Ok(None);
    };
    let multiplicities = factorization
        .factors
        .iter()
        .map(|factor| {
            u8::try_from(factor.multiplicity)
                .map_err(|_| Unsupported::OutOfScope("multiplicity_overflow"))
        })
        .collect::<Result<Vec<u8>, _>>()?;
    let answer = alg_eq::higher_poly_solution(problem, var)?;
    let mut result = match answer {
        alg_eq::PolySolution::Roots(roots) => outcome(
            current.clone(),
            Obligation::DomainFilter {
                discarded: Vec::new(),
            },
            Some(Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            }),
            Vec::new(),
        ),
        alg_eq::PolySolution::NoSolution => no_solution(current),
    };
    result.step.kind = StepKind::Conclusion;
    result.step.detail = Some(StepDetail::CaseSplit {
        kind: CaseSplitKind::ZeroProduct { multiplicities },
        connector: BranchConnector::Or,
        items,
    });
    Ok(Some(result))
}

fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.is_zero())
}

fn branches(factorization: &Factorization, var: &SymbolId) -> Option<Vec<CaseItem>> {
    let mut items = Vec::with_capacity(factorization.factors.len());
    for factor in &factorization.factors {
        items.push(branch(factor, var)?);
    }
    Some(items)
}

fn branch(factor: &Factor, var: &SymbolId) -> Option<CaseItem> {
    if factor.poly.degree() != Some(1) {
        return None;
    }
    let lead = factor.poly.coeff(1);
    if lead.is_zero() {
        return None;
    }
    let problem = Expr::rel(RelOp::Eq, factor.poly.to_expr(var), Expr::int(0));
    let root = rat_expr(&factor.poly.coeff(0).neg_val().checked_div(&lead).ok()?);
    let step = Step {
        rule: RuleId::new("factor_branch_root"),
        before: problem.clone(),
        after: problem.clone(),
        obligation: Obligation::RootIsolation { degree: 1 },
        confidence: Confidence::Proved,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        detail: None,
        substeps: Vec::new(),
    };
    let answer = Answer::RootSet {
        roots: vec![Root {
            expr: root,
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    };
    Some(CaseItem::Branch {
        guard: None,
        subproof: Box::new(SubProof {
            role: SubProofRole::FactorBranch,
            problem,
            method: MethodId::HigherPolyRationalRoots,
            target_vars: vec![var.clone()],
            domain: Domain::real(),
            steps: vec![step],
            answer,
            confidence: Confidence::Proved,
        }),
    })
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::poly::unipoly::UniPoly;

    fn poly(coefficients: &[i64]) -> UniPoly {
        UniPoly::from_coeffs(
            coefficients
                .iter()
                .map(|value| crate::num::Rat::from_i64(*value))
                .collect(),
        )
        .unwrap()
    }

    #[test]
    fn linear_factor_branch_carries_its_root() {
        let var = SymbolId::new("x");
        let factorization = factor_unipoly(&poly(&[-6, 11, -6, 1])).unwrap();
        let items = branches(&factorization, &var).unwrap();
        assert_eq!(items.len(), 3);
        for item in items {
            let CaseItem::Branch { subproof, .. } = item else {
                panic!("expected a branch");
            };
            assert_eq!(subproof.role, SubProofRole::FactorBranch);
            assert_eq!(subproof.steps.len(), 1);
        }
    }

    #[test]
    fn non_monic_linear_factor_divides_by_leading_coeff() {
        let var = SymbolId::new("x");
        let factor = Factor {
            poly: poly(&[-4, 2]),
            multiplicity: 1,
        };
        let CaseItem::Branch { subproof, .. } = branch(&factor, &var).unwrap() else {
            panic!("expected a branch");
        };
        assert_eq!(
            subproof.answer,
            Answer::RootSet {
                roots: vec![Root {
                    expr: Expr::int(2),
                    multiplicity: 1
                }],
                completeness: Completeness::Complete,
            }
        );
    }

    #[test]
    fn nonlinear_factor_has_no_zero_product_split() {
        let var = SymbolId::new("x");
        let factorization = factor_unipoly(&poly(&[-2, 0, 0, 1])).unwrap();
        assert!(branches(&factorization, &var).is_none());
    }
}
