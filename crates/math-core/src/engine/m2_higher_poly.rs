//! Textbook multi-step solving for higher-degree polynomial equations.
//!
//! Factors the standard form with the rational-root theorem, then concludes
//! with a verified zero-product case split over the linear factors.

use crate::ast::{
    Answer, BranchConnector, CaseItem, CaseSplitKind, Completeness, Confidence, Domain, Expr,
    MethodId, Obligation, RelOp, Root, RuleId, Step, StepDetail, StepKind, SubProof, SubProofRole,
    SymbolId, Unsupported,
};
use crate::canon::canon_expand;
use crate::poly::factor::{Factor, Factorization, factor_unipoly};
use crate::poly::unipoly::UniPoly;
use crate::verify::calc_chain_equiv;

use super::alg_eq;
use super::kernels::{KernelOutcome, no_solution, outcome};
use super::m1_quad_steps::calc_line;
use super::poly_extract::{self, rat_expr};

pub(super) fn poly_mul_expand_detail(current: &Expr) -> Option<StepDetail> {
    if current.free_symbols().is_empty() || !super::multivar_rat::is_pure_algebraic_expr(current) {
        return None;
    }
    let (lhs_terms, other) = match current {
        Expr::Mul(items) if items.len() == 2 => match (&items[0], &items[1]) {
            (Expr::Add(a), Expr::Add(b)) if a.len() >= 2 && b.len() >= 2 => {
                if a.len() <= b.len() {
                    (a.as_slice(), items[1].clone())
                } else {
                    (b.as_slice(), items[0].clone())
                }
            }
            _ => return None,
        },
        Expr::Pow(base, exp)
            if matches!(base.as_ref(), Expr::Add(a) if a.len() >= 3)
                && crate::canon::eval::as_int(exp).and_then(crate::num::Int::to_i64) == Some(2) =>
        {
            let Expr::Add(a) = base.as_ref() else {
                return None;
            };
            (a.as_slice(), base.as_ref().clone())
        }
        _ => return None,
    };
    if lhs_terms.len() > 8 {
        return None;
    }
    let mut lines = Vec::with_capacity(lhs_terms.len());
    for term in lhs_terms {
        let prod = Expr::mul(vec![term.clone(), other.clone()]);
        let expanded = canon_expand(&prod).ok()?;
        if !calc_chain_equiv(&prod, &expanded) {
            return None;
        }
        lines.push(calc_line(Some(prod), vec![expanded]));
    }
    Some(StepDetail::Calculations(lines))
}

pub(super) fn poly_power_expand(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Pow(base, exp) = current else {
        return Ok(None);
    };
    if !matches!(base.as_ref(), Expr::Add(_))
        || !super::multivar_rat::is_pure_algebraic_expr(current)
    {
        return Ok(None);
    }
    let Some(n) = crate::canon::eval::as_int(exp)
        .and_then(crate::num::Int::to_i64)
        .filter(|&k| (3..=12).contains(&k))
    else {
        return Ok(None);
    };
    let (a, b) = (n / 2, n - n / 2);
    let pa = Expr::pow(base.as_ref().clone(), Expr::int(a));
    let pb = Expr::pow(base.as_ref().clone(), Expr::int(b));
    let (Some((ea, _)), Some((eb, _)), Some((full, guards))) = (
        super::multivar_rat::simplify(&pa)?,
        super::multivar_rat::simplify(&pb)?,
        super::multivar_rat::simplify(current)?,
    ) else {
        return Ok(None);
    };
    let mid = Expr::mul(vec![ea.clone(), eb.clone()]);
    let mut lines = vec![calc_line(Some(pa), vec![ea])];
    if b != a {
        lines.push(calc_line(Some(pb), vec![eb]));
    }
    let mut first = outcome(mid, Obligation::ExprIdentity, None, Vec::new());
    first.step.rule = Some("poly_expand");
    first.step.detail = Some(StepDetail::Calculations(lines));
    first.guards = guards;
    first.answer = Some(Answer::Expr(full.clone()));
    first.extra_steps.push((
        Some("poly_expand"),
        super::kernels::KernelStep {
            after: full,
            obligation: Obligation::ExprIdentity,
            args: Vec::new(),
            kind: StepKind::Transform,
            rule: Some("poly_expand"),
            detail: None,
            substeps: Vec::new(),
        },
    ));
    Ok(Some(first))
}

pub(super) fn expand_detail(before: &Expr, after: &Expr) -> Option<StepDetail> {
    let Expr::Add(terms) = before else {
        return None;
    };
    let mut expanded = Vec::new();
    for term in terms {
        // Keep subtraction outside the product until like terms are collected.
        let value = match term {
            Expr::Mul(items) if items.first() == Some(&Expr::int(-1)) && items.len() > 2 => {
                let product = canon_expand(&Expr::mul(items[1..].to_vec())).ok()?;
                Expr::mul(vec![Expr::int(-1), product])
            }
            _ => canon_expand(term).ok()?,
        };
        expanded.push(value);
    }
    let middle = Expr::add(expanded);
    if middle == *before
        || middle == *after
        || crate::display_ast::expr_to_display(&middle)
            == crate::display_ast::expr_to_display(after)
        || !calc_chain_equiv(&middle, after)
    {
        return None;
    }
    Some(super::m4_complex_steps::calculation_chain(vec![
        middle,
        after.clone(),
    ]))
}

pub(super) fn factor_polynomial(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(after) = poly_extract::factored_expression(current, var)? else {
        return Ok(None);
    };
    let mut result = super::kernels::expression_step(current, after)?;
    if let Some(out) = &mut result {
        out.step.detail = factor_detail(current, &out.step.after, var);
    }
    Ok(result)
}

fn factor_detail(before: &Expr, after: &Expr, var: &SymbolId) -> Option<StepDetail> {
    let Expr::Mul(items) = after else { return None };
    if !matches!(items.len(), 3 | 4) {
        return None;
    }
    let mut factors = Vec::new();
    for item in items {
        let linear = UniPoly::from_expr(item, var).ok()??;
        if linear.degree() != Some(1) || !linear.coeff(1).is_one() {
            return None;
        }
        factors.push((linear.coeff(0).neg_val(), item));
    }
    // Keep opposite roots together so the quotient exposes a difference of squares.
    factors.sort_by_key(|(r, _)| r.abs());
    let mut lines = Vec::new();
    let pair = |a: &Expr, b: &Expr| canon_expand(&Expr::mul(vec![a.clone(), b.clone()])).ok();
    let (first, quotient) = match factors.as_slice() {
        [a, b, c] => {
            let (single, left, right) = if a.0 == b.0.neg_val() {
                (c, a, b)
            } else {
                (a, b, c)
            };
            let root_expr = rat_expr(&single.0);
            let value = super::limits_helpers::substitute(before, var, &root_expr);
            if !calc_chain_equiv(&value, &Expr::int(0)) {
                return None;
            }
            let p_at_root = Expr::func_call(SymbolId::new("P"), 0, vec![root_expr]);
            lines.push(calc_line(Some(p_at_root), vec![value, Expr::int(0)]));
            let q = pair(left.1, right.1)?;
            let division = Expr::mul(vec![
                before.clone(),
                Expr::pow(single.1.clone(), Expr::int(-1)),
            ]);
            if calc_chain_equiv(&division, &q) {
                lines.push(calc_line(None, vec![division, q.clone()]));
            }
            (single.1.clone(), q)
        }
        [a, b, c, d] if a.0 == b.0.neg_val() && c.0 == d.0.neg_val() => {
            (pair(a.1, b.1)?, pair(c.1, d.1)?)
        }
        _ => return None,
    };
    let middle = Expr::mul(vec![first, quotient]);
    if !calc_chain_equiv(before, &middle) {
        return None;
    }
    lines.push(calc_line(None, vec![before.clone(), middle]));
    Some(StepDetail::Calculations(lines))
}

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
    let detail = factor_detail(left, &factored, var);
    let mut result = outcome(
        Expr::rel(RelOp::Eq, factored, Expr::int(0)),
        Obligation::EqAddSub,
        None,
        Vec::new(),
    );
    result.step.rule = Some("poly_higher_factor_roots");
    result.step.detail = detail;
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
    let opts = crate::ast::Opts::new().with_target_var(var.clone());
    if let Ok(solved) = super::solve(&problem, &opts)
        && solved.confidence == Confidence::Proved
        && matches!(&solved.answer, Answer::RootSet { .. })
        && !solved.steps.is_empty()
    {
        return Some(CaseItem::Branch {
            guard: None,
            subproof: Box::new(SubProof {
                role: SubProofRole::FactorBranch,
                problem: solved.problem,
                method: solved.method,
                target_vars: vec![var.clone()],
                domain: solved.domain,
                steps: solved.steps,
                answer: solved.answer,
                confidence: solved.confidence,
            }),
        });
    }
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

/// Runs exact arithmetic / polynomial expansion for `PhaseId::EvalExactArith`.
pub(crate) fn eval_exact_arith(
    method: MethodId,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if method == MethodId::PolyStandard
        && let Some(step) = poly_power_expand(current)?
    {
        return Ok(Some(step));
    }
    if method == MethodId::PolyStandard
        && super::multivar_rat::is_pure_algebraic_expr(current)
        && super::multivar_rat::needs_algebraic_expand(current)
        && let Some((after, guards)) = super::multivar_rat::simplify(current)?
        && let Some(mut step) = super::kernels::expression_step(current, after)?
    {
        step.guards = guards;
        return Ok(Some(step));
    }
    if let Some(mut step) =
        super::kernels::expression_step(current, crate::canon::canon_expand(current)?)?
    {
        let mut guards = super::multivar_rat::collect_denom_guards(current);
        for g in super::multivar_rat::collect_denom_guards(&step.step.after) {
            if !guards.contains(&g) {
                guards.push(g);
            }
        }
        super::m2_domain::collect_pow_guards(current, &mut guards);
        step.guards = guards;
        step.step.detail = step.step.detail.or_else(|| poly_mul_expand_detail(current));
        return Ok(Some(step));
    }
    if method == MethodId::PolyStandard
        && let Some((after, guards)) = super::multivar_rat::simplify(current)?
        && let Some(mut step) = super::kernels::expression_step(current, after)?
    {
        step.guards = guards;
        return Ok(Some(step));
    }
    Ok(None)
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
            assert!(!subproof.steps.is_empty());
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
