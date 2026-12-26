//! Branch construction helpers for parametric equation case analysis.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BranchConnector, CalcKind, CalcLine, CaseItem, CaseSplitKind, Condition, Confidence,
    Constraint, Domain, Expr, Guard, MAX_CONDITIONAL_BRANCHES, Obligation, RelOp, Root, RuleId,
    Step, StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::parametric_guards::{prune_condition, specialize_guards};
use super::poly_extract::rat_expr;

#[derive(Clone)]
pub(super) struct Branch {
    pub(super) condition: Condition,
    pub(super) answer: Answer,
    pub(super) obligation: Obligation,
}

/// Terminal step data produced for one parametric branch.
pub(super) struct Finished {
    pub(super) answer: Answer,
    pub(super) obligation: Obligation,
    pub(super) after: Expr,
    pub(super) kind: StepKind,
    pub(super) detail: Option<StepDetail>,
}

pub(super) fn finish(
    var: &SymbolId,
    mut branches: Vec<Branch>,
    problem: &Expr,
    guards: &[Constraint],
) -> Result<Finished, Unsupported> {
    if branches.len() > MAX_CONDITIONAL_BRANCHES {
        return Err(Unsupported::OutOfScope("conditional_branch_budget"));
    }
    branches.sort_by(|left, right| left.condition.cmp(&right.condition));
    let mut kept = specialize_branches(branches, guards)?;
    if kept.is_empty() {
        return Err(Unsupported::OutOfScope("no_feasible_branch"));
    }
    if kept.len() == 1 && kept[0].0.condition.is_empty() {
        let Some((branch, _guards)) = kept.pop() else {
            return Err(Unsupported::OutOfScope("no_feasible_branch"));
        };
        return Ok(plain_finished(var, &branch, problem));
    }
    let entries = kept
        .iter()
        .enumerate()
        .map(|(index, (branch, _guards))| (branch.condition.clone(), index))
        .collect();
    let leaves = kept
        .into_iter()
        .map(|(branch, specialized)| conditional_leaf(var, branch, specialized, problem))
        .collect();
    Ok(Finished {
        answer: Answer::Conditional { branches: leaves },
        obligation: Obligation::ParametricCaseSplit,
        after: problem.clone(),
        kind: StepKind::Conclusion,
        detail: Some(case_split_detail(entries)),
    })
}

fn specialize_branches(
    branches: Vec<Branch>,
    guards: &[Constraint],
) -> Result<Vec<(Branch, Vec<Constraint>)>, Unsupported> {
    let mut kept = Vec::new();
    for mut branch in branches {
        let bindings = parameter_bindings(&branch.condition);
        let Some(specialized) = specialize_guards(guards, &bindings)? else {
            continue;
        };
        let Some(condition) = prune_condition(&branch.condition, &specialized) else {
            continue;
        };
        branch.condition = condition;
        kept.push((branch, specialized));
    }
    Ok(kept)
}

fn plain_finished(var: &SymbolId, branch: &Branch, problem: &Expr) -> Finished {
    let bindings = parameter_bindings(&branch.condition);
    let substituted = substitute_into(problem, &bindings);
    let answer = substitute_answer(&branch.answer, &bindings);
    let (after, kind) = step_shape(var, &answer, &branch.obligation, &substituted);
    let detail = calculations_for(problem, var, &branch.obligation);
    Finished {
        answer,
        obligation: branch.obligation.clone(),
        after,
        kind,
        detail,
    }
}

fn conditional_leaf(
    var: &SymbolId,
    branch: Branch,
    specialized: Vec<Constraint>,
    problem: &Expr,
) -> crate::ast::ConditionalBranch {
    let bindings = parameter_bindings(&branch.condition);
    let substituted = substitute_into(problem, &bindings);
    let answer = substitute_answer(&branch.answer, &bindings);
    let (after, kind) = step_shape(var, &answer, &branch.obligation, &substituted);
    let detail = calculations_for(problem, var, &branch.obligation);
    let reader = Step {
        rule: RuleId::new("param_eq_case_split"),
        before: substituted,
        after,
        obligation: branch.obligation,
        confidence: Confidence::Proved,
        args: Vec::new(),
        kind,
        detail,
        substeps: Vec::new(),
    };
    let mut domain = domain_of(&branch.condition);
    for constraint in specialized {
        domain.insert(constraint);
    }
    crate::ast::ConditionalBranch::new(
        branch.condition.clone(),
        vec![reader],
        answer,
        domain,
        Confidence::Proved,
    )
}

/// Per-branch `before`/`after` shape of a parametric terminal step.
fn step_shape(
    var: &SymbolId,
    answer: &Answer,
    obligation: &Obligation,
    substituted: &Expr,
) -> (Expr, StepKind) {
    if let (Obligation::RootIsolation { degree: 1 }, Answer::RootSet { roots, .. }) =
        (obligation, answer)
        && let [root] = roots.as_slice()
    {
        let isolated = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root.expr.clone());
        let kind = if isolated == *substituted {
            StepKind::Conclusion
        } else {
            StepKind::Transform
        };
        return (isolated, kind);
    }
    (substituted.clone(), StepKind::Conclusion)
}

fn calculations_for(problem: &Expr, var: &SymbolId, obligation: &Obligation) -> Option<StepDetail> {
    if !matches!(
        obligation,
        Obligation::RootIsolation { degree: 2 } | Obligation::NoSolutionProof
    ) {
        return None;
    }
    let (expanded_formula, discriminant) = discriminant_parts(problem, var)?;
    let disc_sym = SymbolId::new("D");
    let lhs = (!problem.free_symbols().contains(&disc_sym)).then_some(Expr::Symbol(disc_sym));
    let mut chain = Vec::new();
    if expanded_formula != discriminant {
        chain.push(expanded_formula);
    }
    chain.push(discriminant);
    Some(StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs,
        var: Some(var.clone()),
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }]))
}

fn discriminant_parts(problem: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let residual = super::poly_extract::equation_residual(problem)?;
    let poly = MultiPoly::from_expr(&residual).ok().flatten()?;
    let coefficients = poly.coeffs_in(var);
    if coefficients.keys().next_back().copied() != Some(2) {
        return None;
    }
    let coefficient = |degree: u32| {
        coefficients
            .get(&degree)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
    };
    let a = coefficient(2);
    let b = coefficient(1);
    let c = coefficient(0);
    let raw = Expr::add(vec![
        Expr::pow(b.to_expr(), Expr::int(2)),
        Expr::mul(vec![Expr::int(-4), a.to_expr(), c.to_expr()]),
    ]);
    let square = b.checked_mul(&b).ok()?;
    let four = MultiPoly::constant(Rat::from_i64(4));
    let simplified = square
        .checked_sub(&four.checked_mul(&a.checked_mul(&c).ok()?).ok()?)
        .ok()?
        .to_expr();
    Some((raw, simplified))
}

/// Construct display paths from the final ordering of the verified branches.
pub(super) fn split_detail(branches: &[crate::ast::ConditionalBranch]) -> StepDetail {
    let entries = branches
        .iter()
        .enumerate()
        .map(|(index, branch)| (branch.condition.clone(), index))
        .collect();
    case_split_detail(entries)
}

/// Groups sorted branches by their shared guard prefixes into a decision tree.
pub(super) fn case_split_detail(entries: Vec<(Condition, usize)>) -> StepDetail {
    let mut sorted = entries
        .into_iter()
        .map(|(condition, index)| {
            (
                condition.guards().iter().cloned().collect::<Vec<_>>(),
                index,
            )
        })
        .collect::<Vec<_>>();
    sorted.sort();
    StepDetail::CaseSplit {
        kind: CaseSplitKind::ParametricTree,
        connector: BranchConnector::Or,
        items: build_level(&sorted),
    }
}

fn build_level(entries: &[(Vec<Guard>, usize)]) -> Vec<CaseItem> {
    let mut items = Vec::new();
    let mut start = 0;
    while let Some((guards, index)) = entries.get(start) {
        if guards.is_empty() {
            items.push(CaseItem::ConditionalLeaf {
                branch_index: *index,
            });
            start += 1;
            continue;
        }
        let guard = guards[0].clone();
        let mut end = start + 1;
        while entries
            .get(end)
            .is_some_and(|(candidate, _)| candidate.first() == Some(&guard))
        {
            end += 1;
        }
        let children = entries[start..end]
            .iter()
            .map(|(guards, index)| (guards[1..].to_vec(), *index))
            .collect::<Vec<_>>();
        items.push(CaseItem::Group {
            guard,
            children: build_level(&children),
        });
        start = end;
    }
    items
}

/// Substitutes constant parameter equalities into `problem` for one branch.
pub(super) fn substitute_parameters(problem: &Expr, condition: &Condition) -> Expr {
    substitute_into(problem, &parameter_bindings(condition))
}

/// Collects `symbol = rational` bindings from constant-root equality guards.
pub(super) fn parameter_bindings(condition: &Condition) -> BTreeMap<SymbolId, Expr> {
    let mut bindings = BTreeMap::new();
    for guard in condition.guards() {
        if guard.op() == RelOp::Eq
            && let Some((symbol, value)) = constant_root(guard.lhs())
        {
            bindings.insert(symbol, rat_expr(&value));
        }
    }
    bindings
}

fn substitute_answer(answer: &Answer, bindings: &BTreeMap<SymbolId, Expr>) -> Answer {
    if bindings.is_empty() {
        return answer.clone();
    }
    match answer {
        Answer::RootSet {
            roots,
            completeness,
        } => Answer::RootSet {
            roots: roots
                .iter()
                .map(|root| Root {
                    expr: substitute_into(&root.expr, bindings),
                    multiplicity: root.multiplicity,
                })
                .collect(),
            completeness: *completeness,
        },
        other => other.clone(),
    }
}

fn constant_root(lhs: &Expr) -> Option<(SymbolId, Rat)> {
    match lhs {
        Expr::Symbol(symbol) => Some((symbol.clone(), Rat::zero())),
        Expr::Add(items) if items.len() == 2 => {
            let mut symbol = None;
            let mut constant = None;
            for item in items {
                match item {
                    Expr::Symbol(name) if symbol.is_none() => symbol = Some(name.clone()),
                    Expr::Int(value) if constant.is_none() => {
                        constant = Some(Rat::from_int(value.clone()))
                    }
                    Expr::Rat(value) if constant.is_none() => constant = Some(value.clone()),
                    _ => return None,
                }
            }
            Some((symbol?, Rat::zero().checked_sub(&constant?).ok()?))
        }
        _ => None,
    }
}

pub(super) use crate::ast::substitution::substitute as substitute_into;

#[cfg(test)]
#[test]
fn simultaneous_bindings_preserve_call_order_and_replacement_symbols() {
    let f = |x, y| Expr::func_call(SymbolId::new("f"), 2, vec![x, y]);
    let bindings = BTreeMap::from([
        (SymbolId::new("a"), Expr::sym("b")),
        (SymbolId::new("b"), Expr::int(7)),
    ]);
    assert_eq!(
        substitute_into(&f(Expr::sym("a"), Expr::sym("b")), &bindings),
        f(Expr::sym("b"), Expr::int(7))
    );
}

fn domain_of(condition: &Condition) -> Domain {
    let mut domain = Domain::real();
    for guard in condition.guards() {
        let constraint = match guard.op() {
            RelOp::Eq => Constraint::zero(guard.lhs().clone()),
            RelOp::Neq => Constraint::non_zero(guard.lhs().clone()),
            RelOp::Gt => Constraint::positive(guard.lhs().clone()),
            RelOp::Ge => Constraint::non_negative(guard.lhs().clone()),
            RelOp::Lt => Constraint::negative(guard.lhs().clone()),
            RelOp::Le => {
                Constraint::non_negative(Expr::mul(vec![Expr::int(-1), guard.lhs().clone()]))
            }
        };
        domain.insert(constraint);
    }
    domain
}
