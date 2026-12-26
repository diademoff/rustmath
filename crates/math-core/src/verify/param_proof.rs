//! Parameter proof metadata common to full solutions, alternatives and subproofs.
use super::obligations::VerificationContext;
use crate::ast::{Answer, Confidence, MethodId, Step, VerifyFailure};

use super::{domain_check_imply, param_partition, param_verify};
use crate::ast::{
    BaseSet, BranchConnector, CaseSplitKind, Completeness, ConditionalBranch, Domain, Expr,
    Obligation, RelOp, StepDetail, StepKind, SymbolId,
};

pub(super) fn check(
    ctx: &VerificationContext<'_>,
    method: MethodId,
    confidence: Confidence,
    steps: &[Step],
) -> Option<VerifyFailure> {
    if method == MethodId::InequalityParametric
        && steps.iter().any(|s| {
            matches!(
                s.rule.as_str(),
                "ineq_system_intersect" | "ineq_system_empty"
            )
        })
    {
        return Some(VerifyFailure::InvalidConclusion);
    }
    if let Some(Answer::Conditional { branches }) = ctx.answer {
        let specialized = steps.iter().any(is_wave_split)
            || branches.iter().any(|b| b.steps.iter().any(is_wave_leaf));
        if specialized {
            return (confidence != Confidence::Proved
                || !valid_split(ctx, method, steps, branches))
            .then_some(VerifyFailure::InvalidConclusion);
        }
    } else if steps.iter().any(is_wave_split) {
        return Some(VerifyFailure::ParametricPartitionIncomplete);
    }
    let query = steps.iter().find(|step| {
        matches!(
            step.rule.as_str(),
            "param_v43_quad_solve"
                | "param_v43_trans_query"
                | "param_rad_abs_query"
                | "param_v43_sys_deriv_solve"
        )
    })?;
    let expected = if query.rule.as_str() == "param_rad_abs_query"
        && matches!(ctx.answer, Some(Answer::RootSet { .. }))
    {
        MethodId::ParametricStandard
    } else {
        MethodId::InequalityParametric
    };
    (steps.len() != 1 || method != expected || confidence != Confidence::Proved)
        .then_some(VerifyFailure::InvalidConclusion)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Split {
    Algebraic,
    Radical,
    Transcendental,
    System,
    Extremum,
}

impl Split {
    fn select(problem: &Expr, rule: &str) -> Option<Self> {
        match (rule, problem) {
            ("param_rad_abs_case_split", _) => Some(Self::Radical),
            ("param_v43_trans_split", Expr::Rel(..)) => Some(Self::Transcendental),
            ("param_v43_quad_split", Expr::Rel(..)) => Some(Self::Algebraic),
            ("param_v43_quad_split", Expr::System(rows))
                if rows.len() == 2
                    && rows.iter().all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _))) =>
            {
                Some(Self::System)
            }
            ("param_v43_quad_split", Expr::FuncCall { name, order: 0, .. })
                if matches!(name.as_str(), "opt_min" | "opt_max" | "tuple_expr") =>
            {
                Some(Self::Extremum)
            }
            _ => None,
        }
    }

    fn accepts_target(self, problem: &Expr, vars: &[SymbolId], method: MethodId) -> bool {
        let eq = match self {
            Self::Extremum => return vars.is_empty() && method == MethodId::InequalityParametric,
            Self::System => {
                return matches!(vars, [x, y] if x != y) && method == MethodId::SystemParametric;
            }
            _ if vars.len() != 1 => return false,
            Self::Algebraic if super::v43_param_ext_verify::is_trig_split(problem, &vars[0]) => {
                return method == MethodId::TrigEquation;
            }
            Self::Radical => {
                let Some(op) = super::param_v43_rad_abs_verify::split_operator(problem, &vars[0])
                else {
                    return false;
                };
                op == RelOp::Eq
            }
            _ => matches!(problem, Expr::Rel(RelOp::Eq, _, _)),
        };
        method
            == if eq {
                MethodId::ParametricStandard
            } else {
                MethodId::InequalityParametric
            }
    }

    fn leaf_rule(self) -> &'static str {
        match self {
            Self::Radical => "param_rad_abs_branch",
            Self::Transcendental => "param_v43_trans_branch",
            Self::Extremum => "param_v43_sys_deriv_expr",
            Self::Algebraic | Self::System => "param_v43_quad_case",
        }
    }
}

fn is_wave_split(step: &Step) -> bool {
    matches!(
        step.rule.as_str(),
        "param_v43_quad_split" | "param_rad_abs_case_split" | "param_v43_trans_split"
    )
}

fn is_wave_leaf(step: &Step) -> bool {
    matches!(
        step.rule.as_str(),
        "param_rad_abs_branch"
            | "param_v43_trans_branch"
            | "param_v43_sys_deriv_expr"
            | "param_v43_quad_case"
    )
}

/// Validate both the proof header and the role of every branch before any
/// semantic checks. The classifier sees the original problem, including the
/// parameter that may disappear when a point guard is specialized.
fn valid_split(
    ctx: &VerificationContext<'_>,
    method: MethodId,
    steps: &[Step],
    branches: &[ConditionalBranch],
) -> bool {
    let [step] = steps else { return false };
    let Some(kind) = Split::select(ctx.original_problem, step.rule.as_str()) else {
        return false;
    };
    if !kind.accepts_target(ctx.original_problem, ctx.target_vars, method)
        || step.before != *ctx.original_problem
        || step.before != step.after
        || step.kind != StepKind::Conclusion
        || step.confidence != Confidence::Proved
        || !step.args.is_empty()
        || !step.substeps.is_empty()
        || step.obligation != Obligation::ParametricCaseSplit
        || !matches!(
            step.detail,
            Some(StepDetail::CaseSplit {
                kind: CaseSplitKind::ParametricTree,
                connector: BranchConnector::Or,
                ..
            })
        )
    {
        return false;
    }
    let required = param_partition::problem_intrinsic_domain(ctx.original_problem, BaseSet::Real);
    if !same_domain(ctx.active_domain, &required) {
        return false;
    }
    branches.iter().all(|branch| valid_leaf(ctx, kind, branch))
}

fn same_domain(given: &Domain, required: &Domain) -> bool {
    given.base_set == required.base_set
        && (given == required
            || domain_check_imply::covers_set(given, &required.constraints).is_ok()
                && domain_check_imply::covers_set(required, &given.constraints).is_ok())
}

fn valid_leaf(ctx: &VerificationContext<'_>, kind: Split, b: &ConditionalBranch) -> bool {
    let [s] = b.steps.as_slice() else {
        return false;
    };
    let input = param_verify::substitute_params(ctx.original_problem, &b.condition);
    let mut domain = ctx.active_domain.clone();
    for guard in b.condition.guards() {
        let Some(constraint) = param_partition::guard_constraint(guard) else {
            return false;
        };
        domain.insert(constraint);
    }
    if matches!(kind, Split::Algebraic | Split::System | Split::Extremum) {
        domain
            .constraints
            .extend(param_partition::problem_intrinsic_domain(&input, BaseSet::Real).constraints);
    }
    if !same_domain(&b.domain, &domain)
        || b.confidence != Confidence::Proved
        || s.confidence != Confidence::Proved
        || s.rule.as_str() != kind.leaf_rule()
        || s.before != input
        || !s.args.is_empty()
        || !s.substeps.is_empty()
        || s.detail.is_some()
    {
        return false;
    }
    if kind == Split::Extremum {
        return matches!(&*b.answer, Answer::Expr(v) if *v == s.after)
            && s.kind == StepKind::Transform
            && s.obligation == Obligation::ExprIdentity;
    }
    s.kind == StepKind::Conclusion
        && s.after == input
        && conclusion_matches(kind, &b.answer, &s.obligation, ctx.target_vars, &b.domain)
}

fn conclusion_matches(
    kind: Split,
    answer: &Answer,
    ob: &Obligation,
    vars: &[SymbolId],
    domain: &Domain,
) -> bool {
    match (answer, ob) {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        ) => true,
        (Answer::Identity(d), Obligation::IdentityProof) => d == domain,
        (Answer::IntervalSet { var, intervals }, Obligation::IntervalSignProof) => {
            vars == core::slice::from_ref(var) && !intervals.is_empty()
        }
        (Answer::PeriodicIntervalSet { var, intervals }, Obligation::TrigInequalityProof) => {
            vars == core::slice::from_ref(var) && !intervals.is_empty()
        }
        (
            Answer::PeriodicSet {
                var,
                families,
                completeness: Completeness::Complete,
            },
            Obligation::TrigEquationProof,
        ) => vars == core::slice::from_ref(var) && !families.is_empty(),
        (Answer::SystemSolution { .. }, Obligation::SystemSubstitution) => kind == Split::System,
        (
            Answer::SolutionTuples {
                completeness: Completeness::Complete,
                ..
            },
            Obligation::NonlinearSystemProof,
        ) => kind == Split::System,
        (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::RootIsolation { degree },
        ) if !roots.is_empty() && vars.len() == 1 => {
            let count = roots
                .iter()
                .map(|r| usize::from(r.multiplicity))
                .sum::<usize>();
            let expected = match kind {
                Split::Radical => 2,
                Split::Algebraic => count,
                _ => roots.len().min(4),
            };
            usize::from(*degree) == expected
                && roots.iter().all(|r| {
                    r.multiplicity == 1
                        || (kind == Split::Radical && r.multiplicity == 2)
                        || (kind == Split::Algebraic && r.multiplicity > 0)
                })
        }
        _ => false,
    }
}
