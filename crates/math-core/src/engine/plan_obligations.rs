//! Rule obligation templates and instantiation helpers.

use std::collections::BTreeMap;

use crate::ast::{Expr, InjectiveKind, Obligation};
use crate::rules::{CompiledRule, ObligationKind, Pattern, m4_rule_obligation};

use super::classifier::ProblemKind;

#[allow(clippy::too_many_lines)]
pub(crate) fn rule_obligation(
    rule: &CompiledRule,
    kind: &ProblemKind,
    env: &BTreeMap<String, Expr>,
) -> Obligation {
    match rule.spec().obligation.kind {
        ObligationKind::ExprIdentity => Obligation::ExprIdentity,
        ObligationKind::EqAddSub => Obligation::EqAddSub,
        ObligationKind::EqScale => Obligation::EqScale {
            factor: rule
                .spec()
                .obligation
                .factor
                .as_deref()
                .and_then(|text| instantiate_text(text, env))
                .unwrap_or_else(|| Expr::int(1)),
        },
        ObligationKind::Substitution => Obligation::Substitution,
        ObligationKind::RootIsolation => Obligation::RootIsolation {
            degree: root_isolation_degree(rule, kind, env),
        },
        ObligationKind::NoSolutionProof => Obligation::NoSolutionProof,
        ObligationKind::IdentityProof => Obligation::IdentityProof,
        ObligationKind::InequalityPreserved => Obligation::InequalityPreserved {
            scale: rule
                .spec()
                .obligation
                .scale
                .as_deref()
                .and_then(|text| instantiate_text(text, env)),
            flipped: rule.spec().obligation.flipped.unwrap_or(false),
        },
        ObligationKind::ImplicationStep => Obligation::ImplicationStep,
        ObligationKind::ApplyInjective => Obligation::ApplyInjective {
            kind: rule
                .spec()
                .obligation
                .injective_kind()
                .unwrap_or(InjectiveKind::OddRoot),
        },
        ObligationKind::DomainFilter => Obligation::DomainFilter {
            discarded: Vec::new(),
        },
        ObligationKind::IntervalSignProof => Obligation::IntervalSignProof,
        ObligationKind::ParametricCaseSplit => Obligation::ParametricCaseSplit,
        ObligationKind::SystemEquivStep => Obligation::SystemEquivStep,
        ObligationKind::SystemSubstitution => Obligation::SystemSubstitution,
        ObligationKind::NonlinearSystemProof => Obligation::NonlinearSystemProof,
        ObligationKind::DerivativeCheck => Obligation::DerivativeCheck,
        ObligationKind::ImplicitDerivCheck => Obligation::ImplicitDerivCheck,
        ObligationKind::GradientCheck => Obligation::GradientCheck,
        ObligationKind::TaylorCheck => Obligation::TaylorCheck,
        ObligationKind::AntiderivativeCheck => Obligation::AntiderivativeCheck,
        ObligationKind::LimitCheck => Obligation::LimitCheck,
        ObligationKind::DefiniteIntegralCheck => Obligation::DefiniteIntegralCheck,
        ObligationKind::AreaCheck => Obligation::AreaCheck,
        ObligationKind::TrigEquationProof => Obligation::TrigEquationProof,
        ObligationKind::TrigInequalityProof => Obligation::TrigInequalityProof,
        ObligationKind::NumberTheoryCheck => Obligation::NumberTheoryCheck,
        ObligationKind::ComplexIdentity
        | ObligationKind::CombinatoricsCheck
        | ObligationKind::MatrixCheck
        | ObligationKind::MatrixStep
        | ObligationKind::MatrixDecompCheck
        | ObligationKind::SeriesCheck
        | ObligationKind::ConicCheck
        | ObligationKind::FunctionAnalysisCheck
        | ObligationKind::OdeCheck
        | ObligationKind::OdeSystemCheck
        | ObligationKind::LaplaceCheck => {
            m4_rule_obligation(rule).unwrap_or(Obligation::ExprIdentity)
        }
    }
}

fn root_isolation_degree(
    rule: &CompiledRule,
    kind: &ProblemKind,
    env: &BTreeMap<String, Expr>,
) -> u8 {
    rule.spec()
        .obligation
        .degree
        .as_deref()
        .and_then(|text| instantiate_text(text, env))
        .and_then(|expr| match expr {
            Expr::Int(value) => value.to_i64().and_then(|n| u8::try_from(n).ok()),
            _ => None,
        })
        .unwrap_or(match kind {
            ProblemKind::QuadraticEq { .. } => 2,
            _ => 1,
        })
}

fn instantiate_text(text: &str, env: &BTreeMap<String, Expr>) -> Option<Expr> {
    Pattern::parse(text.trim()).ok()?.instantiate(env).ok()
}
