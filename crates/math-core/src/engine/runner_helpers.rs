//! Small rule-guard and kernel-name helpers for method execution.

use crate::ast::{Constraint, Expr, PhaseId};
use crate::rules::Pattern;

pub(super) fn guard_constraint(
    text: &str,
    env: &std::collections::BTreeMap<String, Expr>,
) -> Option<Constraint> {
    for (operator, build) in [
        ("!=", Constraint::non_zero as fn(Expr) -> Constraint),
        (">=", Constraint::non_negative),
        (">", Constraint::positive),
    ] {
        if let Some((left, right)) = text.split_once(operator) {
            let expr = if right.trim() == "0" {
                instantiate_text(left, env)?
            } else if left.trim() == "0" {
                instantiate_text(right, env)?
            } else {
                return None;
            };
            return Some(build(expr));
        }
    }
    None
}

fn instantiate_text(text: &str, env: &std::collections::BTreeMap<String, Expr>) -> Option<Expr> {
    Pattern::parse(text.trim()).ok()?.instantiate(env).ok()
}

pub(super) fn kernel_rule(phase: PhaseId) -> &'static str {
    match phase {
        PhaseId::NormalizeExpr => "kernel_normalize_expr",
        PhaseId::EvalExactArith => "kernel_eval_exact_arith",
        PhaseId::ReduceFractions => "kernel_reduce_fractions",
        PhaseId::FinalCanonical => "kernel_final_canonical",
        PhaseId::CollectDomain => "kernel_collect_domain",
        PhaseId::AlignExpBase => "kernel_align_exp_base",
        PhaseId::SplitCases | PhaseId::IsolateAbs => "kernel_split_cases",
        PhaseId::SubstituteExponential => "kernel_substitute_exponential",
        PhaseId::FactorPolynomial => "kernel_factor_polynomial",
        PhaseId::EliminateVariable => "kernel_eliminate_variable",
        PhaseId::BackSubstitute => "kernel_back_substitute",
        PhaseId::ComputeDeterminants => "kernel_compute_determinants",
        PhaseId::InvertMatrix => "kernel_invert_matrix",
        PhaseId::NormalizeSides => "kernel_normalize_sides",
        PhaseId::NormalizeStandardForm => "kernel_normalize_standard_form",
        PhaseId::FactorQuadratic => "kernel_factor_quadratic",
        PhaseId::DivideLeadingCoeff => "kernel_divide_leading_coeff",
        PhaseId::MoveVarsLeft => "kernel_move_vars_left",
        PhaseId::MoveConstsRight => "kernel_move_consts_right",
        PhaseId::CombineLikeTerms => "kernel_combine_like_terms",
        PhaseId::IdentifyCoeffs => "kernel_identify_coeffs",
        PhaseId::ComputeDiscriminant => "kernel_compute_discriminant",
        PhaseId::ApplyQuadraticFormula => "kernel_apply_quadratic_formula",
        PhaseId::SimplifyRadicals => "kernel_simplify_radicals",
        PhaseId::ApplyLogRules => "kernel_apply_log_rules",
        PhaseId::ZeroProductSplit => "kernel_zero_product_split",
        PhaseId::SolveLinearFactors => "kernel_solve_linear_factors",
        PhaseId::ClearDenominators => "kernel_clear_denominators",
        PhaseId::IsolateRadical => "kernel_isolate_radical",
        PhaseId::RaiseBothSides => "kernel_raise_both_sides",
        PhaseId::ApplyInjective => "kernel_apply_injective",
        PhaseId::BuildSignChart => "kernel_build_sign_chart",
        PhaseId::FilterDomainRoots => "kernel_filter_domain_roots",
        PhaseId::AnalyzeParameters => "kernel_analyze_parameters",
        PhaseId::VerifyAnswer => "kernel_verify_answer",
        _ => "kernel_unsupported",
    }
}
