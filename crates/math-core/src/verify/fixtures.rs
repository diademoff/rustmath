//! Construction fixtures for external test crates.

use crate::ast::{
    AlternativeSolution, Answer, BaseSet, CalcKind, CalcLine, CaseItem, Completeness, Confidence,
    Constraint, CriticalPoint, DivergenceKind, Domain, DomainGuardItem, Endpoint, Expr, Interval,
    MethodId, Obligation, Root, RootCheckItem, RootVerdict, RuleId, SignInterval, SignValue,
    Solution, Step, StepKind, SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;
use std::collections::BTreeMap;

pub use super::complex_verify::fixtures::complex_form;
pub use super::matrix_verify_eigen::fixtures::{eigen_pair, eigen_result};
/// Builds a flat conditional answer.
#[must_use]
pub fn conditional(branches: Vec<crate::ast::ConditionalBranch>) -> Answer {
    Answer::Conditional { branches }
}
/// Builds a complete linear-system answer.
#[must_use]
pub fn system_solution(assignments: BTreeMap<SymbolId, Expr>, free_vars: Vec<SymbolId>) -> Answer {
    Answer::SystemSolution {
        assignments,
        free_vars,
        completeness: Completeness::Complete,
    }
}
/// Builds a proved step.
#[must_use]
pub fn step(rule: &str, before: Expr, after: Expr, obligation: Obligation) -> Step {
    let kind = Step::default_kind_for(&obligation);
    Step {
        rule: RuleId::new(rule),
        before,
        after,
        obligation,
        confidence: Confidence::Proved,
        args: Vec::new(),
        kind,
        detail: None,
        substeps: Vec::new(),
    }
}
/// Builds a proved conclusion step.
#[must_use]
pub fn conclusion(rule: &str, before: Expr, after: Expr, obligation: Obligation) -> Step {
    let mut step = step(rule, before, after, obligation);
    step.kind = StepKind::Conclusion;
    step
}
/// Builds one root.
#[must_use]
pub fn root(expr: Expr, multiplicity: u8) -> Root {
    Root { expr, multiplicity }
}
/// Builds a complete root-set answer.
#[must_use]
pub fn root_set(roots: Vec<Root>) -> Answer {
    Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }
}
/// Builds a sound-only root-set answer.
#[must_use]
pub fn root_set_sound(roots: Vec<Root>) -> Answer {
    Answer::RootSet {
        roots,
        completeness: Completeness::SoundOnly,
    }
}
/// Builds an expression answer.
#[must_use]
pub fn expression_answer(expr: Expr) -> Answer {
    Answer::Expr(expr)
}
/// Builds an antiderivative answer.
#[must_use]
pub fn antiderivative(expr: Expr, var: &str, constant: &str) -> Answer {
    Answer::Antiderivative {
        expr,
        var: SymbolId::new(var),
        constant: SymbolId::new(constant),
    }
}
/// Builds a divergence answer.
#[must_use]
pub fn diverges(kind: DivergenceKind) -> Answer {
    Answer::Diverges { kind }
}
/// Builds a series answer.
#[must_use]
pub fn series_answer(
    verdict: crate::ast::ConvergenceVerdict,
    test: crate::ast::SeriesTestKind,
    radius: Option<Expr>,
    interval: Option<Interval>,
    sum: Option<Expr>,
) -> Answer {
    Answer::Series(crate::ast::SeriesConvergence {
        verdict,
        test,
        radius,
        interval,
        sum,
    })
}
/// Builds a conic answer.
#[must_use]
#[allow(clippy::too_many_arguments)]
pub fn conic_answer(
    kind: crate::ast::ConicKind,
    canonical_eq: Expr,
    center: Option<(Expr, Expr)>,
    rotation: Option<(Expr, Expr)>,
    foci: Vec<(Expr, Expr)>,
    vertices: Vec<(Expr, Expr)>,
    eccentricity: Option<Expr>,
    asymptotes: Vec<Expr>,
    directrices: Vec<Expr>,
) -> Answer {
    Answer::Conic(crate::ast::ConicProperties {
        kind,
        canonical_eq,
        center,
        rotation,
        foci,
        vertices,
        eccentricity,
        asymptotes,
        directrices,
    })
}
/// Builds one extremum.
#[must_use]
pub fn extremum(kind: crate::ast::ExtremumKind, x: Expr, y: Expr) -> crate::ast::Extremum {
    crate::ast::Extremum { kind, x, y }
}
/// Builds one asymptote.
#[must_use]
pub fn asymptote(kind: crate::ast::AsymptoteKind, expr: Expr) -> crate::ast::Asymptote {
    crate::ast::Asymptote { kind, expr }
}
/// Builds a function-analysis answer.
#[must_use]
#[allow(clippy::too_many_arguments)]
pub fn function_analysis_answer(
    var: &str,
    domain: Domain,
    x_intercepts: Vec<Expr>,
    y_intercept: Option<Expr>,
    parity: crate::ast::Parity,
    asymptotes: Vec<crate::ast::Asymptote>,
    critical_points: Vec<Expr>,
    extrema: Vec<crate::ast::Extremum>,
    inflection_points: Vec<Expr>,
    graph_samples: Vec<Vec<(i64, i64)>>,
) -> Answer {
    Answer::FunctionAnalysis(crate::ast::FunctionAnalysis {
        var: SymbolId::new(var),
        domain,
        x_intercepts,
        y_intercept,
        parity,
        asymptotes,
        critical_points,
        extrema,
        inflection_points,
        graph_samples,
    })
}
/// Builds an ODE answer.
#[must_use]
#[allow(clippy::too_many_arguments)]
pub fn ode_answer(
    dependent: &str,
    independent: &str,
    form: crate::ast::OdeForm,
    relation: Expr,
    constants: Vec<&str>,
    singular_solutions: Vec<Expr>,
    excluded_values: Vec<Expr>,
    completeness: Completeness,
) -> Answer {
    Answer::Ode(crate::ast::OdeSolution {
        dependent_var: SymbolId::new(dependent),
        independent_var: SymbolId::new(independent),
        form,
        relation,
        constants: constants.into_iter().map(SymbolId::new).collect(),
        singular_solutions,
        excluded_values,
        completeness,
    })
}
/// Builds a no-solution answer.
#[must_use]
pub fn no_solution(base_set: BaseSet) -> Answer {
    Answer::NoSolution { base_set }
}
/// Builds an interval-set answer.
#[must_use]
pub fn interval_set(var: &str, intervals: Vec<Interval>) -> Answer {
    Answer::IntervalSet {
        var: SymbolId::new(var),
        intervals,
    }
}
/// Counts distinct real roots with the independent Sturm counter.
pub fn sturm_real_root_count(poly: &UniPoly) -> Result<usize, Unsupported> {
    super::sturm::real_root_count(poly)
}
/// Counts distinct real roots in `(low, high)` with the Sturm counter.
pub fn sturm_real_root_count_in(
    poly: &UniPoly,
    low: &Rat,
    high: &Rat,
) -> Result<usize, Unsupported> {
    super::sturm::real_root_count_in(poly, low, high)
}
/// Builds an identity answer.
#[must_use]
pub fn identity(domain: Domain) -> Answer {
    Answer::Identity(domain)
}
/// Builds a proved solution.
#[must_use]
pub fn solution(
    problem: Expr,
    method: MethodId,
    steps: Vec<Step>,
    answer: Answer,
    alternatives: Vec<AlternativeSolution>,
    domain: Domain,
) -> Solution {
    Solution {
        problem,
        method,
        target_vars: Vec::new(),
        steps,
        answer,
        alternative_eligible_count: 1 + alternatives.len() as u32,
        alternatives,
        domain,
        confidence: Confidence::Proved,
    }
}
/// Builds a proved alternative solution.
#[must_use]
pub fn alternative(
    method: MethodId,
    steps: Vec<Step>,
    answer: Answer,
    domain: Domain,
) -> AlternativeSolution {
    AlternativeSolution {
        method,
        target_vars: Vec::new(),
        steps,
        answer,
        domain,
        confidence: Confidence::Proved,
    }
}
/// Differentiates once with the independent differencer.
pub fn verify_diff(expr: &Expr, var: &str) -> Result<Expr, Unsupported> {
    super::diff::differentiate(expr, &SymbolId::new(var))
}
/// Differentiates `order` times with the independent differencer.
pub fn verify_diff_n(expr: &Expr, var: &str, order: u8) -> Result<Expr, Unsupported> {
    super::diff::differentiate_n(expr, &SymbolId::new(var), order)
}
/// Checks a trig/hyperbolic identity with the independent checker.
pub fn verify_trig_equiv(left: &Expr, right: &Expr) -> bool {
    super::trig_equiv::equivalent(left, right)
}
/// Evaluates an expression over the reals with the deterministic evaluator.
pub fn verify_eval_real(expr: &Expr, env: &BTreeMap<SymbolId, f64>) -> Option<f64> {
    super::numeric_eval::eval_real(expr, env)
}
/// Checks the deterministic interior-discontinuity scanner.
pub fn verify_interior_discontinuity(integrand: &Expr, var: &str, a: f64, b: f64) -> bool {
    super::numeric_interval::has_interior_discontinuity(integrand, &SymbolId::new(var), a, b)
}

/// Builds one inline calculation line with defaults for optional fields.
#[must_use]
pub fn calc_line(
    kind: CalcKind,
    lhs: Option<Expr>,
    formula: Option<Expr>,
    chain: Vec<Expr>,
    confidence: Confidence,
) -> CalcLine {
    CalcLine {
        kind,
        lhs,
        var: None,
        formula,
        chain,
        confidence,
    }
}

/// Builds one domain guard item.
#[must_use]
pub fn domain_guard(constraint: Constraint, simplified: Vec<Expr>) -> DomainGuardItem {
    DomainGuardItem {
        constraint,
        simplified,
    }
}

/// Builds one compact sub-proof.
#[must_use]
pub fn subproof(
    role: SubProofRole,
    problem: Expr,
    target_vars: Vec<SymbolId>,
    domain: Domain,
    steps: Vec<Step>,
    answer: Answer,
    confidence: Confidence,
) -> SubProof {
    SubProof {
        role,
        problem,
        method: MethodId::LinearStandard,
        target_vars,
        domain,
        steps,
        answer,
        confidence,
    }
}

/// Builds one case-split branch.
#[must_use]
pub fn case_branch(guard: Option<Expr>, subproof: Box<SubProof>) -> CaseItem {
    CaseItem::Branch { guard, subproof }
}

/// Builds one sign-chart critical point.
#[must_use]
pub fn critical_point(
    value: Expr,
    is_pole: bool,
    included: bool,
    multiplicity: u8,
) -> CriticalPoint {
    CriticalPoint {
        value,
        is_pole,
        included,
        multiplicity,
    }
}

/// Builds one sign-chart interval.
#[must_use]
pub fn sign_interval(
    lower: Endpoint,
    upper: Endpoint,
    test_point: Option<Expr>,
    test_value: Option<Expr>,
    sign: SignValue,
    selected: bool,
) -> SignInterval {
    SignInterval {
        lower,
        upper,
        test_point,
        test_value,
        sign,
        selected,
    }
}

/// Builds one candidate-root check.
#[must_use]
pub fn root_check(
    candidate: Expr,
    lhs_eval: Option<Expr>,
    rhs_eval: Option<Expr>,
    violated_guard: Option<Constraint>,
    verdict: RootVerdict,
) -> RootCheckItem {
    RootCheckItem {
        candidate,
        lhs_eval,
        rhs_eval,
        violated_guard,
        verdict,
    }
}
