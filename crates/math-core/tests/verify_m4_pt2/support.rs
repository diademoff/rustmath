//! Independent M4 verification coverage for series, conics, function
//! analysis, and ODEs, including adversarial forgeries.
#![allow(clippy::too_many_lines)]

pub(super) use math_core::ast::{
    Answer, Asymptote, AsymptoteKind, Bound, Completeness, Confidence, ConicKind, Constraint,
    ConvergenceVerdict, Domain, Expr, Extremum, ExtremumKind, FuncKind, Interval, MathConst,
    Obligation, OdeForm, Parity, RelOp, SeriesCheckKind, SeriesTestKind, SymbolId, VerifyFailure,
};
pub(super) use math_core::num::fixed_eval;
pub(super) use math_core::verify::fixtures::{
    self, asymptote, conic_answer, extremum, function_analysis_answer, ode_answer, series_answer,
    step, verify_trig_equiv,
};
pub(super) use math_core::verify::{VerificationContext, verify_step};

pub(super) fn i(value: i64) -> Expr {
    Expr::int(value)
}
pub(super) fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
pub(super) fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
pub(super) fn pow(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}
pub(super) fn div(numerator: Expr, denominator: Expr) -> Expr {
    mul(vec![numerator, pow(denominator, i(-1))])
}
pub(super) fn neg(expr: Expr) -> Expr {
    mul(vec![i(-1), expr])
}
pub(super) fn func(kind: FuncKind, arg: Expr) -> Expr {
    Expr::func(kind, vec![arg])
}
pub(super) fn sym(name: &str) -> Expr {
    Expr::sym(name)
}
pub(super) fn sid(name: &str) -> SymbolId {
    SymbolId::new(name)
}
pub(super) fn e() -> Expr {
    Expr::constant(MathConst::E)
}
pub(super) fn sqrt(arg: Expr) -> Expr {
    func(FuncKind::Sqrt, arg)
}
pub(super) fn k() -> SymbolId {
    sid("k")
}
pub(super) fn sum(body: Expr, lower: Expr, upper: Expr) -> Expr {
    Expr::sum(body, k(), lower, upper)
}
pub(super) fn series_step(kind: SeriesCheckKind) -> Obligation {
    Obligation::SeriesCheck { kind }
}
pub(super) fn check(
    problem: &Expr,
    answer: &Answer,
    obligation: Obligation,
    after: Expr,
    args: Vec<Expr>,
    confidence: Confidence,
) -> Option<VerifyFailure> {
    check_with_target(problem, answer, obligation, after, args, confidence, None)
}

pub(super) fn check_with_target(
    problem: &Expr,
    answer: &Answer,
    obligation: Obligation,
    after: Expr,
    args: Vec<Expr>,
    confidence: Confidence,
    target: Option<&SymbolId>,
) -> Option<VerifyFailure> {
    let domain = Domain::real();
    let mut s = step("m4", problem.clone(), after, obligation);
    s.confidence = confidence;
    s.args = args;
    let ctx = VerificationContext::new(problem, target, &[], &domain, Some(answer));
    verify_step(&ctx, &s, 0).failure
}

pub(super) fn interval(lower: Bound, upper: Bound) -> Interval {
    Interval::new(lower, upper).unwrap_or_else(|_| Interval::all_reals())
}

pub(super) fn conic(
    kind: ConicKind,
    canonical: Expr,
    vertices: Vec<(Expr, Expr)>,
    foci: Vec<(Expr, Expr)>,
    eccentricity: Option<Expr>,
    asymptotes: Vec<Expr>,
) -> Answer {
    conic_answer(
        kind,
        canonical,
        Some((i(0), i(0))),
        None,
        foci,
        vertices,
        eccentricity,
        asymptotes,
        Vec::new(),
    )
}

pub(super) fn circle_problem() -> Expr {
    Expr::rel(
        RelOp::Eq,
        add(vec![pow(sym("x"), i(2)), pow(sym("y"), i(2)), i(-4)]),
        i(0),
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn analysis(
    _function: &Expr,
    intercepts: Vec<Expr>,
    y_intercept: Option<Expr>,
    parity: Parity,
    asymptotes: Vec<Asymptote>,
    critical: Vec<Expr>,
    extrema: Vec<Extremum>,
    inflections: Vec<Expr>,
    samples: Vec<Vec<(i64, i64)>>,
) -> Answer {
    function_analysis_answer(
        "x",
        Domain::real(),
        intercepts,
        y_intercept,
        parity,
        asymptotes,
        critical,
        extrema,
        inflections,
        samples,
    )
}

pub(super) fn nonzero_domain(var: &str) -> Domain {
    let mut domain = Domain::real();
    domain.insert(Constraint::non_zero(sym(var)));
    domain
}

pub(super) fn with_domain(answer: Answer, domain: Domain) -> Answer {
    match answer {
        Answer::FunctionAnalysis(mut value) => {
            value.domain = domain;
            Answer::FunctionAnalysis(value)
        }
        other => other,
    }
}

pub(super) fn fixed_samples(function: &Expr, xs: &[i64]) -> Vec<Vec<(i64, i64)>> {
    vec![
        xs.iter()
            .map(|x| (*x, fixed_eval::eval(function, &sid("x"), *x).unwrap_or(0)))
            .collect(),
    ]
}

pub(super) fn parabola() -> Expr {
    add(vec![pow(sym("x"), i(2)), i(-1)])
}

pub(super) fn y() -> Expr {
    sym("y")
}
pub(super) fn x() -> Expr {
    sym("x")
}
pub(super) fn dy(order: u8) -> Expr {
    Expr::deriv(y(), Some(sid("x")), order)
}
pub(super) fn ode_eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
pub(super) fn explicit_answer(relation: Expr, completeness: Completeness) -> Answer {
    ode_answer(
        "y",
        "x",
        OdeForm::Explicit,
        relation,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        completeness,
    )
}
pub(super) fn convergence_answer(verdict: ConvergenceVerdict, test: SeriesTestKind) -> Answer {
    series_answer(verdict, test, None, None, None)
}

pub(super) fn particular_answer(relation: Expr) -> Answer {
    ode_answer(
        "y",
        "x",
        OdeForm::Particular,
        relation,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Completeness::SoundOnly,
    )
}

pub(super) fn ode_relation(answer: &Answer) -> Expr {
    match answer {
        Answer::Ode(solution) => solution.relation.clone(),
        _ => Expr::int(0),
    }
}

// ---- Trig-equivalence prerequisite ------------------------------------

#[test]
pub(super) fn trig_equiv_linear_exponential_combination() {
    let a = sym("a");
    let b = sym("b");
    let left = mul(vec![
        pow(e(), mul(vec![a.clone(), x()])),
        func(FuncKind::Sin, mul(vec![b.clone(), x()])),
    ]);
    let right = mul(vec![
        pow(e(), mul(vec![a, x()])),
        func(FuncKind::Sin, mul(vec![b, x()])),
    ]);
    let residual = add(vec![left, neg(right)]);
    assert!(verify_trig_equiv(&residual, &i(0)));
}
