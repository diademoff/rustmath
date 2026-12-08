//! Option-aware solving and step verification helpers for the theory audit.

use std::collections::BTreeMap;

use math_core::display_ast::DisplayNode;
use math_core::rules::{CompiledRule, ObligationKind, Pattern, eval_require};
use math_core::verify::fixtures::verify_eval_real;
use math_core::verify::{VerificationContext, fixtures, verify_step};
use math_core::{
    Answer, Confidence, DecompKind, Domain, Expr, InjectiveKind, MatrixCheckKind, Obligation,
    OdeForm, Opts, SeriesCheckKind, Solution, SymbolId, solve, solve_with_report,
};

use crate::card::{Locale, TextSpan};
use crate::catalog::Catalog;
use crate::render_spans::{render_answer_spans, render_answer_text};
use crate::theory::{TheoryCard, TheoryCardError};

pub(crate) type ConclusionExample = (String, Option<DisplayNode>, Vec<TextSpan>, Vec<TextSpan>);

pub(crate) fn solve_conclusion(
    id: &str,
    before: &Expr,
    opts: &Opts,
) -> Result<ConclusionExample, TheoryCardError> {
    let (solution, report) = solve_with_report(before, opts).map_err(|detail| {
        TheoryCardError::new(format!(
            "theory card '{id}': example solve failed: {detail:?}"
        ))
    })?;
    if !report.passed() {
        return Err(TheoryCardError::new(format!(
            "theory card '{id}': example solve did not verify"
        )));
    }
    let catalog = Catalog::embedded_ref().map_err(|detail| {
        TheoryCardError::new(format!(
            "theory card '{id}': explanation catalog failed: {detail}"
        ))
    })?;
    let en = render_answer_spans(
        &solution.answer,
        catalog,
        Locale::En,
        solution.confidence,
        false,
    );
    let ru = render_answer_spans(
        &solution.answer,
        catalog,
        Locale::Ru,
        solution.confidence,
        false,
    );
    let plain = render_answer_text(
        &solution.answer,
        catalog,
        Locale::En,
        solution.confidence,
        false,
    );
    Ok((plain, None, en, ru))
}

pub(crate) fn duplicate_top_key(raw: &str) -> Option<String> {
    let bytes = raw.as_bytes();
    let (mut depth, mut index, mut seen) = (0usize, 0usize, Vec::new());
    while index < bytes.len() {
        if bytes[index] != b'"' {
            if bytes[index] == b'{' {
                depth += 1;
            } else if bytes[index] == b'}' {
                depth = depth.saturating_sub(1);
            }
            index += 1;
            continue;
        }
        let mut end = index + 1;
        while end < bytes.len() && bytes[end] != b'"' {
            end += usize::from(bytes[end] == b'\\') + 1;
        }
        let mut next = end + 1;
        while next < bytes.len() && bytes[next].is_ascii_whitespace() {
            next += 1;
        }
        if end < bytes.len() && depth == 1 && next < bytes.len() && bytes[next] == b':' {
            let key = &raw[index + 1..end.min(raw.len())];
            if seen.contains(&key) {
                return Some(key.to_owned());
            }
            seen.push(key);
        }
        index = end + 1;
    }
    None
}

pub(super) fn solve_for(rule: &CompiledRule, card: &TheoryCard, before: &Expr) -> Vec<Solution> {
    let spec = rule.spec();
    let symbols: Vec<SymbolId> = before.free_symbols().into_iter().collect();
    let base = card
        .example_opts
        .clone()
        .unwrap_or_default()
        .to_opts()
        .unwrap_or_default();
    let mut options = vec![base.clone(), base.clone().with_allow_complex(true)];
    for method in &spec.methods {
        options.push(base.clone().with_method(*method).with_allow_complex(true));
        if let Some(target) = symbols.last() {
            options.push(
                base.clone()
                    .with_method(*method)
                    .with_target_var(target.clone()),
            );
        }
        if symbols.len() > 2 {
            options.push(
                base.clone()
                    .with_method(*method)
                    .with_system_vars(symbols[1..].to_vec()),
            );
        }
    }
    options
        .into_iter()
        .filter_map(|opts| solve(before, &opts).ok())
        .collect()
}

pub(super) fn verify_with(
    rule: &CompiledRule,
    id: &str,
    before: &Expr,
    after: &Expr,
    solved: Option<&Solution>,
    target: &Option<SymbolId>,
) -> Result<(), String> {
    let empty = Domain::default();
    let domain = solved.map_or(&empty, |value| &value.domain);
    let answer = solved.map(|value| &value.answer);
    let target_vars: Vec<SymbolId> = solved
        .filter(|value| !value.target_vars.is_empty())
        .map_or_else(
            || before.free_symbols().into_iter().collect(),
            |value| value.target_vars.clone(),
        );
    let env = rule
        .match_bindings(before, target.as_ref())
        .into_iter()
        .find(|candidate| {
            matches!(
                eval_require(&rule.spec().require, candidate, domain),
                Ok(true)
            )
        })
        .unwrap_or_default();
    let obligation = obligation_for(rule, &env)?;
    let context = VerificationContext::new(before, target.as_ref(), &target_vars, domain, answer);
    let mut step = fixtures::step(id, before.clone(), after.clone(), obligation.clone());
    if matches!(
        obligation,
        Obligation::AreaCheck | Obligation::DefiniteIntegralCheck
    ) && let Some(witness) = antiderivative_witness(before)
    {
        step.args = vec![witness];
    }
    let report = verify_step(&context, &step, 0);
    let proved = (report.failure.is_none() && report.confidence == Some(Confidence::Proved))
        || (matches!(obligation, Obligation::ExprIdentity) && constants_agree(before, after));
    proved
        .then_some(())
        .ok_or_else(|| format!("verify_step failed: {:?}", report.failure))
}

fn constants_agree(left: &Expr, right: &Expr) -> bool {
    let env = BTreeMap::new();
    matches!((verify_eval_real(left, &env), verify_eval_real(right, &env)),
        (Some(a), Some(b)) if (a - b).abs() <= 1e-9 * (1.0 + a.abs()))
}

fn antiderivative_witness(before: &Expr) -> Option<Expr> {
    let Expr::Integral { body, var, bounds } = before else {
        return None;
    };
    bounds.as_ref()?;
    let problem = Expr::integral(body.as_ref().clone(), var.clone(), None);
    match solve(&problem, &Opts::new()).ok()?.answer {
        Answer::Antiderivative { expr, .. } => Some(expr),
        _ => None,
    }
}

macro_rules! simple_obligation {
    ($($variant:ident)|*) => {
        fn simple(kind: ObligationKind) -> Option<Obligation> {
            Some(match kind { $(ObligationKind::$variant => Obligation::$variant,)* _ => return None })
        }
    };
}

simple_obligation!(
    ExprIdentity
        | EqAddSub
        | Substitution
        | NoSolutionProof
        | NonlinearSystemProof
        | IdentityProof
        | ImplicationStep
        | IntervalSignProof
        | ParametricCaseSplit
        | SystemEquivStep
        | SystemSubstitution
        | DerivativeCheck
        | ImplicitDerivCheck
        | GradientCheck
        | TaylorCheck
        | AntiderivativeCheck
        | LimitCheck
        | DefiniteIntegralCheck
        | AreaCheck
        | TrigEquationProof
        | TrigInequalityProof
        | CombinatoricsCheck
        | ConicCheck
        | FunctionAnalysisCheck
        | NumberTheoryCheck
);

fn obligation_for(rule: &CompiledRule, env: &BTreeMap<String, Expr>) -> Result<Obligation, String> {
    use ObligationKind as K;
    let spec = &rule.spec().obligation;
    let id = rule.id();
    let bad = |what: &str| format!("theory card '{id}': bad {what}");
    let value = |template: &Option<String>| -> Option<Expr> {
        Pattern::parse(template.as_deref()?)
            .ok()?
            .instantiate(env)
            .ok()
    };
    let degree = value(&spec.degree).and_then(|expr| match expr {
        Expr::Int(number) => number.to_i64().and_then(|n| u8::try_from(n).ok()),
        _ => None,
    });
    if let Some(simple) = simple(spec.kind) {
        return Ok(simple);
    }
    Ok(match spec.kind {
        K::EqScale => Obligation::EqScale {
            factor: value(&spec.factor).ok_or_else(|| bad("scale factor"))?,
        },
        K::RootIsolation => Obligation::RootIsolation {
            degree: degree.ok_or_else(|| bad("degree"))?,
        },
        K::InequalityPreserved => Obligation::InequalityPreserved {
            scale: match (&spec.scale, spec.flipped) {
                (None, Some(true)) => Some(Expr::int(-1)),
                (None, _) => None,
                (Some(_), _) => Some(value(&spec.scale).ok_or_else(|| bad("scale"))?),
            },
            flipped: spec.flipped.unwrap_or(false),
        },
        K::ApplyInjective => Obligation::ApplyInjective {
            kind: parse_injective(&spec.injective).ok_or_else(|| bad("injective kind"))?,
        },
        K::DomainFilter => Obligation::DomainFilter {
            discarded: Vec::new(),
        },
        K::ComplexIdentity => Obligation::ComplexIdentity {
            check_polar: spec.check_polar.unwrap_or(false),
        },
        K::MatrixCheck => Obligation::MatrixCheck {
            kind: parse_matrix_kind(&spec.matrix_kind),
        },
        K::MatrixDecompCheck => Obligation::MatrixDecompCheck {
            kind: parse_decomp_kind(&spec.matrix_kind),
        },
        K::SeriesCheck => Obligation::SeriesCheck {
            kind: parse_series_kind(&spec.series_kind),
        },
        K::OdeCheck => Obligation::OdeCheck {
            form: parse_ode_form(&spec.ode_form),
        },
        K::OdeSystemCheck => Obligation::OdeSystemCheck,
        K::LaplaceCheck => Obligation::LaplaceCheck,
        _ => return Err(format!("theory card '{id}': unknown obligation kind")),
    })
}

fn parse_injective(name: &Option<String>) -> Option<InjectiveKind> {
    Some(match name.as_deref()? {
        "exp_same_base" => InjectiveKind::ExpSameBase,
        "exp_take_log" => InjectiveKind::ExpTakeLog,
        "log_same_base" => InjectiveKind::LogSameBase,
        "log_lift" => InjectiveKind::LogLift,
        "odd_root" => InjectiveKind::OddRoot,
        _ => return None,
    })
}

macro_rules! string_variants {
    ($name:ident, $ty:ident, $fallback:expr, $($text:literal => $variant:ident) |*) => {
        fn $name(name: &Option<String>) -> $ty {
            match name.as_deref().unwrap_or_default() {
                $($text => $ty::$variant,)*
                _ => $fallback,
            }
        }
    };
}

string_variants!(parse_matrix_kind, MatrixCheckKind, MatrixCheckKind::Arithmetic,
    "determinant" => Determinant | "inverse" => Inverse | "rank" => Rank | "eigen" => Eigen
    | "vector_dot" => VectorDot | "vector_cross" => VectorCross | "vector_norm" => VectorNorm);
string_variants!(parse_decomp_kind, DecompKind, DecompKind::Lu,
    "qr" => Qr | "nullspace" => Nullspace | "colspace" => Colspace);
string_variants!(parse_series_kind, SeriesCheckKind, SeriesCheckKind::FiniteDirect,
    "telescoping" => Telescoping | "geometric_sum" => GeometricSum
    | "convergence_test" => ConvergenceTest | "power_radius_and_interval" => PowerRadiusAndInterval);
string_variants!(parse_ode_form, OdeForm, OdeForm::Explicit,
    "implicit" => Implicit | "particular" => Particular);
