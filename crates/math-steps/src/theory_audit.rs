//! Verification audit harness for "Why?" theory cards.
use crate::theory::{TheoryCard, TheoryCatalog};
use math_core::rules::{CompiledRule, ObligationKind, Pattern, RuleRegistry, eval_require};
use math_core::verify::fixtures::verify_eval_real;
use math_core::verify::{VerificationContext, fixtures, verify_step};
use math_core::{
    Answer, Confidence, Domain, Expr, InjectiveKind, MatrixCheckKind, Obligation, OdeForm, Opts,
    SeriesCheckKind, Solution, SymbolId, parse_protocol, solve, to_expr,
};
use std::collections::BTreeMap;
const EXPLANATIONS_JSON: &str = include_str!("../data/explanations.json");
/// Audits all loaded theory cards against the built-in rules and verifier.
#[must_use]
pub fn audit_theory_cards(catalog: &TheoryCatalog, require_complete: bool) -> Vec<String> {
    let (registry, arities) = match (RuleRegistry::builtin(), explanation_arities()) {
        (Ok(registry), Ok(arities)) => (registry, arities),
        (Err(detail), _) => return vec![format!("registry failed: {detail}")],
        (_, Err(detail)) => return vec![detail],
    };
    let mut errors = Vec::new();
    if require_complete {
        for rule in registry.rules() {
            if catalog.get(rule.id()).is_none() {
                errors.push(format!("missing theory card for rule '{}'", rule.id()));
            }
        }
    }
    for card in catalog.cards.values() {
        let id = card.rule_id.as_str();
        let Some(rule) = registry.get(id) else {
            errors.push(format!("theory card '{id}': unknown rule id"));
            continue;
        };
        let key = rule.spec().explain_key.as_str();
        if !arities.contains_key(key) {
            errors.push(format!(
                "theory card '{id}': missing explanation key '{key}'"
            ));
        }
        if card.text_en == card.text_ru {
            errors.push(format!("theory card '{id}': prose locales match"));
        }
        errors.extend(check_example(rule, card));
    }
    errors
}
pub(crate) fn explanation_arities() -> Result<BTreeMap<String, usize>, String> {
    let parsed: BTreeMap<String, serde_json::Value> = serde_json::from_str(EXPLANATIONS_JSON)
        .map_err(|detail| format!("explanations failed to load: {detail}"))?;
    Ok(parsed
        .into_iter()
        .filter_map(|(key, value)| Some((key, value["arity"].as_u64()? as usize)))
        .collect())
}
fn placeholders(text: &str) -> Vec<usize> {
    let mut found = Vec::new();
    let mut rest = text;
    while let Some(index) = rest.find("ARG") {
        let digits = rest[index + 3..]
            .chars()
            .take_while(char::is_ascii_digit)
            .collect::<String>();
        found.extend(digits.parse::<usize>());
        rest = &rest[index + 3..];
    }
    found.sort_unstable();
    found.dedup();
    found
}
pub(crate) fn formula_refs_error(id: &str, formula: &str, arity: usize) -> Option<String> {
    let refs = placeholders(formula);
    let expected: Vec<usize> = (1..=arity).collect();
    if refs.contains(&0) {
        return Some(format!("theory card '{id}': invalid ARG0 in formula"));
    }
    (refs != expected)
        .then(|| format!("theory card '{id}': formula uses {refs:?}, arity needs {expected:?}"))
}
fn check_example(rule: &CompiledRule, card: &TheoryCard) -> Vec<String> {
    let id = card.rule_id.as_str();
    let parse = |raw: &str| {
        let node = parse_protocol(raw).map_err(|detail| format!("bad protocol: {detail}"))?;
        to_expr(&node).map_err(|detail| format!("bad expression: {detail}"))
    };
    let (before, after) = match (parse(&card.example_before), parse(&card.example_after)) {
        (Ok(before), Ok(after)) => (before, after),
        (Err(detail), _) => return vec![format!("theory card '{id}': bad before: {detail}")],
        (_, Err(detail)) => return vec![format!("theory card '{id}': bad after: {detail}")],
    };
    let mut symbols = before.free_symbols();
    let target = (symbols.len() == 1).then(|| symbols.pop_first()).flatten();
    if rule.pattern().is_some() {
        let rewritten = rule.rewrite_once(&before, target.as_ref(), &Domain::default());
        let hit = matches!(&rewritten, Ok(results) if results.iter().any(|item| item == &after));
        if !hit {
            return vec![format!(
                "theory card '{id}': rule does not rewrite before to after"
            )];
        }
    }
    let mut failure = String::from("no solver certificate");
    for solved in solve_for(rule, &before)
        .iter()
        .map(Some)
        .chain(std::iter::once(None))
    {
        match verify_with(rule, id, &before, &after, solved, &target) {
            Ok(()) => return Vec::new(),
            Err(detail) => failure = detail,
        }
    }
    vec![format!(
        "theory card '{id}': example does not verify: {failure}"
    )]
}
fn solve_for(rule: &CompiledRule, before: &Expr) -> Vec<Solution> {
    let spec = rule.spec();
    let symbols: Vec<SymbolId> = before.free_symbols().into_iter().collect();
    let mut options = vec![Opts::new(), Opts::new().with_allow_complex(true)];
    for method in &spec.methods {
        options.push(Opts::new().with_method(*method).with_allow_complex(true));
        if let Some(target) = symbols.last() {
            options.push(
                Opts::new()
                    .with_method(*method)
                    .with_target_var(target.clone()),
            );
        }
        if symbols.len() > 2 {
            options.push(
                Opts::new()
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
#[allow(clippy::too_many_lines)]
fn verify_with(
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
    let mut obligation = obligation_for(rule, &env)?;
    if let Obligation::OdeCheck { form } = obligation
        && let Some(Answer::Ode(solution)) = answer
        && solution.form != form
    {
        obligation = Obligation::OdeCheck {
            form: solution.form,
        };
    }
    if matches!(obligation, Obligation::RootIsolation { .. }) && after != before {
        return Err(String::from(
            "root-isolation examples must replay the solved equation verbatim",
        ));
    }
    let context = VerificationContext {
        original_problem: before,
        target_var: target.as_ref(),
        target_vars: &target_vars,
        active_domain: domain,
        answer,
    };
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
        | IdentityProof
        | ImplicationStep
        | IntervalSignProof
        | ParametricCaseSplit
        | SystemEquivStep
        | SystemSubstitution
        | DerivativeCheck
        | AntiderivativeCheck
        | LimitCheck
        | DefiniteIntegralCheck
        | AreaCheck
        | CombinatoricsCheck
        | ConicCheck
        | FunctionAnalysisCheck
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
        K::SeriesCheck => Obligation::SeriesCheck {
            kind: parse_series_kind(&spec.series_kind),
        },
        K::OdeCheck => Obligation::OdeCheck {
            form: parse_ode_form(&spec.ode_form),
        },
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
string_variants!(parse_series_kind, SeriesCheckKind, SeriesCheckKind::FiniteDirect,
    "telescoping" => Telescoping | "geometric_sum" => GeometricSum
    | "convergence_test" => ConvergenceTest | "power_radius_and_interval" => PowerRadiusAndInterval);
string_variants!(parse_ode_form, OdeForm, OdeForm::Explicit,
    "implicit" => Implicit | "particular" => Particular);
