//! End-to-end coverage for the M1 quadratic-equation rule pack.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Confidence, Domain, Expr, FuncKind, MethodId, Obligation, Opts, PhaseId,
    Solution, SymbolId, TopicId,
};
use math_core::rules::{CompiledRule, RuleRegistry};
use math_core::{parse_protocol, solve, to_expr, verify};

#[rustfmt::skip]
mod helpers {
    use super::*;
    pub fn expr(input: &str) -> Expr { to_expr(&parse_protocol(input).unwrap()).unwrap() }
    pub fn target(name: &Option<String>) -> Option<SymbolId> { name.as_deref().map(SymbolId::new) }
    pub fn registry() -> RuleRegistry { RuleRegistry::builtin().unwrap() }
    pub fn rule<'a>(registry: &'a RuleRegistry, id: &str) -> &'a CompiledRule { registry.get(id).unwrap() }
    pub fn apply(rule: &CompiledRule, input: &str, target_name: &Option<String>) -> Vec<Expr> {
        let target = target(target_name);
        rule.rewrite_once(&expr(input), target.as_ref(), &Domain::real()).unwrap()
    }
    pub fn roots_of(answer: &Answer) -> Vec<(Expr, u8)> {
        match answer {
            Answer::RootSet { roots, .. } => roots.iter().map(|root| (root.expr.clone(), root.multiplicity)).collect(),
            _ => Vec::new(),
        }
    }
    pub fn roots(solution: &Solution) -> Vec<(Expr, u8)> { roots_of(&solution.answer) }
    pub fn solve_ok(input: &str) -> Solution {
        let solution = solve(&expr(input), &Opts::default()).unwrap();
        assert!(verify(&solution).passed(), "{input}");
        solution
    }
    pub fn sqrt(radicand: i64) -> Expr { Expr::func(FuncKind::Sqrt, vec![Expr::int(radicand)]) }
    pub fn neg(inner: Expr) -> Expr { Expr::mul(vec![Expr::int(-1), inner]) }
    pub fn check_matrix(registry: &RuleRegistry, id: &str) {
        let rule = rule(registry, id);
        for case in &rule.spec().tests.positive {
            let results = apply(rule, &case.input, &case.target);
            assert!(results.contains(&expr(&case.expected_after)), "{id} positive {} => {results:?}", case.input);
        }
        for case in &rule.spec().tests.negative {
            assert!(apply(rule, &case.input, &case.target).is_empty(), "{id} negative {}", case.input);
        }
        for case in &rule.spec().tests.domain_boundary {
            let applicable = !apply(rule, &case.input, &case.target).is_empty();
            assert_eq!(applicable, case.expected_applicable, "{id} {}", case.input);
        }
    }
    pub fn assert_roots(input: &str, expected: &[(Expr, u8)]) {
        let solution = solve_ok(input);
        assert_eq!(roots(&solution), expected.to_vec(), "{input}");
        assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    }
    pub fn assert_factorable(input: &str) {
        let solution = solve_ok(input);
        assert_eq!(solution.method, MethodId::QuadraticFactoring, "{input}");
        assert_eq!(solution.confidence, Confidence::Proved, "{input}");
        assert_eq!(solution.alternatives.len(), 3, "{input}");
        assert_eq!(solution.alternatives[0].method, MethodId::QuadraticFormula, "{input}");
        assert_eq!(solution.alternatives[1].method, MethodId::QuadraticVieta, "{input}");
        assert_eq!(
            solution.alternatives[2].method,
            MethodId::QuadraticCompletingSquare,
            "{input}"
        );
        assert!(solution.alternatives.iter().all(|alt| alt.answer == solution.answer), "{input}");
    }
    pub fn assert_formula(input: &str, expected: &[(Expr, u8)]) {
        let solution = solve_ok(input);
        assert_eq!(solution.method, MethodId::QuadraticFormula, "{input}");
        assert_eq!(solution.confidence, Confidence::Proved, "{input}");
        assert_eq!(solution.alternatives.len(), 1, "{input}");
        assert_eq!(
            solution.alternatives[0].method,
            MethodId::QuadraticCompletingSquare,
            "{input}"
        );
        assert_eq!(roots(&solution), expected.to_vec(), "{input}");
    }
    pub fn assert_double_root(input: &str, root: Expr) {
        let solution = solve_ok(input);
        assert_eq!(roots(&solution), vec![(root.clone(), 2)], "{input}");
        assert_eq!(solution.confidence, Confidence::Proved, "{input}");
        assert_eq!(solution.alternatives.len(), 3, "{input}");
        assert_eq!(roots_of(&solution.alternatives[0].answer), vec![(root, 2)], "{input}");
    }
    pub fn assert_no_solution(input: &str) {
        let solution = solve_ok(input);
        assert_eq!(solution.answer, Answer::NoSolution { base_set: BaseSet::Real }, "{input}");
        assert_eq!(solution.confidence, Confidence::Proved, "{input}");
        assert!(matches!(solution.steps.last().map(|step| &step.obligation), Some(Obligation::NoSolutionProof)));
    }
    pub fn assert_rule_contract(id: &str) {
        let registry = registry();
        let rule = rule(&registry, id);
        assert_eq!(rule.spec().topic, TopicId::QuadraticEquations, "{id}");
        assert!(!rule.spec().methods.is_empty(), "{id}");
        assert!(!rule.spec().tests.positive.is_empty(), "{id}");
        assert!(!rule.spec().tests.negative.is_empty(), "{id}");
        assert!(!rule.spec().tests.domain_boundary.is_empty(), "{id}");
        assert!(!rule.spec().explain_key.is_empty(), "{id}");
    }
    pub fn assert_kernel_contract(id: &str) {
        let registry = registry();
        let rule = rule(&registry, id);
        assert!(rule.is_kernel(), "{id}");
        assert!(rule.spec().kernel.is_some(), "{id}");
        assert!(rule.pattern().is_none(), "{id}");
    }
    pub fn assert_declarative_contract(id: &str) {
        let registry = registry();
        let rule = rule(&registry, id);
        assert!(!rule.is_kernel(), "{id}");
        assert!(rule.pattern().is_some(), "{id}");
    }
    pub fn assert_phase(id: &str, phase: PhaseId) { assert_eq!(rule(&registry(), id).spec().phase, phase, "{id}"); }
    pub fn check_kernel_positives(registry: &RuleRegistry, id: &str) {
        let rule = rule(registry, id);
        assert!(rule.is_kernel(), "{id}");
        for case in &rule.spec().tests.positive {
            assert!(verify(&solve_ok(&case.input)).passed(), "{id} positive {}", case.input);
        }
    }
}
use helpers::*;
#[rustfmt::skip]
macro_rules! contract_suite {
    ($(($name:ident, $id:literal)),+ $(,)?) => { $(#[test] fn $name() { assert_rule_contract($id); })+ };
}
#[rustfmt::skip]
macro_rules! factorable_suite {
    ($(($name:ident, $input:literal)),+ $(,)?) => { $(#[test] fn $name() { assert_factorable($input); })+ };
}
#[rustfmt::skip]
macro_rules! roots_suite {
    ($(($name:ident, $input:literal, [$($root:expr => $mult:expr),+])),+ $(,)?) => {
        $(#[test] fn $name() { assert_roots($input, &[$(($root, $mult)),+]); })+
    };
}
#[rustfmt::skip]
macro_rules! formula_suite {
    ($(($name:ident, $input:literal, [$($root:expr => $mult:expr),+])),+ $(,)?) => {
        $(#[test] fn $name() { assert_formula($input, &[$(($root, $mult)),+]); })+
    };
}
#[rustfmt::skip]
macro_rules! double_suite {
    ($(($name:ident, $input:literal, $root:expr)),+ $(,)?) => { $(#[test] fn $name() { assert_double_root($input, $root); })+ };
}
#[rustfmt::skip]
macro_rules! no_solution_suite {
    ($(($name:ident, $input:literal)),+ $(,)?) => { $(#[test] fn $name() { assert_no_solution($input); })+ };
}
#[rustfmt::skip]
macro_rules! phase_suite {
    ($(($name:ident, $id:literal, $phase:expr)),+ $(,)?) => { $(#[test] fn $name() { assert_phase($id, $phase); })+ };
}
#[rustfmt::skip]
mod cases {
    use super::*;
    contract_suite!(
        (quad_standard_form_contract, "quad_standard_form"), (quad_degenerate_linear_contract, "quad_degenerate_linear"),
        (quad_discriminant_contract, "quad_discriminant"), (quad_formula_two_real_contract, "quad_formula_two_real"),
        (quad_formula_double_root_contract, "quad_formula_double_root"), (quad_no_real_roots_contract, "quad_no_real_roots"),
        (quad_factor_rational_contract, "quad_factor_rational"), (quad_zero_product_contract, "quad_zero_product"),
        (quad_vieta_monic_contract, "quad_vieta_monic"), (quad_complete_square_step_contract, "quad_complete_square_step"),
        (quad_complete_square_solve_contract, "quad_complete_square_solve"), (quad_complete_square_no_real_contract, "quad_complete_square_no_real"),
    );
    #[test] fn quad_standard_form_matrix() { check_matrix(&registry(), "quad_standard_form"); }
    #[test] fn quad_degenerate_linear_matrix() { check_matrix(&registry(), "quad_degenerate_linear"); }
    factorable_suite!(
        (factorable_standard, "{x^2-5x+6=0}"), (factorable_leading_two, "{2x^2+3x-2=0}"),
        (factorable_difference, "{x^2-4=0}"), (factorable_six, "{6x^2-x-2=0}"),
        (factorable_perfect_square, "{x^2-2x+1=0}"), (factorable_negative_roots, "{x^2+5x+6=0}"),
        (factorable_scaled_difference, "{2x^2-8=0}"), (factorable_large, "{x^2+7x+12=0}"),
    );
    roots_suite!(
        (factorable_standard_roots, "{x^2-5x+6=0}", [Expr::int(2) => 1, Expr::int(3) => 1]),
        (factorable_leading_two_roots, "{2x^2+3x-2=0}", [Expr::int(-2) => 1, Expr::rat(1, 2) => 1]),
        (factorable_difference_roots, "{x^2-4=0}", [Expr::int(-2) => 1, Expr::int(2) => 1]),
        (factorable_six_roots, "{6x^2-x-2=0}", [Expr::rat(-1, 2) => 1, Expr::rat(2, 3) => 1]),
        (factorable_perfect_square_roots, "{x^2-2x+1=0}", [Expr::int(1) => 2]),
        (factorable_negative_roots_roots, "{x^2+5x+6=0}", [Expr::int(-3) => 1, Expr::int(-2) => 1]),
        (factorable_scaled_difference_roots, "{2x^2-8=0}", [Expr::int(-2) => 1, Expr::int(2) => 1]),
        (factorable_large_roots, "{x^2+7x+12=0}", [Expr::int(-4) => 1, Expr::int(-3) => 1]),
    );
    double_suite!(
        (double_root_integer, "{x^2-6x+9=0}", Expr::int(3)),
        (double_root_rational, "{4x^2+4x+1=0}", Expr::rat(-1, 2)),
        (double_root_scaled_square, "{9x^2-6x+1=0}", Expr::rat(1, 3)),
    );
    roots_suite!(
        (double_root_integer_roots, "{x^2-6x+9=0}", [Expr::int(3) => 2]),
        (double_root_rational_roots, "{4x^2+4x+1=0}", [Expr::rat(-1, 2) => 2]),
        (double_root_scaled_square_roots, "{9x^2-6x+1=0}", [Expr::rat(1, 3) => 2]),
    );
    formula_suite!(
        (irrational_sqrt_two, "{x^2-2x-1=0}",
            [Expr::add(vec![Expr::int(1), neg(sqrt(2))]) => 1, Expr::add(vec![Expr::int(1), sqrt(2)]) => 1]),
        (irrational_sqrt_five, "{x^2-x-1=0}",
            [Expr::add(vec![Expr::rat(1, 2), Expr::mul(vec![Expr::rat(-1, 2), sqrt(5)])]) => 1,
             Expr::add(vec![Expr::rat(1, 2), Expr::mul(vec![Expr::rat(1, 2), sqrt(5)])]) => 1]),
        (irrational_scaled, "{2x^2-4x-1=0}",
            [Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::rat(-1, 2), sqrt(6)])]) => 1,
             Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::rat(1, 2), sqrt(6)])]) => 1]),
        (irrational_shifted, "{x^2+2x-1=0}",
            [Expr::add(vec![Expr::int(-1), neg(sqrt(2))]) => 1, Expr::add(vec![Expr::int(-1), sqrt(2)]) => 1]),
    );
    no_solution_suite!(
        (no_solution_unit, "{x^2+1=0}"), (no_solution_shifted, "{x^2+2x+5=0}"), (no_solution_scaled, "{2x^2-2x+3=0}"),
    );
    roots_suite!(
        (nonstandard_moved, "{x^2=5x-6}", [Expr::int(2) => 1, Expr::int(3) => 1]),
        (nonstandard_factored, "{(x-1)(x-2)=6}", [Expr::int(-1) => 1, Expr::int(4) => 1]),
        (degenerate_zero_leading, "{0*x^2+2x-4=0}", [Expr::int(2) => 1]),
        (nonstandard_scaled, "{2x^2=8}", [Expr::int(-2) => 1, Expr::int(2) => 1]),
        (nonstandard_sum, "{x^2+x=6}", [Expr::int(-3) => 1, Expr::int(2) => 1]),
    );
    phase_suite!(
        (standard_form_phase_is_normalize_standard_form, "quad_standard_form", PhaseId::NormalizeStandardForm),
        (degenerate_linear_phase_is_normalize_standard_form, "quad_degenerate_linear", PhaseId::NormalizeStandardForm),
        (discriminant_phase_is_compute_discriminant, "quad_discriminant", PhaseId::ComputeDiscriminant),
        (formula_two_real_phase_is_apply_formula, "quad_formula_two_real", PhaseId::ApplyQuadraticFormula),
        (formula_double_root_phase_is_apply_formula, "quad_formula_double_root", PhaseId::ApplyQuadraticFormula),
        (no_real_roots_phase_is_apply_formula, "quad_no_real_roots", PhaseId::ApplyQuadraticFormula),
        (factor_rational_phase_is_factor_quadratic, "quad_factor_rational", PhaseId::FactorQuadratic),
        (zero_product_phase_is_zero_product_split, "quad_zero_product", PhaseId::ZeroProductSplit),
    );
}
#[rustfmt::skip]
#[test] fn quadratic_registry_has_exactly_twelve_rules() { assert_eq!(registry().rules().iter().filter(|r| r.spec().topic == TopicId::QuadraticEquations).count(), 12); }
#[rustfmt::skip]
#[test] fn quadratic_rule_ids_match_the_manifest() {
    let registry = registry();
    let ids: Vec<_> = registry.rules().iter().filter(|r| r.spec().topic == TopicId::QuadraticEquations).map(|r| r.id()).collect();
    assert_eq!(ids, ["quad_degenerate_linear", "quad_standard_form", "quad_discriminant", "quad_formula_two_real", "quad_formula_double_root", "quad_no_real_roots", "quad_factor_rational", "quad_zero_product", "quad_complete_square_solve", "quad_complete_square_no_real", "quad_vieta_monic", "quad_complete_square_step"]);
}
#[rustfmt::skip]
#[test] fn quadratic_rules_cover_all_methods() {
    let registry = registry();
    let rules: Vec<_> = registry.rules().iter().filter(|r| r.spec().topic == TopicId::QuadraticEquations).collect();
    for method in [MethodId::QuadraticFormula, MethodId::QuadraticFactoring, MethodId::QuadraticVieta, MethodId::QuadraticCompletingSquare] {
        assert!(rules.iter().any(|r| r.spec().methods.contains(&method)), "{method:?}");
    }
}
#[rustfmt::skip]
#[test] fn standard_form_rule_serves_both_methods() { assert_eq!(rule(&registry(), "quad_standard_form").spec().methods.clone(), vec![MethodId::QuadraticFormula, MethodId::QuadraticFactoring]); }
#[rustfmt::skip]
#[test] fn degenerate_linear_rule_is_declarative() { assert_declarative_contract("quad_degenerate_linear"); assert_phase("quad_degenerate_linear", PhaseId::NormalizeStandardForm); }
#[rustfmt::skip]
#[test] fn algorithmic_quadratic_rules_delegate_to_kernels() {
    for id in ["quad_discriminant", "quad_formula_two_real", "quad_formula_double_root", "quad_no_real_roots", "quad_factor_rational", "quad_zero_product", "quad_vieta_monic", "quad_complete_square_step", "quad_complete_square_solve", "quad_complete_square_no_real"] { assert_kernel_contract(id); }
}
#[rustfmt::skip]
#[test] fn kernel_rule_positive_examples_solve_and_verify() {
    for id in ["quad_discriminant", "quad_formula_two_real", "quad_formula_double_root", "quad_no_real_roots", "quad_factor_rational", "quad_zero_product", "quad_vieta_monic", "quad_complete_square_step", "quad_complete_square_solve", "quad_complete_square_no_real"] { check_kernel_positives(&registry(), id); }
}
#[rustfmt::skip]
#[test] fn quadratic_explain_keys_are_unique() {
    let registry = registry();
    let mut keys: Vec<_> = registry.rules().iter().filter(|r| r.spec().topic == TopicId::QuadraticEquations).map(|r| r.spec().explain_key.clone()).collect();
    keys.sort(); keys.dedup();
    assert_eq!(keys.len(), 12);
}
#[rustfmt::skip]
#[test] fn quadratic_explain_arities_are_stable() {
    let registry = registry();
    for id in ["quad_standard_form", "quad_degenerate_linear", "quad_discriminant", "quad_formula_two_real", "quad_formula_double_root", "quad_no_real_roots", "quad_factor_rational", "quad_zero_product", "quad_vieta_monic", "quad_complete_square_step", "quad_complete_square_solve", "quad_complete_square_no_real"] {
        assert!(rule(&registry, id).spec().explain_args.is_empty(), "{id}");
    }
}
#[rustfmt::skip]
#[test] fn quadratic_rule_phases_march_towards_the_answer() {
    let registry = registry();
    let mut phases: Vec<_> = registry.rules().iter().filter(|r| r.spec().topic == TopicId::QuadraticEquations).map(|r| r.spec().phase).collect();
    phases.sort(); phases.dedup();
    assert_eq!(phases, vec![PhaseId::NormalizeStandardForm, PhaseId::ComputeDiscriminant, PhaseId::ApplyQuadraticFormula, PhaseId::FactorQuadratic, PhaseId::ZeroProductSplit, PhaseId::SolveLinearFactors, PhaseId::VerifyAnswer, PhaseId::ApplyVieta, PhaseId::CompleteSquare]);
}
#[rustfmt::skip]
#[test] fn quadratic_final_obligations_are_proofs() {
    for (input, expected) in [("{x^2-5x+6=0}", Obligation::RootIsolation { degree: 2 }), ("{x^2+1=0}", Obligation::NoSolutionProof)] {
        assert_eq!(solve_ok(input).steps.last().unwrap().obligation, expected, "{input}");
    }
}
#[rustfmt::skip]
#[test] fn factorable_examples_have_exactly_four_verified_methods() {
    for input in ["{x^2-5x+6=0}", "{2x^2+3x-2=0}", "{x^2-4=0}", "{x^2-2x+1=0}", "{6x^2-x-2=0}"] { assert_factorable(input); }
}
#[rustfmt::skip]
#[test] fn double_root_examples_have_four_verified_methods() {
    for input in ["{x^2-6x+9=0}", "{4x^2+4x+1=0}"] {
        let solution = solve_ok(input);
        assert_eq!(solution.alternatives.len(), 3, "{input}");
        assert_eq!(solution.alternatives[0].method, MethodId::QuadraticFormula, "{input}");
        assert_eq!(solution.alternatives[1].method, MethodId::QuadraticVieta, "{input}");
        assert_eq!(solution.alternatives[2].method, MethodId::QuadraticCompletingSquare, "{input}");
    }
}
#[rustfmt::skip]
#[test] fn irrational_examples_use_formula_and_completing_square() {
    for input in ["{x^2-2x-1=0}", "{x^2-x-1=0}", "{2x^2-4x-1=0}"] {
        let solution = solve_ok(input);
        assert_eq!(solution.method, MethodId::QuadraticFormula, "{input}");
        assert_eq!(solution.alternatives.len(), 1, "{input}");
        assert_eq!(solution.alternatives[0].method, MethodId::QuadraticCompletingSquare, "{input}");
    }
}
#[rustfmt::skip]
#[test] fn no_real_solution_examples_use_no_solution_proof() { for input in ["{x^2+1=0}", "{x^2+2x+5=0}"] { assert_no_solution(input); } }
#[rustfmt::skip]
#[test] fn nonstandard_forms_are_normalized_and_verified() { for input in ["{x^2=5x-6}", "{(x-1)(x-2)=6}", "{0*x^2+2x-4=0}"] { assert!(verify(&solve_ok(input)).passed(), "{input}"); } }
#[rustfmt::skip]
#[test] fn factored_nonstandard_starts_with_standard_form() { assert_eq!(solve_ok("{(x-1)(x-2)=6}").steps[0].rule.as_str(), "quad_standard_form"); }
#[rustfmt::skip]
#[test] fn degenerate_form_uses_the_linear_plan() {
    let solution = solve_ok("{0*x^2+2x-4=0}");
    assert_eq!(solution.method, MethodId::LinearStandard);
    assert!(solution.alternatives.is_empty());
    assert_eq!(roots(&solution), vec![(Expr::int(2), 1)]);
}
#[rustfmt::skip]
#[test] fn quadratic_solving_is_deterministic() { let input = "{6x^2-x-2=0}"; assert_eq!(solve(&expr(input), &Opts::default()).unwrap(), solve(&expr(input), &Opts::default()).unwrap()); }
#[rustfmt::skip]
#[test] fn quadratic_steps_chain_contiguously() {
    for input in ["{x^2-5x+6=0}", "{x^2-2x-1=0}", "{x^2+1=0}", "{x^2=5x-6}", "{(x-1)(x-2)=6}"] {
        let solution = solve_ok(input);
        for pair in solution.steps.windows(2) { assert_eq!(pair[0].after, pair[1].before, "{input}"); }
    }
}
#[rustfmt::skip]
#[test] fn quadratic_alternatives_are_independently_verified() {
    for input in ["{x^2-5x+6=0}", "{2x^2+3x-2=0}", "{x^2-6x+9=0}"] {
        let solution = solve_ok(input);
        assert_eq!(solution.alternatives.len(), 3, "{input}");
        assert!(solution.alternatives.iter().all(|alt| alt.answer == solution.answer), "{input}");
    }
}
#[rustfmt::skip]
#[test] fn quadratic_domains_are_real_and_unconstrained() {
    for input in ["{x^2-5x+6=0}", "{x^2-2x-1=0}", "{x^2+1=0}", "{x^2=5x-6}"] { assert_eq!(solve_ok(input).domain, Domain::real(), "{input}"); }
}
#[rustfmt::skip]
#[test] fn forced_factoring_and_formula_methods_are_respected() {
    for method in [MethodId::QuadraticFactoring, MethodId::QuadraticFormula] {
        let solution = solve(&expr("{x^2-5x+6=0}"), &Opts::new().with_method(method)).unwrap();
        assert_eq!(solution.method, method);
        assert!(verify(&solution).passed());
    }
}
