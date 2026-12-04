//! M2-01 contract tests for promoted nodes, intervals, guards and reports.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, BaseSet, Bound, BranchReport, Completeness, Condition, ConditionalBranch, Confidence,
    Constraint, CoreNode, CoreNodeType, Domain, Endpoint, Expr, FuncKind, Guard, InjectiveKind,
    Interval, MAX_CONDITIONAL_BRANCHES, MAX_EXPR_NODES, MathConst, MethodId, Obligation, Opts,
    PhaseId, RelOp, Report, RuleId, StepReport, SymbolId, TopicId, VerifyFailure, to_core_node,
    to_expr,
};

#[rustfmt::skip]
mod contract {
    use std::collections::BTreeMap;
    use super::*;

    fn leaf(kind: CoreNodeType, value: &str) -> CoreNode { CoreNode::leaf(kind, value) }
    fn branch(kind: CoreNodeType, children: Vec<CoreNode>) -> CoreNode { CoreNode::branch(kind, children) }
    fn num(value: &str) -> CoreNode { leaf(CoreNodeType::Constant, value) }
    fn sym(name: &str) -> CoreNode { leaf(CoreNodeType::Variable, name) }
    fn eq(left: CoreNode, right: CoreNode) -> CoreNode { branch(CoreNodeType::Equals, vec![left, right]) }
    fn proved() -> StepReport { StepReport::new(0, RuleId::new("test"), Some(Confidence::Proved)) }

    #[test] fn root_promotes_with_degree_first() {
        let node = branch(CoreNodeType::Root, vec![num("3"), num("27")]);
        let expr = to_expr(&node).unwrap();
        assert_eq!(expr, Expr::root(Expr::int(3), Expr::int(27)));
        assert_eq!(to_core_node(&expr), node);
    }

    #[test] fn ln_promotes_to_typed_function() {
        let node = branch(CoreNodeType::Ln, vec![sym("x")]);
        assert_eq!(to_expr(&node).unwrap(), Expr::ln(Expr::sym("x")));
        assert_eq!(to_core_node(&Expr::ln(Expr::sym("x"))), node);
    }

    #[test] fn log10_promotes_to_typed_function() {
        let node = branch(CoreNodeType::Log10, vec![num("1000")]);
        assert_eq!(to_expr(&node).unwrap(), Expr::log10(Expr::int(1000)));
        assert_eq!(to_core_node(&Expr::log10(Expr::int(1000))), node);
    }

    #[test] fn log_keeps_argument_then_base() {
        let node = branch(CoreNodeType::Log, vec![num("8"), num("2")]);
        let expr = to_expr(&node).unwrap();
        assert_eq!(expr, Expr::log(Expr::int(8), Expr::int(2)));
        match &expr {
            Expr::Func(FuncKind::Log, args) => assert_eq!(args, &vec![Expr::int(8), Expr::int(2)]),
            other => panic!("unexpected log expr: {other:?}"),
        }
        assert_eq!(to_core_node(&expr), node);
    }

    #[test] fn exp_is_canonical_power_of_e() {
        let node = branch(CoreNodeType::Exp, vec![sym("x")]);
        let expr = to_expr(&node).unwrap();
        assert_eq!(expr, Expr::pow(Expr::constant(MathConst::E), Expr::sym("x")));
        assert_eq!(to_expr(&to_core_node(&expr)).unwrap(), expr);
    }

    #[test] fn system_promotes_and_roundtrips() {
        let node = branch(CoreNodeType::System, vec![
            eq(branch(CoreNodeType::Add, vec![sym("x"), sym("y")]), num("3")),
            eq(branch(CoreNodeType::Subtract, vec![sym("x"), sym("y")]), num("1")),
        ]);
        let expr = to_expr(&node).unwrap();
        assert!(matches!(expr, Expr::System(_)));
        let wired = to_core_node(&expr);
        assert_eq!(wired.kind, CoreNodeType::System);
        assert_eq!(to_expr(&wired).unwrap(), expr);
    }

    #[test] fn ord_places_system_between_rel_and_opaque() {
        let rel = Expr::rel(RelOp::Eq, Expr::int(1), Expr::int(1));
        let system = Expr::system(vec![rel.clone()]);
        let opaque = Expr::opaque(leaf(CoreNodeType::Sin, "x"));
        assert!(rel < system);
        assert!(system < opaque);
    }

    #[test] fn func_kind_order_is_pinned() {
        assert!(FuncKind::Sqrt < FuncKind::Abs);
        assert!(FuncKind::Abs < FuncKind::Root);
        assert!(FuncKind::Root < FuncKind::Ln);
        assert!(FuncKind::Ln < FuncKind::Log10);
        assert!(FuncKind::Log10 < FuncKind::Log);
    }

    #[test] fn interval_rejects_positive_infinity_as_lower() { assert!(Interval::new(Bound::pos_inf(), Bound::closed(Expr::int(1))).is_err()); }
    #[test] fn interval_rejects_negative_infinity_as_upper() { assert!(Interval::new(Bound::neg_inf(), Bound::neg_inf()).is_err()); }

    #[test] fn interval_all_reals_endpoints() {
        let interval = Interval::all_reals();
        assert_eq!(interval.lower().endpoint(), &Endpoint::NegInf);
        assert_eq!(interval.upper().endpoint(), &Endpoint::PosInf);
        assert!(!interval.lower().is_inclusive());
        assert!(!interval.upper().is_inclusive());
        assert_eq!(interval.to_string(), "(-inf, +inf)");
    }

    #[test] fn interval_point_is_closed_and_displayed() {
        let interval = Interval::point(Expr::int(2));
        assert_eq!(interval.lower(), &Bound::closed(Expr::int(2)));
        assert_eq!(interval.upper(), &Bound::closed(Expr::int(2)));
        assert_eq!(interval.to_string(), "[2, 2]");
    }

    #[test] fn interval_open_and_closed_bounds() {
        assert!(!Bound::open(Expr::int(1)).is_inclusive());
        assert!(Bound::closed(Expr::int(1)).is_inclusive());
    }

    #[test] fn condition_deduplicates_and_sorts_guards() {
        let a = Guard::positive(Expr::sym("a"));
        let b = Guard::non_zero(Expr::sym("b"));
        let condition = Condition::from_guards(vec![b.clone(), a.clone(), a.clone()]);
        assert_eq!(condition.guards().len(), 2);
        let ordered = condition.guards().iter().cloned().collect::<Vec<_>>();
        let reordered = Condition::from_guards(vec![a, b]).guards().iter().cloned().collect::<Vec<_>>();
        assert_eq!(ordered, reordered);
    }

    #[test] fn empty_condition_is_true() {
        let condition = Condition::empty();
        assert!(condition.is_empty());
        assert_eq!(condition, Condition::default());
        assert_eq!(condition.to_string(), "true");
    }

    #[test] fn guard_display_and_getters() {
        let guard = Guard::new(RelOp::Gt, Expr::sym("a"));
        assert_eq!(guard.op(), RelOp::Gt);
        assert_eq!(guard.lhs(), &Expr::sym("a"));
        assert_eq!(guard.to_string(), "a > 0");
    }

    #[test] fn guard_constructors_set_expected_operators() {
        let expr = Expr::sym("a");
        assert_eq!(Guard::zero(expr.clone()).op(), RelOp::Eq);
        assert_eq!(Guard::non_zero(expr.clone()).op(), RelOp::Neq);
        assert_eq!(Guard::positive(expr.clone()).op(), RelOp::Gt);
        assert_eq!(Guard::negative(expr.clone()).op(), RelOp::Lt);
        assert_eq!(Guard::non_negative(expr).op(), RelOp::Ge);
    }

    #[test] fn conditional_branch_boxes_answer() {
        let branch = ConditionalBranch::new(
            Condition::empty(), Vec::new(), Answer::NoSolution { base_set: BaseSet::Real },
            Domain::real(), Confidence::Proved,
        );
        assert!(matches!(*branch.answer, Answer::NoSolution { .. }));
        assert!(branch.condition.is_empty());
    }

    #[test] fn branch_report_new_and_failure() {
        let report = BranchReport::new(3, vec![StepReport::failed(0, RuleId::new("r"))], Vec::new());
        assert_eq!(report.branch_index, 3);
        assert!(!report.passed());
    }

    #[test] fn report_new_has_no_branches() {
        let report = Report::new(vec![proved()], Vec::new());
        assert!(report.branch_reports.is_empty());
        assert!(report.passed());
    }

    #[test] fn report_fails_when_branch_fails() {
        let branch = BranchReport::new(0, vec![StepReport::failed(0, RuleId::new("r"))], Vec::new());
        let report = Report::with_branches(vec![proved()], vec![branch], Vec::new());
        assert!(!report.passed());
        assert_eq!(report.overall_confidence(), None);
    }

    #[test] fn report_confidence_includes_branch_steps() {
        let branch = BranchReport::new(0, vec![proved()], Vec::new());
        let report = Report::with_branches(Vec::new(), vec![branch], Vec::new());
        assert!(report.passed());
        assert_eq!(report.overall_confidence(), Some(Confidence::Proved));
    }

    #[test] fn report_fails_on_branch_cross_step_failure() {
        let branch = BranchReport::new(0, vec![proved()], vec![VerifyFailure::ParametricPartitionIncomplete]);
        assert!(!Report::with_branches(Vec::new(), vec![branch], Vec::new()).passed());
    }

    #[test] fn opts_system_vars_builder() {
        let opts = Opts::new();
        assert!(opts.system_vars().is_none());
        let vars = vec![SymbolId::new("x"), SymbolId::new("y")];
        assert_eq!(opts.with_system_vars(vars.clone()).system_vars(), Some(vars.as_slice()));
    }

    #[test] fn constraint_negative_and_zero_constructors() {
        assert_eq!(Constraint::negative(Expr::sym("a")), Constraint::Negative(Expr::sym("a")));
        assert_eq!(Constraint::zero(Expr::sym("a")), Constraint::Zero(Expr::sym("a")));
    }

    #[test] fn node_count_counts_leaves_and_branches() {
        assert_eq!(Expr::int(1).node_count(), 1);
        assert_eq!(Expr::add(vec![Expr::int(1), Expr::int(2)]).node_count(), 3);
        let system = Expr::system(vec![Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::int(1))]);
        assert_eq!(system.node_count(), 4);
        assert_eq!(MAX_EXPR_NODES, 4_096);
    }

    #[test] fn system_free_symbols_and_depth() {
        let system = Expr::system(vec![Expr::rel(
            RelOp::Eq, Expr::add(vec![Expr::sym("x"), Expr::sym("y")]), Expr::int(3),
        )]);
        let names = system.free_symbols().into_iter().map(|symbol| symbol.as_str().to_owned()).collect::<Vec<_>>();
        assert_eq!(names, vec!["x".to_owned(), "y".to_owned()]);
        assert_eq!(system.depth(), 4);
    }

    #[test] fn system_contains_opaque_recurses() {
        let clean = Expr::system(vec![Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::int(1))]);
        assert!(!clean.contains_opaque());
        assert!(Expr::system(vec![Expr::opaque(leaf(CoreNodeType::Sin, "x"))]).contains_opaque());
    }

    #[test] fn new_functions_display_deterministically() {
        assert_eq!(Expr::root(Expr::int(3), Expr::int(27)).to_string(), "root(3,27)");
        assert_eq!(Expr::ln(Expr::sym("x")).to_string(), "ln(x)");
        assert_eq!(Expr::log10(Expr::int(1000)).to_string(), "log10(1000)");
        assert_eq!(Expr::log(Expr::int(8), Expr::int(2)).to_string(), "log(8,2)");
    }

    #[test] fn interval_set_answer_carries_var_and_intervals() {
        let answer = Answer::IntervalSet { var: SymbolId::new("x"), intervals: vec![Interval::point(Expr::int(2))] };
        match answer {
            Answer::IntervalSet { var, intervals } => {
                assert_eq!(var.as_str(), "x");
                assert_eq!(intervals, vec![Interval::point(Expr::int(2))]);
            }
            other => panic!("unexpected answer: {other:?}"),
        }
    }

    #[test] fn system_solution_answer_keeps_assignments() {
        let mut assignments = BTreeMap::new();
        assignments.insert(SymbolId::new("x"), Expr::int(1));
        let answer = Answer::SystemSolution {
            assignments: assignments.clone(), free_vars: vec![SymbolId::new("y")],
            completeness: Completeness::Complete,
        };
        match answer {
            Answer::SystemSolution { assignments: got, free_vars, completeness } => {
                assert_eq!(got, assignments);
                assert_eq!(free_vars, vec![SymbolId::new("y")]);
                assert_eq!(completeness, Completeness::Complete);
            }
            other => panic!("unexpected answer: {other:?}"),
        }
    }

    #[test] fn conditional_answer_holds_flat_branches() {
        let branch = ConditionalBranch::new(
            Condition::from_guards(vec![Guard::non_zero(Expr::sym("a"))]), Vec::new(),
            Answer::Identity(Domain::real()), Domain::real(), Confidence::Proved,
        );
        let answer = Answer::Conditional { branches: vec![branch] };
        match answer {
            Answer::Conditional { branches } => assert_eq!(branches.len(), 1),
            other => panic!("unexpected answer: {other:?}"),
        }
    }

    #[test] fn all_eight_m2_obligations_exist() {
        let obligations = [
            Obligation::InequalityPreserved { scale: None, flipped: true }, Obligation::ImplicationStep,
            Obligation::ApplyInjective { kind: InjectiveKind::ExpSameBase },
            Obligation::DomainFilter { discarded: vec![Expr::int(1)] }, Obligation::IntervalSignProof,
            Obligation::ParametricCaseSplit, Obligation::SystemEquivStep, Obligation::SystemSubstitution,
        ];
        assert_eq!(obligations.len(), 8);
    }

    #[test] fn all_ten_m2_verify_failures_exist() {
        let failures = vec![
            VerifyFailure::InequalityDirectionInvalid, VerifyFailure::IntervalSignMismatch,
            VerifyFailure::UnfilteredImplication, VerifyFailure::ExtraneousRootKept(Expr::int(1)),
            VerifyFailure::ValidRootDiscarded(Expr::int(2)), VerifyFailure::ParametricPartitionIncomplete,
            VerifyFailure::ParametricBranchInvalid { branch_index: 1 },
            VerifyFailure::SystemResidualNonZero { equation_index: 2 }, VerifyFailure::SystemRankMismatch,
            VerifyFailure::BudgetExceeded("expr_node_budget_exceeded"),
        ];
        assert_eq!(failures.len(), 10);
    }

    #[test] fn m2_vocabularies_are_populated() {
        assert_ne!(TopicId::Inequalities, TopicId::LinearSystems);
        assert_ne!(MethodId::SystemGaussian, MethodId::SystemParametric);
        assert_ne!(PhaseId::BuildSignChart, PhaseId::BackSubstitute);
        assert_eq!(MAX_CONDITIONAL_BRANCHES, 16);
    }

    #[test] fn solve_populates_target_vars() {
        let solution = math_core::solve(&Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::int(2)), &Opts::new()).unwrap();
        assert_eq!(solution.target_vars, vec![SymbolId::new("x")]);
        for alternative in &solution.alternatives {
            assert_eq!(alternative.target_vars, vec![SymbolId::new("x")]);
        }
    }

    #[test] fn arithmetic_solution_has_no_target_vars() {
        assert!(math_core::solve(&Expr::int(2), &Opts::new()).unwrap().target_vars.is_empty());
    }

    #[test] fn report_cross_step_failure_clears_confidence() {
        let step = StepReport::new(0, RuleId::new("r"), Some(Confidence::Proved));
        let report = Report::new(vec![step], vec![VerifyFailure::VietaMismatch]);
        assert!(!report.passed());
        assert_eq!(report.overall_confidence(), None);
    }

    #[test] fn empty_branch_report_does_not_pass() {
        let empty = BranchReport::new(0, Vec::new(), Vec::new());
        assert!(!empty.passed());
        let report = Report::with_branches(Vec::new(), vec![empty], Vec::new());
        assert!(!report.passed());
        assert_eq!(report.overall_confidence(), None);
    }

    #[test] fn fixture_solution_has_empty_target_vars() {
        let solution = math_core::verify::fixtures::solution(
            Expr::int(1), MethodId::ArithmeticStandard, Vec::new(), Answer::Expr(Expr::int(1)),
            Vec::new(), Domain::real(),
        );
        assert!(solution.target_vars.is_empty());
        let _ = math_core::verify::fixtures::root(Expr::int(1), 1);
    }
}
