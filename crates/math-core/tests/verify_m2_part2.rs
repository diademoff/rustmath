#[rustfmt::skip]
mod all {
//! Adversarial coverage for M2 verification part 2.
#![allow(dead_code, unused_imports, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::too_many_lines, clippy::replace_box)]
use std::collections::BTreeMap;
use math_core::ast::{
    Answer, BaseSet, Bound, Condition, ConditionalBranch, Constraint, Domain, Expr, Guard,
    Interval, MethodId, Obligation, RelOp, Solution, Step, SymbolId, VerifyFailure,
};
use math_core::verify::{fixtures, verify};
fn i(value: i64) -> Expr { Expr::int(value) }
fn s(name: &str) -> Expr { Expr::sym(name) }
fn x() -> Expr { s("x") }
fn y() -> Expr { s("y") }
fn zz() -> Expr { s("z") }
fn a() -> Expr { s("a") }
fn b() -> Expr { s("b") }
fn c() -> Expr { s("c") }
fn add(items: Vec<Expr>) -> Expr { Expr::add(items) }
fn mul(items: Vec<Expr>) -> Expr { Expr::mul(items) }
fn pow(base: Expr, exponent: Expr) -> Expr { Expr::pow(base, exponent) }
fn eq(left: Expr, right: Expr) -> Expr { Expr::rel(RelOp::Eq, left, right) }
fn lt(left: Expr, right: Expr) -> Expr { Expr::rel(RelOp::Lt, left, right) }
fn gt(left: Expr, right: Expr) -> Expr { Expr::rel(RelOp::Gt, left, right) }
fn ge(left: Expr, right: Expr) -> Expr { Expr::rel(RelOp::Ge, left, right) }
fn sqrt(inner: Expr) -> Expr { Expr::func(math_core::ast::FuncKind::Sqrt, vec![inner]) }
fn gz(expr: Expr) -> Guard { Guard::zero(expr) }
fn gp(expr: Expr) -> Guard { Guard::positive(expr) }
fn gn(expr: Expr) -> Guard { Guard::negative(expr) }
fn gne(expr: Expr) -> Guard { Guard::non_zero(expr) }
fn gnn(expr: Expr) -> Guard { Guard::non_negative(expr) }
fn cond(guards: Vec<Guard>) -> Condition { Condition::from_guards(guards) }
fn dm(constraints: Vec<Constraint>) -> Domain {
    let mut domain = Domain::real();
    for constraint in constraints { domain.insert(constraint); }
    domain
}
fn zc(expr: Expr) -> Constraint { Constraint::zero(expr) }
fn nz(expr: Expr) -> Constraint { Constraint::non_zero(expr) }
fn pos(expr: Expr) -> Constraint { Constraint::positive(expr) }
fn neg(expr: Expr) -> Constraint { Constraint::negative(expr) }
fn nn(expr: Expr) -> Constraint { Constraint::non_negative(expr) }
fn step(problem: &Expr) -> Step {
    let obligation = match problem {
        Expr::Rel(RelOp::Eq, _, _) => Obligation::EqAddSub,
        Expr::System(_) => Obligation::SystemSubstitution,
        _ => Obligation::InequalityPreserved { scale: None, flipped: false },
    };
    fixtures::conclusion("test", problem.clone(), problem.clone(), obligation)
}
fn branch(condition: Condition, domain: Domain, answer: Answer, problem: &Expr) -> ConditionalBranch {
    let before = substitute_params(problem, &condition);
    ConditionalBranch::new(condition, vec![step(&before)], answer, domain, math_core::ast::Confidence::Proved)
}
fn substitute_params(problem: &Expr, condition: &Condition) -> Expr {
    let mut result = problem.clone();
    for guard in condition.guards() {
        if guard.op() == RelOp::Eq && let Expr::Symbol(symbol) = guard.lhs() {
            result = replace_symbol(&result, symbol, &i(0));
        }
    }
    result
}
fn replace_symbol(expr: &Expr, symbol: &SymbolId, value: &Expr) -> Expr {
    match expr {
        Expr::Symbol(name) if name == symbol => value.clone(),
        Expr::Add(items) => add(items.iter().map(|item| replace_symbol(item, symbol, value)).collect()),
        Expr::Mul(items) => mul(items.iter().map(|item| replace_symbol(item, symbol, value)).collect()),
        Expr::Pow(base, exponent) => pow(replace_symbol(base, symbol, value), replace_symbol(exponent, symbol, value)),
        Expr::Func(kind, args) => Expr::func(*kind, args.iter().map(|item| replace_symbol(item, symbol, value)).collect()),
        Expr::Rel(op, left, right) => Expr::rel(*op, replace_symbol(left, symbol, value), replace_symbol(right, symbol, value)),
        Expr::System(items) => equations(items.iter().map(|item| replace_symbol(item, symbol, value)).collect()),
        _ => expr.clone(),
    }
}
fn solution(problem: Expr, target: Vec<&str>, answer: Answer, domain: Domain) -> Solution {
    let vars = target.into_iter().map(SymbolId::new).collect::<Vec<_>>();
    let top = fixtures::step("case", problem.clone(), problem.clone(), Obligation::ParametricCaseSplit);
    let mut solution = fixtures::solution(problem, MethodId::ParametricStandard, vec![top], answer, Vec::new(), domain);
    solution.target_vars = vars;
    solution
}
fn sys_solution(problem: Expr, target: Vec<&str>, answer: Answer, domain: Domain) -> Solution {
    let vars = target.into_iter().map(SymbolId::new).collect::<Vec<_>>();
    let top = fixtures::step("sub", problem.clone(), problem.clone(), Obligation::SystemSubstitution);
    let mut solution = fixtures::solution(problem, MethodId::SystemGaussian, vec![top], answer, Vec::new(), domain);
    solution.target_vars = vars;
    solution
}
fn passed(solution: &Solution) -> bool { verify(solution).passed() }
fn failed(solution: &Solution) -> bool { !verify(solution).passed() }
fn equations(items: Vec<Expr>) -> Expr { Expr::system(items) }
fn map(entries: &[(&str, Expr)]) -> BTreeMap<SymbolId, Expr> {
    entries.iter().map(|(name, expr)| (SymbolId::new(*name), expr.clone())).collect()
}
fn root_set(roots: Vec<(Expr, u8)>) -> Answer {
    fixtures::root_set(roots.into_iter().map(|(expr, mult)| fixtures::root(expr, mult)).collect())
}
fn no_solution() -> Answer { fixtures::no_solution(BaseSet::Real) }
fn all_reals(var: &str) -> Answer { fixtures::interval_set(var, vec![Interval::all_reals()]) }
fn interval(lower: Bound, upper: Bound) -> Interval { Interval::new(lower, upper).unwrap() }
fn rays(var: &str, point: Expr) -> Answer {
    fixtures::interval_set(var, vec![
        interval(Bound::neg_inf(), Bound::open(point.clone())),
        interval(Bound::open(point), Bound::pos_inf()),
    ])
}
fn outside(var: &str, point: Expr, positive: bool) -> Answer {
    let (first, second) = if positive {
        (Bound::open(mul(vec![i(-1), point.clone()])), Bound::open(point))
    } else {
        (Bound::open(point.clone()), Bound::open(point))
    };
    fixtures::interval_set(var, vec![
        interval(Bound::neg_inf(), first),
        interval(second, Bound::pos_inf()),
    ])
}
fn disc() -> Expr { add(vec![pow(b(), i(2)), mul(vec![i(-4), a(), c()])]) }
fn quad_problem() -> Expr { eq(add(vec![mul(vec![a(), pow(x(), i(2))]), mul(vec![b(), x()]), c()]), i(0)) }
fn quad_branches() -> Vec<ConditionalBranch> {
    let problem = quad_problem();
    let d = disc();
    let linear = mul(vec![mul(vec![i(-1), c()]), pow(b(), i(-1))]);
    let double = mul(vec![mul(vec![i(-1), b()]), pow(mul(vec![i(2), a()]), i(-1))]);
    let root = |radical: Expr| mul(vec![add(vec![mul(vec![i(-1), b()]), radical]), pow(mul(vec![i(2), a()]), i(-1))]);
    vec![
        branch(cond(vec![gz(a()), gz(b()), gz(c())]), dm(vec![zc(a()), zc(b()), zc(c())]), fixtures::identity(Domain::real()), &problem),
        branch(cond(vec![gz(a()), gz(b()), gne(c())]), dm(vec![zc(a()), zc(b()), nz(c())]), no_solution(), &problem),
        branch(cond(vec![gz(a()), gne(b())]), dm(vec![zc(a()), nz(b())]), root_set(vec![(linear, 1)]), &problem),
        branch(cond(vec![gne(a()), gn(d.clone())]), dm(vec![nz(a()), neg(d.clone())]), no_solution(), &problem),
        branch(cond(vec![gne(a()), gz(d.clone())]), dm(vec![nz(a()), zc(d)]), root_set(vec![(double, 2)]), &problem),
        branch(cond(vec![gne(a()), gp(disc())]), dm(vec![nz(a()), pos(disc())]), root_set(vec![(root(sqrt(disc())), 1), (root(mul(vec![i(-1), sqrt(disc())])), 1)]), &problem),
    ]
}
fn quad_solution(branches: Vec<ConditionalBranch>) -> Solution {
    solution(quad_problem(), vec!["x"], fixtures::conditional(branches), Domain::real())
}
fn x2_problem() -> Expr { gt(pow(x(), i(2)), a()) }
fn x2_branches() -> Vec<ConditionalBranch> {
    let problem = x2_problem();
    vec![
        branch(cond(vec![gn(a())]), dm(vec![neg(a())]), all_reals("x"), &problem),
        branch(cond(vec![gz(a())]), dm(vec![zc(a())]), rays("x", i(0)), &problem),
        branch(cond(vec![gp(a())]), dm(vec![pos(a())]), outside("x", sqrt(a()), true), &problem),
    ]
}
fn x2_solution(branches: Vec<ConditionalBranch>) -> Solution {
    solution(x2_problem(), vec!["x"], fixtures::conditional(branches), Domain::real())
}
fn ax_problem() -> Expr { gt(mul(vec![a(), x()]), b()) }
fn ax_branches() -> Vec<ConditionalBranch> {
    let problem = ax_problem();
    vec![
        branch(cond(vec![gp(a())]), dm(vec![pos(a())]), fixtures::interval_set("x", vec![interval(Bound::open(mul(vec![b(), pow(a(), i(-1))])), Bound::pos_inf())]), &problem),
        branch(cond(vec![gn(a())]), dm(vec![neg(a())]), fixtures::interval_set("x", vec![interval(Bound::neg_inf(), Bound::open(mul(vec![b(), pow(a(), i(-1))]))) ]), &problem),
        branch(cond(vec![gz(a()), gn(b())]), dm(vec![zc(a()), neg(b())]), all_reals("x"), &problem),
        branch(cond(vec![gz(a()), gnn(b())]), dm(vec![zc(a()), nn(b())]), no_solution(), &problem),
    ]
}
fn ax_solution(branches: Vec<ConditionalBranch>) -> Solution {
    solution(ax_problem(), vec!["x"], fixtures::conditional(branches), Domain::real())
}
// ---- Partition recognizer -------------------------------------------------
#[test] fn accepts_six_branch_quadratic() { assert!(passed(&quad_solution(quad_branches()))); }
#[test] fn rejects_empty_partition() { assert!(failed(&quad_solution(Vec::new()))); }
#[test] fn rejects_nested_conditional() { let mut branches = quad_branches(); branches[0].answer = Box::new(fixtures::conditional(Vec::new())); assert!(failed(&quad_solution(branches))); }
#[test] fn rejects_missing_branch() { let mut branches = quad_branches(); branches.pop(); assert!(failed(&quad_solution(branches))); }
#[test] fn rejects_overlapping_branches() { let problem = quad_problem(); let branches = vec![ branch(cond(vec![gnn(a())]), dm(vec![nn(a())]), no_solution(), &problem), branch(cond(vec![Guard::new(RelOp::Le, a())]), dm(vec![nn(mul(vec![i(-1), a()]))]), no_solution(), &problem), ]; assert!(failed(&quad_solution(branches))); }
#[test] fn rejects_branch_missing_domain_guard() { let mut branches = quad_branches(); branches[5].domain = dm(vec![nz(a())]); assert!(failed(&quad_solution(branches))); }
#[test] fn accepts_branch_with_positive_domain_covering_nonzero() { let problem = eq(x(), a()); let branches = vec![ branch(cond(vec![gz(a())]), dm(vec![zc(a())]), root_set(vec![(a(), 1)]), &problem), branch(cond(vec![gne(a())]), dm(vec![pos(a())]), root_set(vec![(a(), 1)]), &problem), ]; assert!(passed(&solution(problem, vec!["x"], fixtures::conditional(branches), Domain::real()))); }
// ---- Symbolic quadratic branches -----------------------------------------
#[test] fn accepts_discriminant_zero_double_root() { assert!(passed(&quad_solution(quad_branches()))); }
#[test] fn rejects_wrong_symbolic_root() { let mut branches = quad_branches(); let d = disc(); let wrong = mul(vec![add(vec![mul(vec![i(-1), b()]), sqrt(d)]), pow(a(), i(-1))]); branches[5].answer = Box::new(root_set(vec![(wrong, 1), (mul(vec![mul(vec![i(-1), b()]), pow(mul(vec![i(2), a()]), i(-1))]), 1)])); assert!(failed(&quad_solution(branches))); }
#[test] fn rejects_wrong_double_root() { let mut branches = quad_branches(); branches[4].answer = Box::new(root_set(vec![(mul(vec![mul(vec![i(-1), b()]), pow(a(), i(-1))]), 2)])); assert!(failed(&quad_solution(branches))); }
#[test] fn rejects_no_solution_with_positive_discriminant() { let mut branches = quad_branches(); branches[5].answer = Box::new(no_solution()); assert!(failed(&quad_solution(branches))); }
#[test] fn rejects_incomplete_positive_discriminant_roots() { let mut branches = quad_branches(); branches[5].answer = Box::new(root_set(vec![(mul(vec![mul(vec![i(-1), b()]), pow(mul(vec![i(2), a()]), i(-1))]), 1)])); assert!(failed(&quad_solution(branches))); }
#[test] fn rejects_identity_for_nontrivial_equation() { let mut branches = quad_branches(); branches[2].answer = Box::new(fixtures::identity(Domain::real())); assert!(failed(&quad_solution(branches))); }
#[test] fn accepts_linear_parametric_root() { let problem = eq(add(vec![mul(vec![a(), x()]), a()]), i(0)); let branches = vec![ branch(cond(vec![gz(a())]), dm(vec![zc(a())]), fixtures::identity(Domain::real()), &problem), branch(cond(vec![gne(a())]), dm(vec![nz(a())]), root_set(vec![(mul(vec![mul(vec![i(-1), a()]), pow(a(), i(-1))]), 1)]), &problem), ]; assert!(passed(&solution(problem, vec!["x"], fixtures::conditional(branches), Domain::real()))); }
#[test] fn rejects_linear_wrong_root() { let problem = eq(add(vec![mul(vec![a(), x()]), b()]), i(0)); let branches = vec![branch(cond(vec![gne(a())]), dm(vec![nz(a())]), root_set(vec![(mul(vec![b(), pow(a(), i(-1))]), 1)]), &problem)]; assert!(failed(&solution(problem, vec!["x"], fixtures::conditional(branches), Domain::real()))); }
// ---- Parametric inequalities ---------------------------------------------
#[test] fn accepts_three_branch_x2_gt_a() { assert!(passed(&x2_solution(x2_branches()))); }
#[test] fn accepts_four_branch_ax_gt_b() { assert!(passed(&ax_solution(ax_branches()))); }
#[test] fn rejects_swapped_ax_sign_branch() { let mut branches = ax_branches(); branches[1].answer = Box::new(fixtures::interval_set("x", vec![interval(Bound::open(mul(vec![b(), pow(a(), i(-1))])), Bound::pos_inf())])); assert!(failed(&ax_solution(branches))); }
#[test] fn rejects_x2_negative_branch_all_reals_as_empty() { let mut branches = x2_branches(); branches[0].answer = Box::new(no_solution()); assert!(failed(&x2_solution(branches))); }
#[test] fn rejects_x2_zero_branch_all_reals() { let mut branches = x2_branches(); branches[1].answer = Box::new(all_reals("x")); assert!(failed(&x2_solution(branches))); }
#[test] fn rejects_x2_positive_branch_all_reals() { let mut branches = x2_branches(); branches[2].answer = Box::new(all_reals("x")); assert!(failed(&x2_solution(branches))); }
#[test] fn rejects_x2_positive_branch_inner_segment() { let mut branches = x2_branches(); branches[2].answer = Box::new(fixtures::interval_set("x", vec![interval(Bound::open(mul(vec![i(-1), sqrt(a())])), Bound::open(sqrt(a())))])); assert!(failed(&x2_solution(branches))); }
#[test] fn rejects_ax_zero_branch_all_reals_when_impossible() { let mut branches = ax_branches(); branches[3].answer = Box::new(all_reals("x")); assert!(failed(&ax_solution(branches))); }
#[test] fn rejects_ax_positive_branch_no_solution() { let mut branches = ax_branches(); branches[0].answer = Box::new(no_solution()); assert!(failed(&ax_solution(branches))); }
#[test] fn rejects_ineq_branch_missing_domain_guard() { let mut branches = x2_branches(); branches[1].domain = dm(vec![]); assert!(failed(&x2_solution(branches))); }
#[test] fn accepts_x2_nonpositive_branch_all_reals() { let mut branches = x2_branches(); branches[0].answer = Box::new(all_reals("x")); assert!(passed(&x2_solution(branches))); }
#[test] fn rejects_x2_positive_branch_wrong_endpoints() { let mut branches = x2_branches(); branches[2].answer = Box::new(fixtures::interval_set("x", vec![ interval(Bound::neg_inf(), Bound::open(mul(vec![i(-2), sqrt(a())]))), interval(Bound::open(mul(vec![i(2), sqrt(a())])), Bound::pos_inf()), ])); assert!(failed(&x2_solution(branches))); }
// ---- Systems --------------------------------------------------------------
fn system_2x2() -> Expr { equations(vec![eq(add(vec![x(), y()]), i(3)), eq(add(vec![x(), mul(vec![i(-1), y()])]), i(1))]) }
fn system_3x3() -> Expr { equations(vec![eq(add(vec![x(), y(), zz()]), i(6)), eq(add(vec![x(), mul(vec![i(-1), y()])]), i(1)), eq(add(vec![y(), mul(vec![i(-1), zz()])]), i(-2))]) }
fn system_param() -> Expr { equations(vec![eq(add(vec![mul(vec![a(), x()]), y()]), i(1)), eq(add(vec![x(), mul(vec![a(), y()])]), i(1))]) }
#[test] fn accepts_unique_2x2() { let answer = fixtures::system_solution(map(&[("x", i(2)), ("y", i(1))]), vec![]); assert!(passed(&sys_solution(system_2x2(), vec!["x", "y"], answer, Domain::real()))); }
#[test] fn accepts_unique_3x3() { let answer = fixtures::system_solution(map(&[("x", i(2)), ("y", i(1)), ("z", i(3))]), vec![]); assert!(passed(&sys_solution(system_3x3(), vec!["x", "y", "z"], answer, Domain::real()))); }
#[test] fn accepts_underdetermined_system() { let problem = equations(vec![eq(add(vec![x(), y()]), i(2)), eq(add(vec![mul(vec![i(2), x()]), mul(vec![i(2), y()])]), i(4))]); let answer = fixtures::system_solution(map(&[("x", add(vec![i(2), mul(vec![i(-1), y()])]))]), vec![SymbolId::new("y")]); assert!(passed(&sys_solution(problem, vec!["x", "y"], answer, Domain::real()))); }
#[test] fn accepts_inconsistent_no_solution() { let problem = equations(vec![eq(add(vec![x(), y()]), i(1)), eq(add(vec![x(), y()]), i(2))]); let answer = no_solution(); let mut solution = sys_solution(problem.clone(), vec!["x", "y"], answer, Domain::real()); solution.steps = vec![fixtures::step("none", problem.clone(), problem, Obligation::NoSolutionProof)]; assert!(passed(&solution)); }
#[test] fn accepts_symbolic_generic_system() { let answer = fixtures::system_solution(map(&[("x", mul(vec![i(1), pow(add(vec![a(), i(1)]), i(-1))])), ("y", pow(add(vec![a(), i(1)]), i(-1)))]), vec![]); let domain = dm(vec![nz(add(vec![a(), i(-1)])), nz(add(vec![a(), i(1)]))]); assert!(passed(&sys_solution(system_param(), vec!["x", "y"], answer, domain))); }
#[test] fn rejects_wrong_assignment_2x2() { let answer = fixtures::system_solution(map(&[("x", i(2)), ("y", i(2))]), vec![]); assert!(failed(&sys_solution(system_2x2(), vec!["x", "y"], answer, Domain::real()))); }
#[test] fn rejects_wrong_assignment_underdetermined() { let problem = equations(vec![eq(add(vec![x(), y()]), i(2)), eq(add(vec![mul(vec![i(2), x()]), mul(vec![i(2), y()])]), i(4))]); let answer = fixtures::system_solution(map(&[("x", add(vec![i(3), mul(vec![i(-1), y()])]))]), vec![SymbolId::new("y")]); assert!(failed(&sys_solution(problem, vec!["x", "y"], answer, Domain::real()))); }
#[test] fn rejects_noncanonical_free_variable() { let problem = equations(vec![eq(add(vec![x(), y()]), i(2)), eq(add(vec![mul(vec![i(2), x()]), mul(vec![i(2), y()])]), i(4))]); let answer = fixtures::system_solution(map(&[("y", add(vec![i(2), mul(vec![i(-1), x()])]))]), vec![SymbolId::new("x")]); assert!(failed(&sys_solution(problem, vec!["x", "y"], answer, Domain::real()))); }
#[test] fn rejects_no_solution_on_consistent_system() { let answer = no_solution(); assert!(failed(&sys_solution(system_2x2(), vec!["x", "y"], answer, Domain::real()))); }
#[test] fn rejects_overlapping_assignment_and_free_var() { let problem = equations(vec![eq(add(vec![x(), y()]), i(2)), eq(add(vec![mul(vec![i(2), x()]), mul(vec![i(2), y()])]), i(4))]); let answer = fixtures::system_solution(map(&[("x", add(vec![i(2), mul(vec![i(-1), y()])]))]), vec![SymbolId::new("x")]); assert!(failed(&sys_solution(problem, vec!["x", "y"], answer, Domain::real()))); }
#[test] fn rejects_missing_assignment() { let answer = fixtures::system_solution(map(&[("x", i(2))]), vec![]); assert!(failed(&sys_solution(system_2x2(), vec!["x", "y"], answer, Domain::real()))); }
#[test] fn accepts_system_equiv_scaled_rows() { let before = system_2x2(); let after = equations(vec![eq(add(vec![mul(vec![i(2), x()]), mul(vec![i(2), y()])]), i(6)), eq(add(vec![x(), mul(vec![i(-1), y()])]), i(1))]); let mut solution = sys_solution(before.clone(), vec!["x", "y"], fixtures::system_solution(map(&[("x", i(2)), ("y", i(1))]), vec![]), Domain::real()); solution.steps = vec![ fixtures::step("row", before, after.clone(), Obligation::SystemEquivStep), fixtures::step("sub", after.clone(), after, Obligation::SystemSubstitution), ]; assert!(passed(&solution)); }
#[test] fn rejects_system_equiv_different_system() { let before = system_2x2(); let after = equations(vec![eq(add(vec![x(), y()]), i(3)), eq(add(vec![x(), y()]), i(2))]); let mut solution = sys_solution(before.clone(), vec!["x", "y"], fixtures::system_solution(map(&[("x", i(2)), ("y", i(1))]), vec![]), Domain::real()); solution.steps = vec![fixtures::step("row", before, after, Obligation::SystemEquivStep)]; assert!(failed(&solution)); }
#[test] fn rejects_3x3_wrong_assignment() { let answer = fixtures::system_solution(map(&[("x", i(2)), ("y", i(1)), ("z", i(0))]), vec![]); assert!(failed(&sys_solution(system_3x3(), vec!["x", "y", "z"], answer, Domain::real()))); }
#[test] fn rejects_symbolic_missing_determinant_guard() { let answer = fixtures::system_solution(map(&[("x", pow(add(vec![a(), i(1)]), i(-1))), ("y", pow(add(vec![a(), i(1)]), i(-1)))]), vec![]); assert!(failed(&sys_solution(system_param(), vec!["x", "y"], answer, Domain::real()))); }
#[test] fn rejects_symbolic_nonempty_free_vars() { let answer = fixtures::system_solution(map(&[]), vec![SymbolId::new("x"), SymbolId::new("y")]); let domain = dm(vec![nz(add(vec![a(), i(-1)])), nz(add(vec![a(), i(1)]))]); assert!(failed(&sys_solution(system_param(), vec!["x", "y"], answer, domain))); }
#[test] fn rejects_inconsistent_system_claimed_solved() { let problem = equations(vec![eq(add(vec![x(), y()]), i(1)), eq(add(vec![x(), y()]), i(2))]); let answer = fixtures::system_solution(map(&[("x", i(1)), ("y", i(0))]), vec![]); assert!(failed(&sys_solution(problem, vec!["x", "y"], answer, Domain::real()))); }
#[test] fn rejects_nonlinear_system() { let problem = equations(vec![eq(pow(x(), i(2)), y()), eq(add(vec![x(), y()]), i(1))]); let answer = fixtures::system_solution(map(&[("x", i(1)), ("y", i(1))]), vec![]); assert!(failed(&sys_solution(problem, vec!["x", "y"], answer, Domain::real()))); }
#[test] fn rejects_symbolic_no_solution_claim() { let answer = no_solution(); let domain = dm(vec![nz(add(vec![a(), i(-1)])), nz(add(vec![a(), i(1)]))]); assert!(failed(&sys_solution(system_param(), vec!["x", "y"], answer, domain))); }
#[test] fn accepts_free_variable_ordering() { let problem = equations(vec![eq(add(vec![x(), y(), zz()]), i(3)), eq(add(vec![mul(vec![i(2), x()]), mul(vec![i(2), y()]), mul(vec![i(2), zz()])]), i(6))]); let answer = fixtures::system_solution(map(&[("x", add(vec![i(3), mul(vec![i(-1), y()]), mul(vec![i(-1), zz()])]))]), vec![SymbolId::new("y"), SymbolId::new("z")]); assert!(passed(&sys_solution(problem, vec!["x", "y", "z"], answer, Domain::real()))); }
// ---- Step-level obligation dispatch --------------------------------------
#[test] fn rejects_parametric_split_step_without_answer() { let problem = quad_problem(); let step = fixtures::step("case", problem.clone(), problem.clone(), Obligation::ParametricCaseSplit); let mut solution = fixtures::solution(problem, MethodId::ParametricStandard, vec![step], root_set(vec![(i(0), 1)]), Vec::new(), Domain::real()); solution.target_vars = vec![SymbolId::new("x")]; assert!(failed(&solution)); }
#[test] fn rejects_system_substitution_wrong_answer() { let problem = system_2x2(); let answer = fixtures::system_solution(map(&[("x", i(0)), ("y", i(0))]), vec![]); assert!(failed(&sys_solution(problem, vec!["x", "y"], answer, Domain::real()))); }
#[test] fn rejects_constant_zero_no_solution() { let problem = eq(i(0), i(0)); let mut solution = fixtures::solution(problem.clone(), MethodId::LinearStandard, vec![fixtures::step("none", problem.clone(), problem, Obligation::NoSolutionProof)], no_solution(), Vec::new(), Domain::real()); solution.target_vars = vec![SymbolId::new("x")]; assert!(failed(&solution)); }
#[test] fn accepts_impossible_linear_equation_no_solution() { let problem = eq(add(vec![mul(vec![i(0), x()]), i(1)]), i(0)); let mut solution = fixtures::solution(problem.clone(), MethodId::LinearStandard, vec![fixtures::step("none", problem.clone(), problem, Obligation::NoSolutionProof)], no_solution(), Vec::new(), Domain::real()); solution.target_vars = vec![SymbolId::new("x")]; assert!(passed(&solution)); }
#[test] fn rejects_wrong_mult_in_quadratic_root_answer() { let mut branches = quad_branches(); branches[5].answer = Box::new(root_set(vec![( mul(vec![add(vec![mul(vec![i(-1), b()]), sqrt(disc())]), pow(mul(vec![i(2), a()]), i(-1))]), 2)])); assert!(failed(&quad_solution(branches))); }
#[test] fn rejects_double_root_as_simple_root() { let mut branches = quad_branches(); let double = mul(vec![mul(vec![i(-1), b()]), pow(mul(vec![i(2), a()]), i(-1))]); branches[4].answer = Box::new(root_set(vec![(double, 1)])); assert!(failed(&quad_solution(branches))); }
#[test] fn accepts_identity_branch() { let mut branches = quad_branches(); assert!(passed(&x2_solution(x2_branches()))); assert!(passed(&quad_solution(std::mem::take(&mut branches)))); }
}
