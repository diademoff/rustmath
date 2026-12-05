//! Shared mutation-gate helpers for the enumerated M4 adversarial suite.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Bound, Endpoint, Expr, FuncKind, Interval, MathConst, RelOp, Solution, SymbolId,
};
use math_core::verify;

pub mod classes_a;
pub mod classes_b;
pub mod solutions;

pub const MIN_PER_CLASS: usize = 200;
pub const CLASSES: [&str; 8] = [
    "complex_wrong_part_or_arg",
    "comb_off_by_one",
    "matrix_commutativity_and_eigen",
    "series_false_proved_and_endpoint",
    "conic_wrong_kind_or_rotation",
    "func_pole_or_sample_breach",
    "ode_wrong_residual_or_completeness",
    "ivp_and_budget_bypass",
];
pub fn int(value: i64) -> Expr {
    Expr::int(value)
}
pub fn sym(name: &str) -> Expr {
    Expr::sym(name)
}
pub fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
pub fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
pub fn pow(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}
pub fn neg(expr: Expr) -> Expr {
    mul(vec![int(-1), expr])
}
pub fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
pub fn dx(order: u8) -> Expr {
    Expr::deriv(sym("y"), Some(SymbolId::new("x")), order)
}
pub fn system(items: Vec<Expr>) -> Expr {
    Expr::system(items)
}
pub fn infinity() -> Expr {
    Expr::infinity()
}

pub fn cplx(real: i64, imag: i64) -> Expr {
    let i = Expr::constant(MathConst::I);
    let term = match imag {
        0 => return int(real),
        1 => i,
        -1 => neg(i),
        value => mul(vec![int(value), i]),
    };
    if real == 0 {
        term
    } else {
        add(vec![int(real), term])
    }
}

pub fn mat(rows: Vec<Vec<i64>>) -> Expr {
    Expr::matrix(
        rows.into_iter()
            .map(|row| row.into_iter().map(int).collect())
            .collect(),
    )
}

/// Replaces the final answer and its matching answer step.
pub fn replace_expr(solution: &mut Solution, value: Expr) {
    solution.answer = Answer::Expr(value.clone());
    if let Some(step) = solution.steps.last_mut() {
        step.after = value;
    }
}

/// Toggles one finite interval endpoint between open and closed.
pub fn toggle_bound(bound: &Bound) -> Bound {
    match bound.endpoint() {
        Endpoint::Finite(value) if bound.is_inclusive() => Bound::open(value.clone()),
        Endpoint::Finite(value) => Bound::closed(value.clone()),
        _ => bound.clone(),
    }
}

/// Shifts one finite interval endpoint by `delta`.
pub fn shift_bound(bound: &Bound, delta: i64) -> Bound {
    match bound.endpoint() {
        Endpoint::Finite(value) => {
            let shifted = add(vec![value.clone(), int(delta)]);
            if bound.is_inclusive() {
                Bound::closed(shifted)
            } else {
                Bound::open(shifted)
            }
        }
        _ => bound.clone(),
    }
}

pub fn interval_with(lower: Bound, upper: Bound) -> Interval {
    Interval::new(lower, upper).unwrap()
}

/// Per-class rejection tally with a hard 100% gate.
pub struct Gate {
    pub name: &'static str,
    pub total: usize,
}

impl Gate {
    pub fn new(name: &'static str) -> Self {
        Self { name, total: 0 }
    }

    pub fn check(&mut self, solution: &Solution, label: &str) {
        self.total += 1;
        let report = verify(solution);
        assert!(
            !report.passed(),
            "{} accepted mutation `{label}`: {report:?}",
            self.name
        );
    }

    pub fn finish(self) {
        assert!(
            self.total >= MIN_PER_CLASS,
            "{} only produced {} mutations",
            self.name,
            self.total
        );
        println!(
            "m4_mutation {}: rejected={}/{} (100%)",
            self.name, self.total, self.total
        );
    }
}

pub fn need<T>(items: Vec<T>, what: &str) -> Vec<T> {
    assert!(!items.is_empty(), "no base solutions collected for {what}");
    items
}

pub fn maybe_solve(problem: Expr, opts: &math_core::ast::Opts) -> Option<Solution> {
    let solution = math_core::solve(&problem, opts).ok()?;
    verify(&solution).passed().then_some(solution)
}

pub fn func(kind: FuncKind, args: Vec<Expr>) -> Expr {
    Expr::func(kind, args)
}
