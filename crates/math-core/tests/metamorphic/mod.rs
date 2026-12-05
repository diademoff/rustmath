#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
//! Shared harness for the M5-07 metamorphic suite.

pub mod algebra;
pub mod calculus;
pub mod m4_topics;
pub mod matrix_ops;

use std::collections::BTreeSet;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use math_core::ast::{Answer, ConditionalBranch, Expr, MathConst, MethodId, Opts, RelOp, SymbolId};
use math_core::{canon, solve, verify};
pub const INVARIANTS: [&str; 7] = [
    "scale", "reorder", "inverse", "ftc", "rename", "sign", "rowscale",
];
pub const SEEDS: [u64; 7] = [
    0x5255_5354_4D35_0001,
    0x5255_5354_4D35_0002,
    0x5255_5354_4D35_0003,
    0x5255_5354_4D35_0004,
    0x5255_5354_4D35_0005,
    0x5255_5354_4D35_0006,
    0x5255_5354_4D35_0007,
];
pub static TOTAL: AtomicUsize = AtomicUsize::new(0);
pub static PASSED: AtomicUsize = AtomicUsize::new(0);
pub static COVERED: Mutex<BTreeSet<(MethodId, u8)>> = Mutex::new(BTreeSet::new());
pub struct Rng(pub u64);

impl Rng {
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut value = self.0;
        value = (value ^ (value >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        value ^ (value >> 31)
    }
    pub fn range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo + 1) as u64;
        lo + (self.next_u64() % span) as i64
    }
    pub fn nonzero(&mut self, lo: i64, hi: i64) -> i64 {
        loop {
            let value = self.range(lo, hi);
            if value != 0 {
                return value;
            }
        }
    }
}

pub fn solve_ok(problem: &Expr, opts: &Opts) -> math_core::Solution {
    let solution = solve(problem, opts).unwrap();
    assert!(verify(&solution).passed(), "verify failed: {problem}");
    solution
}

pub fn record(method: MethodId, invariant: u8, left: &Answer, right: &Answer) {
    TOTAL.fetch_add(1, Ordering::SeqCst);
    let same = answer_equal(left, right);
    assert!(same, "metamorphic mismatch {method:?} inv={invariant}");
    PASSED.fetch_add(1, Ordering::SeqCst);
    COVERED.lock().unwrap().insert((method, invariant));
}

pub fn answer_equal(left: &Answer, right: &Answer) -> bool {
    if left == right {
        return true;
    }
    match (left, right) {
        (Answer::Expr(a), Answer::Expr(b)) => canon_expr(a) == canon_expr(b),
        (Answer::RootSet { roots: a, .. }, Answer::RootSet { roots: b, .. }) => {
            sorted_canon(a.iter().map(|root| &root.expr))
                == sorted_canon(b.iter().map(|root| &root.expr))
        }
        (
            Answer::SystemSolution { assignments: a, .. },
            Answer::SystemSolution { assignments: b, .. },
        ) => {
            if a.len() != b.len() {
                return false;
            }
            a.iter().all(|(key, value)| {
                b.get(key)
                    .is_some_and(|other| canon_expr(value) == canon_expr(other))
            })
        }
        (Answer::Antiderivative { expr: a, .. }, Answer::Antiderivative { expr: b, .. }) => {
            canon_expr(a) == canon_expr(b)
        }
        (Answer::IntervalSet { intervals: a, .. }, Answer::IntervalSet { intervals: b, .. }) => {
            a == b
        }
        (Answer::Complex(a), Answer::Complex(b)) => {
            canon_expr(&a.rectangular) == canon_expr(&b.rectangular)
        }
        (Answer::Eigen(a), Answer::Eigen(b)) => {
            sorted_canon(a.pairs.iter().map(|pair| &pair.eigenvalue))
                == sorted_canon(b.pairs.iter().map(|pair| &pair.eigenvalue))
        }
        (Answer::Ode(a), Answer::Ode(b)) => a.form == b.form && a.completeness == b.completeness,
        (Answer::FunctionAnalysis(a), Answer::FunctionAnalysis(b)) => {
            a.var == b.var && a.parity == b.parity && a.x_intercepts == b.x_intercepts
        }
        (Answer::Conditional { branches: a }, Answer::Conditional { branches: b }) => {
            same_branches(a, b)
        }
        _ => false,
    }
}

fn same_branches(left: &[ConditionalBranch], right: &[ConditionalBranch]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut first: Vec<String> = left
        .iter()
        .map(|item| format!("{:?}", item.answer))
        .collect();
    let mut second: Vec<String> = right
        .iter()
        .map(|item| format!("{:?}", item.answer))
        .collect();
    first.sort();
    second.sort();
    first == second
}

fn canon_expr(expr: &Expr) -> Expr {
    canon(expr).unwrap_or_else(|_| expr.clone())
}

fn sorted_canon<'a>(items: impl Iterator<Item = &'a Expr>) -> Vec<Expr> {
    let mut values: Vec<Expr> = items.map(canon_expr).collect();
    values.sort();
    values
}

pub fn int(value: i64) -> Expr {
    Expr::int(value)
}

pub fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Eq => RelOp::Eq,
        RelOp::Neq => RelOp::Neq,
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        _ => op,
    }
}

pub fn scale_rel(problem: &Expr, factor: i64) -> Expr {
    if let Expr::Rel(op, left, right) = problem {
        let next = if factor < 0 { flip_op(*op) } else { *op };
        let scale = Expr::mul(vec![int(factor), (**left).clone()]);
        let other = Expr::mul(vec![int(factor), (**right).clone()]);
        Expr::rel(next, scale, other)
    } else {
        problem.clone()
    }
}

pub fn reorder_expr(problem: &Expr) -> Expr {
    match problem {
        Expr::Add(items) => Expr::add(items.iter().rev().map(reorder_expr).collect()),
        Expr::System(rows) => Expr::system(rows.iter().rev().map(reorder_expr).collect()),
        Expr::Mul(items) => {
            if items.iter().any(|item| matches!(item, Expr::Matrix(_))) {
                Expr::mul(items.iter().map(reorder_expr).collect())
            } else {
                Expr::mul(items.iter().rev().map(reorder_expr).collect())
            }
        }
        Expr::Rel(op, left, right) => Expr::rel(*op, reorder_expr(left), reorder_expr(right)),
        _ => problem.clone(),
    }
}

pub fn map_var(name: &SymbolId, pairs: &[(SymbolId, SymbolId)]) -> SymbolId {
    pairs
        .iter()
        .find(|(from, _)| from == name)
        .map_or_else(|| name.clone(), |(_, to)| to.clone())
}

pub fn rename_expr(problem: &Expr, pairs: &[(SymbolId, SymbolId)]) -> Expr {
    let mapped = |name: &SymbolId| map_var(name, pairs);
    match problem {
        Expr::Symbol(name) => Expr::Symbol(mapped(name)),
        Expr::Add(items) => Expr::add(items.iter().map(|item| rename_expr(item, pairs)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|item| rename_expr(item, pairs)).collect()),
        Expr::Pow(base, exp) => Expr::pow(rename_expr(base, pairs), rename_expr(exp, pairs)),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|arg| rename_expr(arg, pairs)).collect(),
        ),
        Expr::Rel(op, left, right) => {
            Expr::rel(*op, rename_expr(left, pairs), rename_expr(right, pairs))
        }
        Expr::System(rows) => {
            Expr::system(rows.iter().map(|row| rename_expr(row, pairs)).collect())
        }
        Expr::Deriv { body, var, order } => {
            Expr::deriv(rename_expr(body, pairs), var.as_ref().map(mapped), *order)
        }
        Expr::Integral { body, var, bounds } => Expr::integral(
            rename_expr(body, pairs),
            var.as_ref().map(mapped),
            bounds
                .as_ref()
                .map(|(low, high)| (rename_expr(low, pairs), rename_expr(high, pairs))),
        ),
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => Expr::limit(
            rename_expr(body, pairs),
            var.as_ref().map(mapped),
            rename_expr(point, pairs),
            *dir,
        ),
        _ => problem.clone(),
    }
}

pub fn conj_expr(problem: &Expr) -> Expr {
    match problem {
        Expr::Const(MathConst::I) => Expr::mul(vec![int(-1), Expr::constant(MathConst::I)]),
        Expr::Add(items) => Expr::add(items.iter().map(conj_expr).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(conj_expr).collect()),
        Expr::Pow(base, exp) => Expr::pow(conj_expr(base), conj_expr(exp)),
        Expr::Func(kind, args) => Expr::func(*kind, args.iter().map(conj_expr).collect()),
        Expr::Rel(op, left, right) => Expr::rel(*op, conj_expr(left), conj_expr(right)),
        _ => problem.clone(),
    }
}

pub fn is_scalable(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::LinearStandard
            | MethodId::QuadraticFormula
            | MethodId::QuadraticFactoring
            | MethodId::HigherPolyRationalRoots
            | MethodId::InequalityLinear
            | MethodId::InequalitySignChart
    )
}
pub fn is_integrable(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::IntegralTable | MethodId::IntegralSubstitution | MethodId::IntegralByParts
    )
}
pub fn is_renamable(method: MethodId) -> bool {
    !matches!(
        method,
        MethodId::ArithmeticStandard
            | MethodId::PowersLogsStandard
            | MethodId::CombinatoricsEval
            | MethodId::BinomialExpansion
            | MethodId::MatrixArith
            | MethodId::MatrixDet
            | MethodId::MatrixInverse
            | MethodId::MatrixRank
            | MethodId::MatrixEigen
            | MethodId::VectorOps
            | MethodId::SumFinite
            | MethodId::SeriesConvergence
            | MethodId::SeriesRadius
            | MethodId::ComplexArith
            | MethodId::ComplexPolar
            | MethodId::ParametricStandard
            | MethodId::InequalityParametric
            | MethodId::SystemParametric
    )
}
pub fn is_flippable(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::LinearStandard
            | MethodId::QuadraticFormula
            | MethodId::QuadraticFactoring
            | MethodId::HigherPolyRationalRoots
            | MethodId::RationalEqStandard
            | MethodId::ComplexArith
            | MethodId::ComplexPolyRoots
    )
}
pub fn is_row_scalable(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::SystemGaussian
            | MethodId::SystemSubstitution
            | MethodId::SystemElimination
            | MethodId::SystemCramer
            | MethodId::SystemMatrixInverse
            | MethodId::SystemParametric
            | MethodId::OdeFirstOrder
            | MethodId::OdeSecondOrder
    )
}
