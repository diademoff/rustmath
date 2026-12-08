//! Systematic AST/render mutation transformers for `seedgen_mutation_gate`.
//!
//! Exercises `oracle_check` in isolation (zero imports from `math_core::verify`).

pub mod runner;

use math_core::ast::{
    Answer, BaseSet, Bound, DivergenceKind, Domain, Endpoint, Expr, Interval, Solution,
};
use seedgen::oracle_check::RenderedView;
use seedgen::oracle_eval::eval;
use seedgen::truth::BuiltCase;

/// Systematic mutation-transformer classes gated across all active families.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MutationClass {
    ShiftExactValue,
    NegateAnswer,
    PerturbRoot,
    DropRoot,
    FlipIntervalBoundary,
    InvertIntervalComplement,
    CorruptSystemAssignment,
    FlipDivergenceKind,
    CorruptOutcomeKind,
    BreakRuEnStepParity,
    InjectLeakedVar,
}

impl MutationClass {
    /// All 11 systematic transformer classes (splitting parity and var-leak independently).
    pub const ALL: &'static [Self] = &[
        Self::ShiftExactValue,
        Self::NegateAnswer,
        Self::PerturbRoot,
        Self::DropRoot,
        Self::FlipIntervalBoundary,
        Self::InvertIntervalComplement,
        Self::CorruptSystemAssignment,
        Self::FlipDivergenceKind,
        Self::CorruptOutcomeKind,
        Self::BreakRuEnStepParity,
        Self::InjectLeakedVar,
    ];

    #[must_use]
    pub const fn slug(self) -> &'static str {
        match self {
            Self::ShiftExactValue => "shift_exact_value",
            Self::NegateAnswer => "negate_answer",
            Self::PerturbRoot => "perturb_root",
            Self::DropRoot => "drop_root",
            Self::FlipIntervalBoundary => "flip_interval_boundary",
            Self::InvertIntervalComplement => "invert_interval_complement",
            Self::CorruptSystemAssignment => "corrupt_system_assignment",
            Self::FlipDivergenceKind => "flip_divergence_kind",
            Self::CorruptOutcomeKind => "corrupt_outcome_kind",
            Self::BreakRuEnStepParity => "break_ru_en_step_parity",
            Self::InjectLeakedVar => "inject_leaked_var",
        }
    }
}

fn plus_int(expr: &Expr, delta: i64) -> Expr {
    Expr::add(vec![expr.clone(), Expr::int(delta)])
}

fn negate_expr(expr: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

fn is_identically_zero(expr: &Expr, var: Option<&str>) -> bool {
    match var {
        None => eval(expr, &[]).is_ok_and(|v| v.abs() <= 1e-12),
        Some(v) => [0.37, 1.29, 2.13]
            .iter()
            .all(|&x| eval(expr, &[(v, x)]).is_ok_and(|val| val.abs() <= 1e-12)),
    }
}

/// Applies `class` to `(solution, rendered)` when structurally applicable; returns `true` if applied.
pub fn apply_solved_mutation(
    class: MutationClass,
    case: &BuiltCase,
    solution: &mut Solution,
    rendered: &mut RenderedView<'_>,
) -> bool {
    match class {
        MutationClass::ShiftExactValue => shift_exact(&mut solution.answer),
        MutationClass::NegateAnswer => negate_answer(&mut solution.answer, case.var),
        MutationClass::PerturbRoot => perturb_root(&mut solution.answer),
        MutationClass::DropRoot => drop_root(&mut solution.answer),
        MutationClass::FlipIntervalBoundary => flip_interval_bound(&mut solution.answer),
        MutationClass::InvertIntervalComplement => shift_interval_bound(&mut solution.answer),
        MutationClass::CorruptSystemAssignment => corrupt_system(&mut solution.answer),
        MutationClass::FlipDivergenceKind => flip_divergence(&mut solution.answer),
        MutationClass::CorruptOutcomeKind => {
            solution.answer = match &solution.answer {
                Answer::NoSolution { .. } => Answer::Identity(Domain::real()),
                _ => Answer::NoSolution {
                    base_set: BaseSet::Real,
                },
            };
            true
        }
        MutationClass::BreakRuEnStepParity => {
            if rendered.en.steps.is_empty() {
                return false;
            }
            rendered.en.steps.pop();
            true
        }
        MutationClass::InjectLeakedVar => false,
    }
}

fn shift_exact(answer: &mut Answer) -> bool {
    match answer {
        Answer::Expr(Expr::Matrix(rows)) => shift_first_cell(rows, 1),
        Answer::Expr(e) => {
            *e = plus_int(e, 1);
            true
        }
        Answer::Conditional { branches } => apply_branches(branches, shift_exact),
        _ => false,
    }
}

fn shift_first_cell(rows: &mut [Vec<Expr>], delta: i64) -> bool {
    let Some(cell) = rows.first_mut().and_then(|row| row.first_mut()) else {
        return false;
    };
    *cell = plus_int(cell, delta);
    true
}

fn negate_answer(answer: &mut Answer, var: Option<&str>) -> bool {
    match answer {
        Answer::Expr(Expr::Matrix(rows)) => {
            for row in rows {
                for cell in row {
                    *cell = negate_expr(cell);
                }
            }
            true
        }
        Answer::Expr(e) if !is_identically_zero(e, var) => {
            *e = negate_expr(e);
            true
        }
        Answer::Antiderivative { expr, .. } => {
            *expr = negate_expr(expr);
            true
        }
        _ => false,
    }
}

fn perturb_root(answer: &mut Answer) -> bool {
    match answer {
        Answer::RootSet { roots, .. } => {
            let Some(first) = roots.first_mut() else {
                return false;
            };
            first.expr = plus_int(&first.expr, 1);
            true
        }
        Answer::Conditional { branches } => apply_branches(branches, perturb_root),
        _ => false,
    }
}

fn drop_root(answer: &mut Answer) -> bool {
    match answer {
        Answer::RootSet { roots, .. } if roots.len() >= 2 => {
            roots.pop();
            true
        }
        Answer::Conditional { branches } => apply_branches(branches, drop_root),
        _ => false,
    }
}

fn flip_interval_bound(answer: &mut Answer) -> bool {
    match answer {
        Answer::IntervalSet { intervals, .. } => {
            for iv in intervals {
                if let Some(next) = toggle_first_finite(iv) {
                    *iv = next;
                    return true;
                }
            }
            false
        }
        Answer::Conditional { branches } => apply_branches(branches, flip_interval_bound),
        _ => false,
    }
}

fn shift_interval_bound(answer: &mut Answer) -> bool {
    match answer {
        Answer::IntervalSet { intervals, .. } => {
            for iv in intervals {
                if let Some(next) = shift_one_finite(iv, 2) {
                    *iv = next;
                    return true;
                }
            }
            false
        }
        Answer::Conditional { branches } => apply_branches(branches, shift_interval_bound),
        _ => false,
    }
}

fn corrupt_system(answer: &mut Answer) -> bool {
    match answer {
        Answer::SystemSolution { assignments, .. } => {
            let Some((_, expr)) = assignments.iter_mut().next() else {
                return false;
            };
            *expr = plus_int(expr, 1);
            true
        }
        Answer::Conditional { branches } => apply_branches(branches, corrupt_system),
        _ => false,
    }
}

fn flip_divergence(answer: &mut Answer) -> bool {
    let Answer::Diverges { kind } = answer else {
        return false;
    };
    *kind = match *kind {
        DivergenceKind::PosInfinity => DivergenceKind::NegInfinity,
        DivergenceKind::NegInfinity => DivergenceKind::DoesNotExist,
        _ => DivergenceKind::PosInfinity,
    };
    true
}

fn apply_branches(
    branches: &mut [math_core::ast::ConditionalBranch],
    mut f: impl FnMut(&mut Answer) -> bool,
) -> bool {
    let mut hit = false;
    for b in branches {
        if f(&mut b.answer) {
            hit = true;
        }
    }
    hit
}

fn toggle_bound(b: &Bound) -> Option<Bound> {
    match b.endpoint() {
        Endpoint::Finite(e) => Some(if b.is_inclusive() {
            Bound::open(e.clone())
        } else {
            Bound::closed(e.clone())
        }),
        _ => None,
    }
}

fn toggle_first_finite(iv: &Interval) -> Option<Interval> {
    if let Some(lo) = toggle_bound(iv.lower()) {
        return Interval::new(lo, iv.upper().clone()).ok();
    }
    let hi = toggle_bound(iv.upper())?;
    Interval::new(iv.lower().clone(), hi).ok()
}

fn shift_one_finite(iv: &Interval, delta: i64) -> Option<Interval> {
    // Prefer shifting `upper` upward so `[lo, hi + delta]` never inverts `lo <= hi`.
    if let Endpoint::Finite(u) = iv.upper().endpoint() {
        let shifted = plus_int(u, delta);
        let hi = if iv.upper().is_inclusive() {
            Bound::closed(shifted)
        } else {
            Bound::open(shifted)
        };
        return Interval::new(iv.lower().clone(), hi).ok();
    }
    if let Endpoint::Finite(l) = iv.lower().endpoint() {
        let shifted = plus_int(l, delta);
        let lo = if iv.lower().is_inclusive() {
            Bound::closed(shifted)
        } else {
            Bound::open(shifted)
        };
        return Interval::new(lo, iv.upper().clone()).ok();
    }
    None
}
