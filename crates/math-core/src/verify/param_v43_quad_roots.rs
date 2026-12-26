//! Exact sign cells for A(t)x² + Bx + C(t), with quadratic A and affine C.
use super::{interval_roots, numeric_eval::rat_expr, sturm};
use crate::ast::{
    Answer, Bound, BranchReport, Completeness, Condition, ConditionalBranch, Confidence,
    Constraint, Domain, Expr, FuncKind, Interval, Obligation, RelOp, Root, RuleId, Step,
    StepReport, SymbolId, VerifyFailure,
};
use crate::canon::interval::canonical_guard;
use crate::num::Rat;
use crate::poly::{MultiPoly, UniPoly as P, unipoly::total_polynomial};
use core::cmp::Ordering::{self, Equal, Greater, Less};
use std::collections::BTreeSet;

#[path = "param_v43_quad_roots_split.rs"]
mod split;
pub(super) use split::check;

pub(crate) struct Cell {
    pub condition: Condition,
    /// Sign to the right of all real roots; zero only for the zero polynomial.
    pub right: Ordering,
    pub roots: Vec<Root>,
}

// A sample represents its entire open cell only if every real zero is accounted for.
pub(super) fn cuts(p: &P, points: &mut BTreeSet<Rat>) -> Option<()> {
    if p.degree() <= Some(0) {
        return Some(());
    }
    let mut roots = BTreeSet::new();
    for r in interval_roots::roots_of(p)? {
        if !r.b().is_zero() || !p.eval_rat(r.a()).ok()?.is_zero() {
            return None;
        }
        roots.insert(r.a().clone());
    }
    if roots.len() != sturm::real_root_count(p).ok()? {
        return None;
    }
    points.extend(roots);
    Some(())
}

struct Quadratic {
    t: SymbolId,
    a: P,
    b: Rat,
    c: P,
    d: P,
    degree_drops: BTreeSet<Rat>,
}

impl Quadratic {
    fn cell(&self, condition: Condition, sample: &Rat) -> Option<Cell> {
        let a = self.a.eval_rat(sample).ok()?;
        let c = self.c.eval_rat(sample).ok()?;
        let b = &self.b;
        let lead = [&a, b, &c].into_iter().find(|v| !v.is_zero());
        let right = lead.map_or(Equal, |v| v.cmp(&Rat::zero()));
        let mut roots = vec![];
        let root = |expr, multiplicity| Root { expr, multiplicity };
        if a.is_zero() {
            if !b.is_zero() {
                let value = c.neg_val().checked_div(b).ok()?;
                roots.push(root(rat_expr(&value), 1));
            }
        } else {
            let d = self.d.eval_rat(sample).ok()?;
            if d.is_zero() {
                let den = a.checked_add(&a).ok()?;
                let value = b.neg_val().checked_div(&den).ok()?;
                roots.push(root(rat_expr(&value), 2));
            } else if d.is_positive() {
                let den = self.a.checked_add(&self.a).ok()?.to_expr(&self.t);
                let radical = Expr::func(FuncKind::Sqrt, vec![self.d.to_expr(&self.t)]);
                let signs = if a.is_negative() { [1, -1] } else { [-1, 1] };
                for sign in signs {
                    let term = Expr::mul(vec![Expr::int(sign), radical.clone()]);
                    let num = Expr::add(vec![rat_expr(&b.neg_val()), term]);
                    let expr = Expr::mul(vec![num, Expr::pow(den.clone(), Expr::int(-1))]);
                    roots.push(root(expr, 1));
                }
            }
        }
        Some(Cell {
            condition,
            right,
            roots,
        })
    }

    fn partition(&self) -> Option<Vec<Cell>> {
        let mut points = self.degree_drops.clone();
        cuts(&self.d, &mut points)?;
        let guard =
            |op, r: &Rat| canonical_guard(op, Expr::Symbol(self.t.clone()), rat_expr(r)).ok();
        let mut cells = vec![];
        let mut left: Option<&Rat> = None;
        for r in &points {
            let mut guards = vec![guard(RelOp::Lt, r)?];
            let sample = if let Some(l) = left {
                guards.push(guard(RelOp::Gt, l)?);
                l.checked_add(r).ok()?.checked_div(&Rat::from_i64(2)).ok()?
            } else {
                r.checked_sub(&Rat::one()).ok()?
            };
            cells.push(self.cell(Condition::from_guards(guards), &sample)?);
            cells.push(self.cell(Condition::from_guards([guard(RelOp::Eq, r)?]), r)?);
            left = Some(r);
        }
        let last = left?;
        let tail = Condition::from_guards([guard(RelOp::Gt, last)?]);
        cells.push(self.cell(tail, &last.checked_add(&Rat::one()).ok()?)?);
        Some(cells)
    }
}

fn quadratic(problem: &Expr, x: &SymbolId) -> Option<(RelOp, Quadratic)> {
    let Expr::Rel(op, l, r) = problem else {
        return None;
    };
    if *op == RelOp::Neq || !total_polynomial(l) || !total_polynomial(r) {
        return None;
    }
    let mut vars = problem.free_symbols();
    if !vars.remove(x) || vars.len() != 1 {
        return None;
    }
    let t = vars.pop_first()?;
    let p = MultiPoly::from_expr(&super::solution::difference_expr(l, r)).ok()??;
    if p.degree_in(x) != 2 {
        return None;
    }
    let coeffs = p.coeffs_in(x);
    let coeff =
        |i| P::from_expr(&coeffs.get(&i).map_or(Expr::int(0), MultiPoly::to_expr), &t).ok()?;
    let (a, b, c) = (coeff(2)?, coeff(1)?, coeff(0)?);
    if a.degree() != Some(2) || b.degree() > Some(0) || c.degree() > Some(1) {
        return None;
    }
    let ac4 = a
        .checked_mul(&c)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    let d = b.checked_mul(&b).ok()?.checked_sub(&ac4).ok()?;
    let mut degree_drops = BTreeSet::new();
    cuts(&a, &mut degree_drops)?;
    if degree_drops.len() != 2 || d.is_zero() {
        return None;
    }
    let q = Quadratic {
        t,
        a,
        b: b.coeff(0),
        c,
        d,
        degree_drops,
    };
    Some((*op, q))
}

pub(crate) fn cells(problem: &Expr, x: &SymbolId) -> Option<(RelOp, Vec<Cell>)> {
    let (op, q) = quadratic(problem, x)?;
    Some((op, q.partition()?))
}

pub(crate) fn conclusion(p: &Expr, answer: &Answer) -> Step {
    let obligation = match answer {
        Answer::RootSet { .. } => Obligation::Substitution,
        Answer::Identity(_) => Obligation::IdentityProof,
        Answer::NoSolution { .. } => Obligation::NoSolutionProof,
        _ => Obligation::IntervalSignProof,
    };
    let rule = if matches!(p, Expr::Rel(RelOp::Eq, ..)) {
        "param_eq_case_split"
    } else {
        "ineq_param_case_split"
    };
    let id = RuleId::new(rule);
    let confidence = Confidence::Proved;
    Step::conclusion(id, p.clone(), p.clone(), obligation, confidence, vec![])
}

// Independently sweep from +∞, flipping signs only at roots of odd multiplicity.
fn intervals(cell: &Cell, op: RelOp) -> Option<Vec<Interval>> {
    let closed = matches!(op, RelOp::Ge | RelOp::Le);
    let holds = |s| match s {
        Equal => closed,
        Greater => matches!(op, RelOp::Ge | RelOp::Gt),
        Less => matches!(op, RelOp::Le | RelOp::Lt),
    };
    let mut sign = cell.right;
    let bound = if closed { Bound::closed } else { Bound::open };
    let mut end = Bound::pos_inf();
    let mut out = vec![];
    for root in cell.roots.iter().rev() {
        let x = root.expr.clone();
        let left = if root.multiplicity == 1 {
            sign.reverse()
        } else {
            sign
        };
        if holds(sign) && !(closed && holds(left)) {
            out.push(Interval::new(bound(x.clone()), end.clone()).ok()?);
        }
        if holds(left) && !(closed && holds(sign)) {
            end = bound(x);
        } else if closed && !holds(sign) && !holds(left) {
            out.push(Interval::point(x));
        }
        sign = left;
    }
    if holds(sign) {
        out.push(Interval::new(Bound::neg_inf(), end).ok()?);
    }
    out.reverse();
    Some(out)
}

fn valid(cell: &Cell, op: RelOp, x: &SymbolId, answer: &Answer) -> bool {
    if op == RelOp::Eq {
        return match answer {
            Answer::Identity(d) => cell.right == Equal && d == &Domain::real(),
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            } => !roots.is_empty() && *roots == cell.roots,
            Answer::NoSolution { .. } => cell.right != Equal && cell.roots.is_empty(),
            _ => false,
        };
    }
    let Some(expected) = intervals(cell, op) else {
        return false;
    };
    match answer {
        Answer::IntervalSet { var, intervals } => {
            var == x && !expected.is_empty() && *intervals == expected
        }
        Answer::NoSolution { .. } => expected.is_empty(),
        _ => false,
    }
}

// Rational equivalence alone can cancel a pole on a singleton parameter cell.
fn total_constraint(constraint: &Constraint) -> bool {
    let (Constraint::NonZero(expr)
    | Constraint::NonNegative(expr)
    | Constraint::Positive(expr)
    | Constraint::Negative(expr)
    | Constraint::Zero(expr)) = constraint;
    total_polynomial(expr)
}

/// Called only after the standard domain and partition checks.
pub(super) fn verify(
    problem: &Expr,
    targets: &[SymbolId],
    branches: &[ConditionalBranch],
    active: &Domain,
) -> Option<(Vec<BranchReport>, Vec<VerifyFailure>)> {
    let [x] = targets else { return None };
    let (op, cells) = cells(problem, x)?;
    Some(verify_cells(problem, x, branches, active, op, cells))
}

fn verify_cells(
    problem: &Expr,
    x: &SymbolId,
    branches: &[ConditionalBranch],
    active: &Domain,
    op: RelOp,
    cells: Vec<Cell>,
) -> (Vec<BranchReport>, Vec<VerifyFailure>) {
    let mut reports = vec![];
    let mut failures = vec![];
    if active != &Domain::real() || branches.len() != cells.len() {
        failures.push(VerifyFailure::ParametricPartitionIncomplete);
    }
    for (i, (branch, cell)) in branches.iter().zip(cells).enumerate() {
        let step = conclusion(problem, &branch.answer);
        if branch.condition != cell.condition
            || !branch.domain.constraints.iter().all(total_constraint)
            || branch.confidence != Confidence::Proved
            || branch.steps.as_slice() != [step.clone()]
            || !valid(&cell, op, x, &branch.answer)
        {
            failures.push(VerifyFailure::ParametricBranchInvalid { branch_index: i });
        } else {
            let report = StepReport::new(0, step.rule, Some(Confidence::Proved));
            reports.push(BranchReport::new(i, vec![report], vec![]));
        }
    }
    (reports, failures)
}
