//! Shared Part A lifting, cell sampling, and 1D cell merging helpers for `param_v43_trans`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Domain, Expr, Interval, RelOp, Root, SymbolId,
};
use crate::num::Rat;

use super::build::{RawBranch, interval_condition, point_condition};
use super::exp_split::ExpAtom;
use super::util::{clean_expr, flip_op, make_log_expr, rat_to_expr};

/// Lifts `base^(slope*x + shift) <op> t_expr` (`t_expr > 0`) to `x <x_op> x_expr`.
pub(super) fn lift_t_to_x(t_op: RelOp, t_expr: Expr, atom: &ExpAtom) -> Option<(RelOp, Expr)> {
    let mut x_op = if atom.base_gt_one {
        t_op
    } else {
        flip_op(t_op)
    };
    let log_t = make_log_expr(t_expr, &atom.base_expr);
    let shifted = if atom.shift.is_zero() {
        log_t
    } else {
        clean_expr(Expr::add(vec![log_t, rat_to_expr(&atom.shift.neg_val())]))
    };
    if atom.slope.is_negative() {
        x_op = flip_op(x_op);
    }
    let x_expr = if atom.slope.is_one() {
        shifted
    } else {
        let inv = atom.slope.checked_recip().ok()?;
        clean_expr(Expr::mul(vec![rat_to_expr(&inv), shifted]))
    };
    Some((x_op, x_expr))
}

/// Builds a `RootSet` or ray/two-ray `IntervalSet` for `var <op> bound`.
pub(super) fn answer_from_x_rel(op: RelOp, var: &SymbolId, bound: Expr) -> Option<Answer> {
    let bound = clean_expr(bound);
    match op {
        RelOp::Eq => Some(Answer::RootSet {
            roots: vec![Root {
                expr: bound,
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        }),
        RelOp::Neq => Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![
                Interval::new(Bound::neg_inf(), Bound::open(bound.clone())).ok()?,
                Interval::new(Bound::open(bound), Bound::pos_inf()).ok()?,
            ],
        }),
        RelOp::Lt => Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::new(Bound::neg_inf(), Bound::open(bound)).ok()?],
        }),
        RelOp::Le => Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::new(Bound::neg_inf(), Bound::closed(bound)).ok()?],
        }),
        RelOp::Gt => Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::new(Bound::open(bound), Bound::pos_inf()).ok()?],
        }),
        RelOp::Ge => Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::new(Bound::closed(bound), Bound::pos_inf()).ok()?],
        }),
    }
}

/// Returns `Identity(R)` for equations or `(-inf, +inf)` for inequalities.
pub(super) fn all_reals_or_id(op: RelOp, var: &SymbolId) -> Answer {
    if op == RelOp::Eq {
        Answer::Identity(Domain::real())
    } else {
        Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::all_reals()],
        }
    }
}

/// Returns real-domain `NoSolution`.
pub(super) fn no_sol() -> Answer {
    Answer::NoSolution {
        base_set: BaseSet::Real,
    }
}

/// Returns an exact rational sample point strictly inside the `idx`-th open cell of sorted `crit`.
pub(super) fn sample_in_rat_cell(crit: &[Rat], idx: usize) -> Option<Rat> {
    let two = Rat::from_i64(2);
    if crit.is_empty() {
        return Some(Rat::zero());
    }
    if idx == 0 {
        return crit[0].checked_sub(&Rat::one()).ok();
    }
    if idx == crit.len() {
        return crit[crit.len() - 1].checked_add(&Rat::one()).ok();
    }
    crit[idx - 1]
        .checked_add(&crit[idx])
        .ok()?
        .checked_div(&two)
        .ok()
}

type CellRegion = (Option<(Rat, bool)>, Option<(Rat, bool)>, Answer);

/// Merges adjacent constant-answer cells (such as `NoSolution` or `AllReals`) with matching points.
pub(super) fn merge_exp_cells(
    param: &SymbolId,
    crit: &[Rat],
    open_ans: &[Answer],
    pt_ans: &[Answer],
) -> Vec<RawBranch> {
    let mut regions: Vec<CellRegion> = Vec::new();
    let mut absorbed = vec![false; crit.len()];
    for i in 0..open_ans.len() {
        let mut lo = (i > 0).then(|| (crit[i - 1].clone(), false));
        let mut hi = (i < crit.len()).then(|| (crit[i].clone(), false));
        if i > 0 && !absorbed[i - 1] && is_constant_match(&open_ans[i], &pt_ans[i - 1]) {
            lo = Some((crit[i - 1].clone(), true));
            absorbed[i - 1] = true;
        }
        if i < crit.len() && !absorbed[i] && is_constant_match(&open_ans[i], &pt_ans[i]) {
            hi = Some((crit[i].clone(), true));
            absorbed[i] = true;
        }
        if i > 0 && !absorbed[i - 1] {
            let c = crit[i - 1].clone();
            regions.push((
                Some((c.clone(), true)),
                Some((c, true)),
                pt_ans[i - 1].clone(),
            ));
            absorbed[i - 1] = true;
        }
        push_or_coalesce(&mut regions, lo, hi, open_ans[i].clone());
    }
    regions_to_branches(param, regions)
}

fn push_or_coalesce(
    regions: &mut Vec<CellRegion>,
    lo: Option<(Rat, bool)>,
    hi: Option<(Rat, bool)>,
    ans: Answer,
) {
    if let Some(prev) = regions.last_mut()
        && prev.2 == ans
        && let (Some((ph, phi)), Some((cl, cli))) = (&prev.1, &lo)
        && ph == cl
        && (*phi || *cli)
    {
        prev.1 = hi;
        return;
    }
    regions.push((lo, hi, ans));
}

fn regions_to_branches(param: &SymbolId, regions: Vec<CellRegion>) -> Vec<RawBranch> {
    regions
        .into_iter()
        .map(|(lo, hi, answer)| {
            let condition = match (&lo, &hi) {
                (Some((a, true)), Some((b, true))) if a == b => point_condition(param, a, &[]),
                _ => interval_condition(
                    param,
                    lo.as_ref().map(|(r, b)| (r, *b)),
                    hi.as_ref().map(|(r, b)| (r, *b)),
                    &[],
                ),
            };
            RawBranch { condition, answer }
        })
        .collect()
}

fn is_constant_match(open: &Answer, pt: &Answer) -> bool {
    if matches!(open, Answer::NoSolution { .. } | Answer::Identity(_)) {
        return open == pt;
    }
    if let (Answer::IntervalSet { intervals: a, .. }, Answer::IntervalSet { intervals: b, .. }) =
        (open, pt)
    {
        return a.len() == 1
            && b.len() == 1
            && a[0] == Interval::all_reals()
            && b[0] == Interval::all_reals();
    }
    false
}
