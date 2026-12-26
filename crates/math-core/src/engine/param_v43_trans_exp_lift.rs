//! Lifting quadratic exponential `t`-roots and `t`-intervals back to `x` for `exp_quad`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Answer, Bound, Completeness, Endpoint, Expr, Interval, RelOp, Root, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::exp_cells::{all_reals_or_id, answer_from_x_rel, lift_t_to_x, no_sol};
use super::exp_quad::QuadExpModel;
use super::util::{make_log_expr, neg_expr, rel_holds};

type TSpan = (Option<(Expr, bool)>, Option<(Expr, bool)>);

/// Lifts positive `t`-roots (or `t >= 1` for `b^{|x|}`) back to a `RootSet` in `x`.
pub(super) fn lift_eq_roots(m: &QuadExpModel, roots: &[(QuadSurd, Expr)]) -> Option<Answer> {
    let mut out = Vec::new();
    let zero = QuadSurd::from_rat(&Rat::zero());
    let one = QuadSurd::from_rat(&Rat::one());
    for (v, e) in roots {
        if m.poles
            .iter()
            .any(|p| v.cmp_real(&QuadSurd::from_rat(p)).ok() == Some(Ordering::Equal))
        {
            continue;
        }
        if m.abs_x {
            match v.cmp_real(&one).ok()? {
                Ordering::Less => continue,
                Ordering::Equal => out.push(Root {
                    expr: Expr::int(0),
                    multiplicity: 1,
                }),
                Ordering::Greater => {
                    let lg = make_log_expr(e.clone(), &m.atom.base_expr);
                    out.push(Root {
                        expr: neg_expr(lg.clone()),
                        multiplicity: 1,
                    });
                    out.push(Root {
                        expr: lg,
                        multiplicity: 1,
                    });
                }
            }
        } else if v.cmp_real(&zero).ok()? == Ordering::Greater {
            let (_, x_expr) = lift_t_to_x(RelOp::Eq, e.clone(), &m.atom)?;
            out.push(Root {
                expr: x_expr,
                multiplicity: 1,
            });
        }
    }
    if out.is_empty() {
        return Some(no_sol());
    }
    out.sort_by(|a, b| a.expr.cmp(&b.expr));
    Some(Answer::RootSet {
        roots: out,
        completeness: Completeness::Complete,
    })
}

/// Lifts quadratic `t`-inequality intervals on `(0, +inf)` back to `IntervalSet` in `x`.
pub(super) fn lift_ineq_roots(
    m: &QuadExpModel,
    av: &Rat,
    roots: &[(QuadSurd, Expr)],
    var: &SymbolId,
) -> Option<Answer> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let pos_roots: Vec<&(QuadSurd, Expr)> = roots
        .iter()
        .filter(|(v, _)| v.cmp_real(&zero).ok() == Some(Ordering::Greater))
        .collect();
    let lead_ord = av.cmp(&Rat::zero());
    let inclusive = matches!(m.op, RelOp::Le | RelOp::Ge);
    let inside = rel_holds(m.op, lead_ord.reverse());
    let outside = rel_holds(m.op, lead_ord);
    if roots.len() == 1 {
        return lift_double_root_ineq(m, lead_ord, &pos_roots, var);
    }
    let t_ivs = build_pos_t_intervals(&pos_roots, outside, inside, inclusive);
    let rev = !m.atom.base_gt_one ^ m.atom.slope.is_negative();
    let mut x_ivs = Vec::new();
    for (lo, hi) in t_ivs {
        let mut xb_lo = match lo {
            None => Bound::neg_inf(),
            Some((e, inc)) => make_bound(lift_t_to_x(RelOp::Eq, e, &m.atom)?.1, inc),
        };
        let mut xb_hi = match hi {
            None => Bound::pos_inf(),
            Some((e, inc)) => make_bound(lift_t_to_x(RelOp::Eq, e, &m.atom)?.1, inc),
        };
        if rev {
            core::mem::swap(&mut xb_lo, &mut xb_hi);
            xb_lo = flip_inf(xb_lo, true);
            xb_hi = flip_inf(xb_hi, false);
        }
        x_ivs.push(Interval::new(xb_lo, xb_hi).ok()?);
    }
    if x_ivs.is_empty() {
        return Some(no_sol());
    }
    if rev {
        x_ivs.reverse();
    }
    Some(Answer::IntervalSet {
        var: var.clone(),
        intervals: x_ivs,
    })
}

fn lift_double_root_ineq(
    m: &QuadExpModel,
    lead_ord: Ordering,
    pos_roots: &[&(QuadSurd, Expr)],
    var: &SymbolId,
) -> Option<Answer> {
    let out_holds = rel_holds(m.op, lead_ord);
    let eq_holds = rel_holds(m.op, Ordering::Equal);
    if out_holds && eq_holds {
        return Some(all_reals_or_id(m.op, var));
    }
    if !out_holds && !eq_holds {
        return Some(no_sol());
    }
    let Some((_, r_expr)) = pos_roots.first() else {
        return Some(if out_holds {
            all_reals_or_id(m.op, var)
        } else {
            no_sol()
        });
    };
    let (_, x_e) = lift_t_to_x(RelOp::Eq, r_expr.clone(), &m.atom)?;
    if eq_holds {
        return Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::point(x_e)],
        });
    }
    answer_from_x_rel(RelOp::Neq, var, x_e)
}

fn build_pos_t_intervals(
    pos_roots: &[&(QuadSurd, Expr)],
    outside: bool,
    inside: bool,
    incl: bool,
) -> Vec<TSpan> {
    match pos_roots.len() {
        0 => {
            if outside {
                vec![(None, None)]
            } else {
                Vec::new()
            }
        }
        1 => {
            let r = pos_roots[0].1.clone();
            if inside && outside {
                vec![(None, None)]
            } else if inside {
                vec![(None, Some((r, incl)))]
            } else if outside {
                vec![(Some((r, incl)), None)]
            } else {
                Vec::new()
            }
        }
        2 => {
            let (r1, r2) = (pos_roots[0].1.clone(), pos_roots[1].1.clone());
            if inside && outside {
                vec![(None, None)]
            } else if inside {
                vec![(Some((r1, incl)), Some((r2, incl)))]
            } else if outside {
                vec![(None, Some((r1, incl))), (Some((r2, incl)), None)]
            } else {
                Vec::new()
            }
        }
        _ => Vec::new(),
    }
}

fn make_bound(e: Expr, incl: bool) -> Bound {
    if incl {
        Bound::closed(e)
    } else {
        Bound::open(e)
    }
}

fn flip_inf(b: Bound, is_lower: bool) -> Bound {
    match b.endpoint() {
        Endpoint::NegInf | Endpoint::PosInf => {
            if is_lower {
                Bound::neg_inf()
            } else {
                Bound::pos_inf()
            }
        }
        _ => b,
    }
}
