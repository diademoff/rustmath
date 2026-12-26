//! Independent TCB exponential lifting helpers for Part A exponential verification.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Domain, Endpoint, Expr, Interval, MathConst, RelOp, Root,
    SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::exp_cert::VExpAtom;
use super::util::{as_rat_tcb, exact_rat_log_tcb, flip_op, neg_expr_tcb, rat_expr_tcb, rel_holds};

type VSpan = (Option<(Expr, bool)>, Option<(Expr, bool)>);

pub(super) fn lift_eq_tcb(
    atom: &VExpAtom,
    abs_x: bool,
    poles: &[Rat],
    roots: &[(QuadSurd, Expr)],
) -> Option<Answer> {
    let (zero, one) = (
        QuadSurd::from_rat(&Rat::zero()),
        QuadSurd::from_rat(&Rat::one()),
    );
    let mut out = Vec::new();
    for (v, e) in roots {
        if poles
            .iter()
            .any(|p| v.cmp_real(&QuadSurd::from_rat(p)).ok() == Some(Ordering::Equal))
        {
            continue;
        }
        if abs_x {
            match v.cmp_real(&one).ok()? {
                Ordering::Less => continue,
                Ordering::Equal => out.push(Root {
                    expr: Expr::int(0),
                    multiplicity: 1,
                }),
                Ordering::Greater => {
                    let lg = make_log_tcb(e.clone(), &atom.base_e);
                    out.push(Root {
                        expr: neg_expr_tcb(lg.clone()),
                        multiplicity: 1,
                    });
                    out.push(Root {
                        expr: lg,
                        multiplicity: 1,
                    });
                }
            }
        } else if v.cmp_real(&zero).ok()? == Ordering::Greater {
            let (_, xe) = lift_t_tcb(RelOp::Eq, e.clone(), atom)?;
            out.push(Root {
                expr: xe,
                multiplicity: 1,
            });
        }
    }
    if out.is_empty() {
        return Some(no_sol());
    }
    Some(Answer::RootSet {
        roots: out,
        completeness: Completeness::Complete,
    })
}

pub(super) fn lift_ineq_tcb(
    op: RelOp,
    atom: &VExpAtom,
    av: &Rat,
    roots: &[(QuadSurd, Expr)],
    var: &SymbolId,
) -> Option<Answer> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let pos: Vec<&(QuadSurd, Expr)> = roots
        .iter()
        .filter(|(v, _)| v.cmp_real(&zero).ok() == Some(Ordering::Greater))
        .collect();
    let lead = av.cmp(&Rat::zero());
    if roots.len() == 1 {
        return lift_double_ineq_tcb(op, atom, lead, &pos, var);
    }
    let inc = matches!(op, RelOp::Le | RelOp::Ge);
    let spans = pos_t_spans_tcb(
        &pos,
        rel_holds(op, lead),
        rel_holds(op, lead.reverse()),
        inc,
    );
    lift_spans_to_x(spans, atom, var)
}

fn lift_spans_to_x(spans: Vec<VSpan>, atom: &VExpAtom, var: &SymbolId) -> Option<Answer> {
    let rev = !atom.base_gt1 ^ atom.slope.is_negative();
    let mut ivs = Vec::new();
    for (lo, hi) in spans {
        let mut bl = match lo {
            None => Bound::neg_inf(),
            Some((e, i)) => mk_b(lift_t_tcb(RelOp::Eq, e, atom)?.1, i),
        };
        let mut bh = match hi {
            None => Bound::pos_inf(),
            Some((e, i)) => mk_b(lift_t_tcb(RelOp::Eq, e, atom)?.1, i),
        };
        if rev {
            core::mem::swap(&mut bl, &mut bh);
            if matches!(bl.endpoint(), Endpoint::PosInf) {
                bl = Bound::neg_inf();
            }
            if matches!(bh.endpoint(), Endpoint::NegInf) {
                bh = Bound::pos_inf();
            }
        }
        ivs.push(Interval::new(bl, bh).ok()?);
    }
    if ivs.is_empty() {
        return Some(no_sol());
    }
    if rev {
        ivs.reverse();
    }
    Some(Answer::IntervalSet {
        var: var.clone(),
        intervals: ivs,
    })
}

fn lift_double_ineq_tcb(
    op: RelOp,
    atom: &VExpAtom,
    lead: Ordering,
    pos: &[&(QuadSurd, Expr)],
    var: &SymbolId,
) -> Option<Answer> {
    let outside = rel_holds(op, lead);
    let eq_h = rel_holds(op, Ordering::Equal);
    if outside && eq_h {
        return Some(all_r(op, var));
    }
    if !outside && !eq_h {
        return Some(no_sol());
    }
    let Some((_, re)) = pos.first() else {
        return Some(if outside { all_r(op, var) } else { no_sol() });
    };
    let (_, xe) = lift_t_tcb(RelOp::Eq, re.clone(), atom)?;
    if eq_h {
        Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::point(xe)],
        })
    } else {
        x_rel_ans(RelOp::Neq, var, xe)
    }
}

fn pos_t_spans_tcb(pos: &[&(QuadSurd, Expr)], out: bool, inside: bool, inc: bool) -> Vec<VSpan> {
    match pos.len() {
        0 => {
            if out {
                vec![(None, None)]
            } else {
                Vec::new()
            }
        }
        1 => {
            if inside && out {
                vec![(None, None)]
            } else if inside {
                vec![(None, Some((pos[0].1.clone(), inc)))]
            } else if out {
                vec![(Some((pos[0].1.clone(), inc)), None)]
            } else {
                Vec::new()
            }
        }
        2 => {
            if inside && out {
                vec![(None, None)]
            } else if inside {
                vec![(Some((pos[0].1.clone(), inc)), Some((pos[1].1.clone(), inc)))]
            } else if out {
                vec![
                    (None, Some((pos[0].1.clone(), inc))),
                    (Some((pos[1].1.clone(), inc)), None),
                ]
            } else {
                Vec::new()
            }
        }
        _ => Vec::new(),
    }
}

pub(super) fn lift_t_tcb(t_op: RelOp, te: Expr, atom: &VExpAtom) -> Option<(RelOp, Expr)> {
    let mut xo = if atom.base_gt1 { t_op } else { flip_op(t_op) };
    let lg = make_log_tcb(te, &atom.base_e);
    let sh = if atom.shift.is_zero() {
        lg
    } else {
        Expr::add(vec![lg, rat_expr_tcb(&atom.shift.neg_val())])
    };
    if atom.slope.is_negative() {
        xo = flip_op(xo);
    }
    let xe = if atom.slope.is_one() {
        sh
    } else {
        Expr::mul(vec![rat_expr_tcb(&atom.slope.checked_recip().ok()?), sh])
    };
    Some((xo, xe))
}

pub(super) fn make_log_tcb(arg: Expr, base: &Expr) -> Expr {
    if matches!(base, Expr::Const(MathConst::E)) {
        return Expr::ln(arg);
    }
    if let (Some(a), Some(b)) = (as_rat_tcb(&arg), as_rat_tcb(base))
        && let Some(k) = exact_rat_log_tcb(&a, &b)
    {
        return rat_expr_tcb(&k);
    }
    Expr::log(arg, base.clone())
}

pub(super) fn x_rel_ans(op: RelOp, var: &SymbolId, b: Expr) -> Option<Answer> {
    match op {
        RelOp::Eq => Some(Answer::RootSet {
            roots: vec![Root {
                expr: b,
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        }),
        RelOp::Neq => Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![
                Interval::new(Bound::neg_inf(), Bound::open(b.clone())).ok()?,
                Interval::new(Bound::open(b), Bound::pos_inf()).ok()?,
            ],
        }),
        RelOp::Lt => Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::new(Bound::neg_inf(), Bound::open(b)).ok()?],
        }),
        RelOp::Le => Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::new(Bound::neg_inf(), Bound::closed(b)).ok()?],
        }),
        RelOp::Gt => Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::new(Bound::open(b), Bound::pos_inf()).ok()?],
        }),
        RelOp::Ge => Some(Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::new(Bound::closed(b), Bound::pos_inf()).ok()?],
        }),
    }
}

fn mk_b(e: Expr, inc: bool) -> Bound {
    if inc {
        Bound::closed(e)
    } else {
        Bound::open(e)
    }
}

pub(super) fn no_sol() -> Answer {
    Answer::NoSolution {
        base_set: BaseSet::Real,
    }
}

pub(super) fn all_r(op: RelOp, var: &SymbolId) -> Answer {
    if op == RelOp::Eq {
        Answer::Identity(Domain::real())
    } else {
        Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::all_reals()],
        }
    }
}
