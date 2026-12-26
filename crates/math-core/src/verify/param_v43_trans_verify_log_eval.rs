//! Independent TCB expected-answer builders for Part A logarithmic verification.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Domain, Expr, FuncKind, Interval, RelOp, Root, SymbolId,
};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::log_cert::VLogModel;
use super::util::{flip_op, poly_ratio_tcb, rat_expr_tcb, rel_holds};

/// Independently constructs the expected Part A logarithmic answer at `sample`.
pub(super) fn build_expected_log(
    m: &VLogModel,
    var: &SymbolId,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    match m {
        VLogModel::ProdXLog { shift, .. } => eval_prod_x_log_tcb(shift, param, sample, at_pt),
        VLogModel::ProdConstLogParam { root_val, .. } => Some(if sample.is_one() {
            Answer::Identity(Domain::real())
        } else {
            Answer::RootSet {
                roots: vec![Root {
                    expr: rat_expr_tcb(root_val),
                    multiplicity: 1,
                }],
                completeness: Completeness::Complete,
            }
        }),
        VLogModel::ChangeBase {
            ref_base,
            c_const,
            p_coeff,
            rhs_val,
            crit_a,
            ..
        } => eval_cb_tcb(
            ref_base, c_const, p_coeff, rhs_val, crit_a, param, sample, at_pt,
        ),
        VLogModel::RecipLogXA { .. } => eval_recip_tcb(param, sample, at_pt),
        VLogModel::VarBaseLin { op, d, k, .. } => {
            eval_var_base_lin_tcb(*op, d, *k, var, param, sample, at_pt)
        }
        VLogModel::VarBaseSumTwo { op, d1, d2, k, .. } => {
            eval_var_base_sum_tcb(*op, d1, d2, *k, var, param, sample, at_pt)
        }
        VLogModel::FixedLin {
            op,
            base_gt1,
            rhs_lift,
            a,
            b,
        } => eval_fixed_lin_tcb(*op, *base_gt1, rhs_lift, a, b, var, param, sample, at_pt),
        VLogModel::PolyLogX {
            op,
            base_e,
            base_gt1,
            a,
            b,
        } => eval_poly_log_tcb(*op, base_e, *base_gt1, a, b, var, param, sample, at_pt),
    }
}

fn eval_prod_x_log_tcb(
    shift: &Rat,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    let dom_cut = shift.neg_val();
    let log_zero = Rat::one().checked_sub(shift).ok()?;
    let mut roots = vec![Root {
        expr: rat_expr_tcb(&log_zero),
        multiplicity: 1,
    }];
    if sample > &dom_cut && sample != &log_zero {
        roots.push(Root {
            expr: if at_pt {
                rat_expr_tcb(sample)
            } else {
                Expr::Symbol(param?.clone())
            },
            multiplicity: 1,
        });
    }
    Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    })
}

#[allow(clippy::too_many_arguments)]
fn eval_cb_tcb(
    ref_base: &Rat,
    c_const: &Rat,
    p_coeff: &Rat,
    rhs_val: &Rat,
    crit_a: &Rat,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    if param.is_none() && p_coeff.is_zero() {
        if c_const.is_zero() {
            return Some(if rhs_val.is_zero() {
                Answer::Identity(Domain::real())
            } else {
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                }
            });
        }
        let exp = rhs_val.checked_div(c_const).ok()?;
        let x_e = Expr::pow(rat_expr_tcb(ref_base), rat_expr_tcb(&exp));
        return Some(Answer::RootSet {
            roots: vec![Root {
                expr: x_e,
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        });
    }
    if sample == crit_a {
        return Some(if rhs_val.is_zero() {
            Answer::Identity(Domain::real())
        } else {
            Answer::NoSolution {
                base_set: BaseSet::Real,
            }
        });
    }
    let base_e = rat_expr_tcb(ref_base);
    let a_e = if at_pt {
        rat_expr_tcb(sample)
    } else {
        Expr::Symbol(param?.clone())
    };
    let log_a = Expr::log(a_e, base_e.clone());
    let num = Expr::mul(vec![rat_expr_tcb(rhs_val), log_a.clone()]);
    let den = Expr::add(vec![
        Expr::mul(vec![rat_expr_tcb(c_const), log_a]),
        rat_expr_tcb(p_coeff),
    ]);
    let x_e = Expr::pow(base_e, Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]));
    Some(Answer::RootSet {
        roots: vec![Root {
            expr: x_e,
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    })
}

fn eval_recip_tcb(param: Option<&SymbolId>, sample: &Rat, at_pt: bool) -> Option<Answer> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    if sample > &half {
        return Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    }
    if sample == &half {
        return Some(Answer::RootSet {
            roots: vec![Root {
                expr: rat_expr_tcb(&half),
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        });
    }
    let ae = if at_pt {
        rat_expr_tcb(sample)
    } else {
        Expr::Symbol(param?.clone())
    };
    let disc = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-4), Expr::pow(ae, Expr::int(2))]),
    ]);
    let sd = Expr::func(FuncKind::Sqrt, vec![disc]);
    let r1 = Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), sd.clone()]),
        ]),
    ]);
    let r2 = Expr::mul(vec![Expr::rat(1, 2), Expr::add(vec![Expr::int(1), sd])]);
    Some(Answer::RootSet {
        roots: vec![
            Root {
                expr: r1,
                multiplicity: 1,
            },
            Root {
                expr: r2,
                multiplicity: 1,
            },
        ],
        completeness: Completeness::Complete,
    })
}

fn eval_var_base_lin_tcb(
    op: RelOp,
    d: &Rat,
    k: i64,
    var: &SymbolId,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    let ae = if at_pt {
        rat_expr_tcb(sample)
    } else {
        Expr::Symbol(param?.clone())
    };
    let ak = match k {
        0 => Expr::int(1),
        1 => ae,
        _ => Expr::pow(ae, Expr::int(k)),
    };
    let rx = Expr::add(vec![rat_expr_tcb(d), ak]);
    if op == RelOp::Eq {
        return Some(Answer::RootSet {
            roots: vec![Root {
                expr: rx,
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        });
    }
    let eff = if *sample < Rat::one() {
        flip_op(op)
    } else {
        op
    };
    ray_lower_tcb(eff, var, rat_expr_tcb(d), rx)
}

#[allow(clippy::too_many_arguments)]
fn eval_var_base_sum_tcb(
    op: RelOp,
    d1: &Rat,
    d2: &Rat,
    k: i64,
    var: &SymbolId,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    let ae = if at_pt {
        rat_expr_tcb(sample)
    } else {
        Expr::Symbol(param?.clone())
    };
    let diff = d1.checked_sub(d2).ok()?;
    let dsq = diff.checked_mul(&diff).ok()?;
    let disc = Expr::add(vec![
        rat_expr_tcb(&dsq),
        Expr::mul(vec![Expr::int(4), Expr::pow(ae, Expr::int(k))]),
    ]);
    let sum = d1.checked_add(d2).ok()?;
    let rp = Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![
            rat_expr_tcb(&sum),
            Expr::func(FuncKind::Sqrt, vec![disc]),
        ]),
    ]);
    if op == RelOp::Eq {
        return Some(Answer::RootSet {
            roots: vec![Root {
                expr: rp,
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        });
    }
    let eff = if *sample < Rat::one() {
        flip_op(op)
    } else {
        op
    };
    ray_lower_tcb(eff, var, rat_expr_tcb(d1), rp)
}

#[allow(clippy::too_many_arguments)]
fn eval_fixed_lin_tcb(
    op: RelOp,
    base_gt1: bool,
    rhs_lift: &Rat,
    a: &UniPoly,
    b: &UniPoly,
    var: &SymbolId,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    let lift_op = if base_gt1 { op } else { flip_op(op) };
    let (av, bv) = (a.eval_rat(sample).ok()?, b.eval_rat(sample).ok()?);
    if av.is_zero() {
        if !bv.is_positive() || !rel_holds(lift_op, bv.cmp(rhs_lift)) {
            return Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            });
        }
        return Some(if lift_op == RelOp::Eq {
            Answer::Identity(Domain::real())
        } else {
            Answer::IntervalSet {
                var: var.clone(),
                intervals: vec![Interval::all_reals()],
            }
        });
    }
    let (dom_e, root_e) = if at_pt {
        (
            rat_expr_tcb(&bv.neg_val().checked_div(&av).ok()?),
            rat_expr_tcb(&rhs_lift.checked_sub(&bv).ok()?.checked_div(&av).ok()?),
        )
    } else {
        let p = param?;
        let d_e = poly_ratio_tcb(&b.checked_neg().ok()?, a, p)?;
        let num = UniPoly::constant(rhs_lift.clone()).checked_sub(b).ok()?;
        let r_e = poly_ratio_tcb(&num, a, p)?;
        (d_e, r_e)
    };
    if lift_op == RelOp::Eq {
        return Some(Answer::RootSet {
            roots: vec![Root {
                expr: root_e,
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        });
    }
    if av.is_positive() {
        ray_lower_tcb(lift_op, var, dom_e, root_e)
    } else {
        ray_upper_tcb(flip_op(lift_op), var, root_e, dom_e)
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_poly_log_tcb(
    op: RelOp,
    base_e: &Expr,
    base_gt1: bool,
    a: &UniPoly,
    b: &UniPoly,
    var: &SymbolId,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    let (av, bv) = (a.eval_rat(sample).ok()?, b.eval_rat(sample).ok()?);
    if av.is_zero() {
        if !rel_holds(op, bv.cmp(&Rat::zero())) {
            return Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            });
        }
        return Some(if op == RelOp::Eq {
            Answer::Identity(Domain::real())
        } else {
            Answer::IntervalSet {
                var: var.clone(),
                intervals: vec![Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf()).ok()?],
            }
        });
    }
    let t_e = if at_pt {
        rat_expr_tcb(&bv.neg_val().checked_div(&av).ok()?)
    } else {
        poly_ratio_tcb(&b.checked_neg().ok()?, a, param?)?
    };
    let xe = Expr::pow(base_e.clone(), t_e);
    let mut xo = if av.is_negative() { flip_op(op) } else { op };
    if !base_gt1 {
        xo = flip_op(xo);
    }
    if xo == RelOp::Eq {
        return Some(Answer::RootSet {
            roots: vec![Root {
                expr: xe,
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        });
    }
    ray_lower_tcb(xo, var, Expr::int(0), xe)
}

fn ray_lower_tcb(op: RelOp, var: &SymbolId, dom_lo: Expr, rx: Expr) -> Option<Answer> {
    let ivs = match op {
        RelOp::Gt => vec![Interval::new(Bound::open(rx), Bound::pos_inf()).ok()?],
        RelOp::Ge => vec![Interval::new(Bound::closed(rx), Bound::pos_inf()).ok()?],
        RelOp::Lt => vec![Interval::new(Bound::open(dom_lo), Bound::open(rx)).ok()?],
        RelOp::Le => vec![Interval::new(Bound::open(dom_lo), Bound::closed(rx)).ok()?],
        RelOp::Neq => vec![
            Interval::new(Bound::open(dom_lo), Bound::open(rx.clone())).ok()?,
            Interval::new(Bound::open(rx), Bound::pos_inf()).ok()?,
        ],
        RelOp::Eq => return None,
    };
    Some(Answer::IntervalSet {
        var: var.clone(),
        intervals: ivs,
    })
}

fn ray_upper_tcb(op: RelOp, var: &SymbolId, rx: Expr, dom_hi: Expr) -> Option<Answer> {
    let ivs = match op {
        RelOp::Lt => vec![Interval::new(Bound::neg_inf(), Bound::open(rx)).ok()?],
        RelOp::Le => vec![Interval::new(Bound::neg_inf(), Bound::closed(rx)).ok()?],
        RelOp::Gt => vec![Interval::new(Bound::open(rx), Bound::open(dom_hi)).ok()?],
        RelOp::Ge => vec![Interval::new(Bound::closed(rx), Bound::open(dom_hi)).ok()?],
        RelOp::Neq => vec![
            Interval::new(Bound::neg_inf(), Bound::open(rx.clone())).ok()?,
            Interval::new(Bound::open(rx), Bound::open(dom_hi)).ok()?,
        ],
        RelOp::Eq => return None,
    };
    Some(Answer::IntervalSet {
        var: var.clone(),
        intervals: ivs,
    })
}
