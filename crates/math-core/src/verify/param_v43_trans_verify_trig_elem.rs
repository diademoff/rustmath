//! Independent TCB elementary trigonometric expected-answer builders.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Domain, Expr, FuncKind, Interval, MathConst, RelOp, Root,
    SymbolId,
};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::trig_cert::{VLinAngle, VTrigModel};
use super::trig_extra::{lift_fam_tcb, lift_piv_tcb};
use super::trig_quad::eval_tq_tcb;
use super::util::{diff_expr_tcb, neg_expr_tcb, pi_expr_tcb, rat_expr_tcb};

/// Independently constructs the expected Part A trigonometric/inverse-trig answer at `sample`.
pub(super) fn build_expected_trig(
    m: &VTrigModel,
    var: &SymbolId,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    match m {
        VTrigModel::Elem {
            op,
            kind,
            angle,
            f_poly,
            f_expr,
        } => eval_elem_trig_tcb(*op, *kind, angle, f_poly, f_expr, var, sample, at_pt),
        VTrigModel::InvProdParam { kind, root_val, .. } => {
            let z = if *kind == FuncKind::Acos {
                Rat::one()
            } else {
                Rat::zero()
            };
            Some(if sample == &z {
                Answer::Identity(Domain::real())
            } else {
                Answer::RootSet {
                    roots: vec![Root {
                        expr: rat_expr_tcb(root_val),
                        multiplicity: 1,
                    }],
                    completeness: Completeness::Complete,
                }
            })
        }
        VTrigModel::InvProdX { kind, shift, .. } => {
            eval_inv_prod_x_tcb(*kind, shift, param, sample, at_pt)
        }
        VTrigModel::Quad {
            kind,
            angle,
            a,
            b,
            c,
        } => eval_tq_tcb(*kind, angle, a, b, c, var, param, sample, at_pt),
        VTrigModel::SinShiftSum { .. } => None,
    }
}

fn eval_inv_prod_x_tcb(
    kind: FuncKind,
    shift: &Rat,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    let z = if kind == FuncKind::Acos {
        Rat::one()
    } else {
        Rat::zero()
    };
    let lo = Rat::from_i64(-1).checked_sub(shift).ok()?;
    let hi = Rat::one().checked_sub(shift).ok()?;
    let ir = z.checked_sub(shift).ok()?;
    let mut roots = vec![Root {
        expr: rat_expr_tcb(&ir),
        multiplicity: 1,
    }];
    if sample >= &lo && sample <= &hi && sample != &ir {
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
fn eval_elem_trig_tcb(
    op: RelOp,
    kind: FuncKind,
    angle: &VLinAngle,
    f_poly: &UniPoly,
    f_expr: &Expr,
    var: &SymbolId,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    let k = SymbolId::new("k");
    let fv = f_poly.eval_rat(sample).ok()?;
    let fe = if at_pt {
        rat_expr_tcb(&fv)
    } else {
        f_expr.clone()
    };
    if matches!(kind, FuncKind::Tan | FuncKind::Cot) {
        return eval_tan_cot_tcb(op, kind == FuncKind::Tan, angle, fe, var, &k);
    }
    let is_sin = kind == FuncKind::Sin;
    if op == RelOp::Eq {
        return eval_sin_cos_eq_tcb(is_sin, angle, &fv, fe, var, &k);
    }
    eval_sin_cos_ineq_tcb(op, is_sin, angle, &fv, fe, var, &k)
}

fn eval_tan_cot_tcb(
    op: RelOp,
    is_tan: bool,
    angle: &VLinAngle,
    fe: Expr,
    var: &SymbolId,
    k: &SymbolId,
) -> Option<Answer> {
    let hp = pi_expr_tcb(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let pi = Expr::constant(MathConst::Pi);
    let inv = Expr::func(
        if is_tan {
            FuncKind::Atan
        } else {
            FuncKind::Acot
        },
        vec![fe],
    );
    if op == RelOp::Eq {
        return Some(Answer::PeriodicSet {
            var: var.clone(),
            families: vec![lift_fam_tcb(inv, &Rat::one(), angle, k)?],
            completeness: Completeness::Complete,
        });
    }
    let (lo, hi, lc, hc) = if is_tan {
        match op {
            RelOp::Ge => (inv, hp, true, false),
            RelOp::Gt => (inv, hp, false, false),
            RelOp::Le => (neg_expr_tcb(hp), inv, false, true),
            RelOp::Lt => (neg_expr_tcb(hp), inv, false, false),
            _ => return None,
        }
    } else {
        match op {
            RelOp::Ge => (Expr::int(0), inv, false, true),
            RelOp::Gt => (Expr::int(0), inv, false, false),
            RelOp::Le => (inv, pi, true, false),
            RelOp::Lt => (inv, pi, false, false),
            _ => return None,
        }
    };
    Some(Answer::PeriodicIntervalSet {
        var: var.clone(),
        intervals: vec![lift_piv_tcb(lo, hi, lc, hc, &Rat::one(), angle, k)?],
    })
}

fn eval_sin_cos_eq_tcb(
    is_sin: bool,
    angle: &VLinAngle,
    fv: &Rat,
    fe: Expr,
    var: &SymbolId,
    k: &SymbolId,
) -> Option<Answer> {
    let (neg1, one, two) = (Rat::from_i64(-1), Rat::one(), Rat::from_i64(2));
    if *fv < neg1 || *fv > one {
        return Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    }
    let hp = pi_expr_tcb(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let pi = Expr::constant(MathConst::Pi);
    let fams = if *fv == neg1 {
        vec![lift_fam_tcb(
            if is_sin { neg_expr_tcb(hp) } else { pi },
            &two,
            angle,
            k,
        )?]
    } else if *fv == one {
        vec![lift_fam_tcb(
            if is_sin { hp } else { Expr::int(0) },
            &two,
            angle,
            k,
        )?]
    } else if is_sin {
        let a = Expr::func(FuncKind::Asin, vec![fe]);
        vec![
            lift_fam_tcb(a.clone(), &two, angle, k)?,
            lift_fam_tcb(diff_expr_tcb(&pi, &a), &two, angle, k)?,
        ]
    } else {
        let b = Expr::func(FuncKind::Acos, vec![fe]);
        vec![
            lift_fam_tcb(neg_expr_tcb(b.clone()), &two, angle, k)?,
            lift_fam_tcb(b, &two, angle, k)?,
        ]
    };
    Some(Answer::PeriodicSet {
        var: var.clone(),
        families: fams,
        completeness: Completeness::Complete,
    })
}

fn eval_sin_cos_ineq_tcb(
    op: RelOp,
    is_sin: bool,
    angle: &VLinAngle,
    fv: &Rat,
    fe: Expr,
    var: &SymbolId,
    k: &SymbolId,
) -> Option<Answer> {
    let (neg1, one) = (Rat::from_i64(-1), Rat::one());
    let all_r = Answer::IntervalSet {
        var: var.clone(),
        intervals: vec![Interval::all_reals()],
    };
    let ns = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    if *fv < neg1 {
        return Some(if matches!(op, RelOp::Ge | RelOp::Gt) {
            all_r
        } else {
            ns
        });
    }
    if *fv > one {
        return Some(if matches!(op, RelOp::Le | RelOp::Lt) {
            all_r
        } else {
            ns
        });
    }
    if *fv == neg1 || *fv == one {
        return eval_sin_cos_boundary_tcb(op, is_sin, *fv == one, angle, var, k);
    }
    sin_cos_ineq_interior_tcb(op, is_sin, angle, fe, var, k)
}

fn eval_sin_cos_boundary_tcb(
    op: RelOp,
    is_sin: bool,
    at_pos1: bool,
    angle: &VLinAngle,
    var: &SymbolId,
    k: &SymbolId,
) -> Option<Answer> {
    let two = Rat::from_i64(2);
    let hp = pi_expr_tcb(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let thp = pi_expr_tcb(&Rat::new(Int::from_i64(3), Int::from_i64(2)).ok()?);
    let (pi, two_pi) = (Expr::constant(MathConst::Pi), pi_expr_tcb(&two));
    let all_r = Answer::IntervalSet {
        var: var.clone(),
        intervals: vec![Interval::all_reals()],
    };
    let ns = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    let mk_pi = |lo, hi| {
        Some(Answer::PeriodicIntervalSet {
            var: var.clone(),
            intervals: vec![lift_piv_tcb(lo, hi, false, false, &two, angle, k)?],
        })
    };
    let mk_ps = |b| {
        Some(Answer::PeriodicSet {
            var: var.clone(),
            families: vec![lift_fam_tcb(b, &two, angle, k)?],
            completeness: Completeness::Complete,
        })
    };
    if !at_pos1 {
        return match (is_sin, op) {
            (_, RelOp::Ge) => Some(all_r),
            (_, RelOp::Lt) => Some(ns),
            (true, RelOp::Gt) => mk_pi(neg_expr_tcb(hp), thp),
            (true, RelOp::Le) => mk_ps(neg_expr_tcb(hp)),
            (false, RelOp::Gt) => mk_pi(neg_expr_tcb(pi.clone()), pi),
            (false, RelOp::Le) => mk_ps(pi),
            _ => None,
        };
    }
    match (is_sin, op) {
        (_, RelOp::Le) => Some(all_r),
        (_, RelOp::Gt) => Some(ns),
        (true, RelOp::Ge) => mk_ps(hp),
        (true, RelOp::Lt) => mk_pi(neg_expr_tcb(thp), hp),
        (false, RelOp::Ge) => mk_ps(Expr::int(0)),
        (false, RelOp::Lt) => mk_pi(Expr::int(0), two_pi),
        _ => None,
    }
}

fn sin_cos_ineq_interior_tcb(
    op: RelOp,
    is_sin: bool,
    angle: &VLinAngle,
    fe: Expr,
    var: &SymbolId,
    k: &SymbolId,
) -> Option<Answer> {
    let two = Rat::from_i64(2);
    let (pi, two_pi) = (Expr::constant(MathConst::Pi), pi_expr_tcb(&two));
    let (lo, hi, cl) = if is_sin {
        let a = Expr::func(FuncKind::Asin, vec![fe]);
        match op {
            RelOp::Ge => (a.clone(), diff_expr_tcb(&pi, &a), true),
            RelOp::Gt => (a.clone(), diff_expr_tcb(&pi, &a), false),
            RelOp::Lt => (
                Expr::add(vec![neg_expr_tcb(pi), neg_expr_tcb(a.clone())]),
                a,
                false,
            ),
            RelOp::Le => (
                Expr::add(vec![neg_expr_tcb(pi), neg_expr_tcb(a.clone())]),
                a,
                true,
            ),
            _ => return None,
        }
    } else {
        let b = Expr::func(FuncKind::Acos, vec![fe]);
        match op {
            RelOp::Ge => (neg_expr_tcb(b.clone()), b, true),
            RelOp::Gt => (neg_expr_tcb(b.clone()), b, false),
            RelOp::Lt => (b.clone(), diff_expr_tcb(&two_pi, &b), false),
            RelOp::Le => (b.clone(), diff_expr_tcb(&two_pi, &b), true),
            _ => return None,
        }
    };
    Some(Answer::PeriodicIntervalSet {
        var: var.clone(),
        intervals: vec![lift_piv_tcb(lo, hi, cl, cl, &two, angle, k)?],
    })
}
