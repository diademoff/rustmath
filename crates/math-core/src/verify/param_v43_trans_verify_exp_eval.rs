//! Independent TCB expected-answer evaluator for Part A exponential verification.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Answer, Completeness, Expr, FuncKind, RelOp, Root, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_cert::{VExpAtom, VExpModel};
use super::exp_lift::{
    all_r, lift_eq_tcb, lift_ineq_tcb, lift_t_tcb, make_log_tcb, no_sol, x_rel_ans,
};
use super::util::{exact_sqrt_poly_tcb, flip_op, poly_ratio_tcb, rat_expr_tcb, rel_holds};

/// Builds the independently derived expected Part A exponential answer at `sample`.
pub(super) fn build_expected_exp(
    model: &VExpModel,
    var: &SymbolId,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    match model {
        VExpModel::ProdPosExp { root_e } => Some(Answer::RootSet {
            roots: vec![Root {
                expr: root_e.clone(),
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        }),
        VExpModel::VarBase { op, c_num, c_den } => {
            eval_var_base_tcb(*op, c_num, c_den, var, param, sample, at_pt)
        }
        VExpModel::ConstBasePow { op, base, rhs } => eval_const_base_pow_tcb(*op, base, rhs, var),
        VExpModel::PolyExp {
            op,
            atom,
            a,
            b,
            c,
            poles,
            abs_x,
        } => eval_poly_exp_tcb(*op, atom, a, b, c, poles, *abs_x, var, param, sample, at_pt),
    }
}

fn eval_const_base_pow_tcb(op: RelOp, base: &Rat, rhs: &Rat, var: &SymbolId) -> Option<Answer> {
    if base.is_one() {
        return Some(if rel_holds(op, Rat::one().cmp(rhs)) {
            all_r(op, var)
        } else {
            no_sol()
        });
    }
    if !rhs.is_positive() {
        return Some(if rel_holds(op, Ordering::Greater) {
            all_r(op, var)
        } else {
            no_sol()
        });
    }
    let x_op = if *base < Rat::one() { flip_op(op) } else { op };
    x_rel_ans(
        x_op,
        var,
        make_log_tcb(rat_expr_tcb(rhs), &rat_expr_tcb(base)),
    )
}

fn eval_var_base_tcb(
    op: RelOp,
    c_num: &UniPoly,
    c_den: &UniPoly,
    var: &SymbolId,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    let dv = c_den.eval_rat(sample).ok()?;
    if dv.is_zero() {
        return Some(no_sol());
    }
    let cv = c_num.eval_rat(sample).ok()?.checked_div(&dv).ok()?;
    if sample.is_one() {
        return Some(if rel_holds(op, Rat::one().cmp(&cv)) {
            all_r(op, var)
        } else {
            no_sol()
        });
    }
    if !cv.is_positive() {
        return Some(if rel_holds(op, Ordering::Greater) {
            all_r(op, var)
        } else {
            no_sol()
        });
    }
    let rhs_e = if at_pt {
        rat_expr_tcb(&cv)
    } else {
        poly_ratio_tcb(c_num, c_den, param?)?
    };
    let base_e = if at_pt {
        rat_expr_tcb(sample)
    } else {
        Expr::Symbol(param?.clone())
    };
    let x_op = if *sample < Rat::one() {
        flip_op(op)
    } else {
        op
    };
    x_rel_ans(x_op, var, make_log_tcb(rhs_e, &base_e))
}

#[allow(clippy::too_many_arguments)]
fn eval_poly_exp_tcb(
    op: RelOp,
    atom: &VExpAtom,
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    poles: &[Rat],
    abs_x: bool,
    var: &SymbolId,
    param: Option<&SymbolId>,
    sample: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    let (av, bv, cv) = (
        a.eval_rat(sample).ok()?,
        b.eval_rat(sample).ok()?,
        c.eval_rat(sample).ok()?,
    );
    if av.is_zero() {
        return eval_degen_exp_tcb(op, atom, b, c, poles, abs_x, var, param, &bv, &cv, at_pt);
    }
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(
            &a.checked_mul(c)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let dv = disc.eval_rat(sample).ok()?;
    if dv.is_negative() {
        return Some(if rel_holds(op, av.cmp(&Rat::zero())) {
            all_r(op, var)
        } else {
            no_sol()
        });
    }
    let roots = exp_quad_roots_tcb(a, b, &disc, param, sample, &av, &bv, &dv, at_pt)?;
    if op == RelOp::Eq {
        return lift_eq_tcb(atom, abs_x, poles, &roots);
    }
    lift_ineq_tcb(op, atom, &av, &roots, var)
}

#[allow(clippy::too_many_arguments)]
fn eval_degen_exp_tcb(
    op: RelOp,
    atom: &VExpAtom,
    b: &UniPoly,
    c: &UniPoly,
    poles: &[Rat],
    abs_x: bool,
    var: &SymbolId,
    param: Option<&SymbolId>,
    bv: &Rat,
    cv: &Rat,
    at_pt: bool,
) -> Option<Answer> {
    if bv.is_zero() {
        return Some(if rel_holds(op, cv.cmp(&Rat::zero())) {
            all_r(op, var)
        } else {
            no_sol()
        });
    }
    let tv = cv.neg_val().checked_div(bv).ok()?;
    let te = if at_pt {
        rat_expr_tcb(&tv)
    } else {
        poly_ratio_tcb(&c.checked_neg().ok()?, b, param?)?
    };
    if op == RelOp::Eq {
        let valid = if abs_x {
            tv >= Rat::one()
        } else {
            tv.is_positive()
        };
        return if !valid || poles.contains(&tv) {
            Some(no_sol())
        } else {
            lift_eq_tcb(atom, abs_x, poles, &[(QuadSurd::from_rat(&tv), te)])
        };
    }
    let t_op = if bv.is_negative() { flip_op(op) } else { op };
    if !tv.is_positive() {
        return Some(if rel_holds(t_op, Ordering::Greater) {
            all_r(op, var)
        } else {
            no_sol()
        });
    }
    let (xo, xe) = lift_t_tcb(t_op, te, atom)?;
    x_rel_ans(xo, var, xe)
}

#[allow(clippy::too_many_arguments)]
fn exp_quad_roots_tcb(
    a: &UniPoly,
    b: &UniPoly,
    disc: &UniPoly,
    param: Option<&SymbolId>,
    sample: &Rat,
    av: &Rat,
    bv: &Rat,
    dv: &Rat,
    at_pt: bool,
) -> Option<Vec<(QuadSurd, Expr)>> {
    let two = Rat::from_i64(2);
    let two_a = av.checked_mul(&two).ok()?;
    let mid = bv.neg_val().checked_div(&two_a).ok()?;
    if dv.is_zero() {
        let e = if at_pt {
            rat_expr_tcb(&mid)
        } else {
            poly_ratio_tcb(&b.checked_neg().ok()?, &a.checked_scale(&two).ok()?, param?)?
        };
        return Some(vec![(QuadSurd::from_rat(&mid), e)]);
    }
    let sd = QuadSurd::from_sqrt_rat(dv).ok()?;
    let delta = sd.checked_div(&QuadSurd::from_rat(&two_a)).ok()?;
    let ms = QuadSurd::from_rat(&mid);
    let (v1, v2) = if two_a.is_positive() {
        (ms.checked_sub(&delta).ok()?, ms.checked_add(&delta).ok()?)
    } else {
        (ms.checked_add(&delta).ok()?, ms.checked_sub(&delta).ok()?)
    };
    let (e1, e2) = if at_pt {
        (v1.to_expr(), v2.to_expr())
    } else {
        sym_exp_roots_tcb(a, b, disc, param?, sample, av)?
    };
    Some(vec![(v1, e1), (v2, e2)])
}

fn sym_exp_roots_tcb(
    a: &UniPoly,
    b: &UniPoly,
    disc: &UniPoly,
    p: &SymbolId,
    sample: &Rat,
    av: &Rat,
) -> Option<(Expr, Expr)> {
    let two = Rat::from_i64(2);
    let den = a.checked_scale(&two).ok()?;
    if let Some(q) = exact_sqrt_poly_tcb(disc) {
        let sign_flip = q.eval_rat(sample).ok()?.is_negative() ^ av.is_negative();
        let em = poly_ratio_tcb(&b.checked_neg().ok()?.checked_sub(&q).ok()?, &den, p)?;
        let ep = poly_ratio_tcb(&b.checked_neg().ok()?.checked_add(&q).ok()?, &den, p)?;
        return Some(if sign_flip { (ep, em) } else { (em, ep) });
    }
    let sd_e = Expr::func(FuncKind::Sqrt, vec![disc.to_expr(p)]);
    let nb = b.checked_neg().ok()?.to_expr(p);
    let de = den.to_expr(p);
    let mk = |s: i64| {
        Expr::mul(vec![
            Expr::add(vec![
                nb.clone(),
                Expr::mul(vec![Expr::int(s), sd_e.clone()]),
            ]),
            Expr::pow(de.clone(), Expr::int(-1)),
        ])
    };
    Some(if av.is_positive() {
        (mk(-1), mk(1))
    } else {
        (mk(1), mk(-1))
    })
}
