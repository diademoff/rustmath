//! Independent TCB quadratic/biquadratic trig model extractor and root evaluator.
#![forbid(unsafe_code)]

use crate::ast::{Answer, BaseSet, Completeness, Domain, Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::trig_cert::{VLinAngle, VTrigAtom, VTrigModel};
use super::trig_quad_lift::{collect_trig_tcb, lift_tq_root, rw_trig_lin_tcb, rw_trig_sq_tcb};
use super::util::{
    diff_expr_tcb, exact_sqrt_poly_tcb, mp_to_const_uni_tcb, mp_to_uni_tcb, poly_ratio_tcb,
    rat_expr_tcb,
};

pub(super) fn extract_trig_quad_tcb(
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    param: Option<&SymbolId>,
) -> Option<VTrigModel> {
    let diff = diff_expr_tcb(lhs, rhs);
    let mut found = Vec::new();
    collect_trig_tcb(&diff, var, &mut found);
    found.sort_by_key(|a| a.1.k.abs());
    let (fk, angle) = found.first()?.clone();
    let t = SymbolId::new("__vtq");
    if matches!(fk, FuncKind::Sin | FuncKind::Cos)
        && let Some(rw) = rw_trig_sq_tcb(&diff, var, fk, &angle, &t)
        && !rw.free_symbols().contains(var)
        && let Some(m) = build_tq_model(
            &rw,
            &t,
            param,
            if fk == FuncKind::Sin {
                VTrigAtom::SinSq
            } else {
                VTrigAtom::CosSq
            },
            angle.clone(),
        )
    {
        return Some(m);
    }
    let rw = rw_trig_lin_tcb(&diff, var, fk, &angle, &t)?;
    if rw.free_symbols().contains(var) {
        return None;
    }
    let kind = match fk {
        FuncKind::Sin => VTrigAtom::Sin,
        FuncKind::Cos => VTrigAtom::Cos,
        FuncKind::Tan => VTrigAtom::Tan,
        FuncKind::Cot => VTrigAtom::Cot,
        _ => return None,
    };
    build_tq_model(&rw, &t, param, kind, angle)
}

fn build_tq_model(
    rw: &Expr,
    t: &SymbolId,
    param: Option<&SymbolId>,
    kind: VTrigAtom,
    angle: VLinAngle,
) -> Option<VTrigModel> {
    let mp = MultiPoly::from_expr(rw).ok()??;
    if mp.degree_in(t) > 2 {
        return None;
    }
    let cs = mp.coeffs_in(t);
    let to_u = |d: u32| -> Option<UniPoly> {
        let p = cs.get(&d).cloned().unwrap_or_else(MultiPoly::zero);
        match param {
            Some(sym) => mp_to_uni_tcb(&p, sym),
            None => mp_to_const_uni_tcb(&p),
        }
    };
    Some(VTrigModel::Quad {
        kind,
        angle,
        a: to_u(2)?,
        b: to_u(1)?,
        c: to_u(0)?,
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_tq_tcb(
    kind: VTrigAtom,
    angle: &VLinAngle,
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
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
    let roots = if av.is_zero() {
        if bv.is_zero() {
            return Some(if cv.is_zero() {
                Answer::Identity(Domain::real())
            } else {
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                }
            });
        }
        let tv = cv.neg_val().checked_div(&bv).ok()?;
        let te = if at_pt {
            rat_expr_tcb(&tv)
        } else {
            poly_ratio_tcb(&c.checked_neg().ok()?, b, param?)?
        };
        vec![(QuadSurd::from_rat(&tv), te)]
    } else {
        let Some(rs) = tq_quad_roots_tcb(a, b, c, param, sample, &av, &bv, at_pt)? else {
            return Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            });
        };
        rs
    };
    assemble_tq_fams(kind, angle, &roots, var)
}

fn assemble_tq_fams(
    kind: VTrigAtom,
    angle: &VLinAngle,
    roots: &[(QuadSurd, Expr)],
    var: &SymbolId,
) -> Option<Answer> {
    let k = SymbolId::new("k");
    let mut fams = Vec::new();
    for (v, e) in roots {
        fams.extend(lift_tq_root(kind, angle, v, e, &k)?);
    }
    if fams.is_empty() {
        return Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    }
    Some(Answer::PeriodicSet {
        var: var.clone(),
        families: fams,
        completeness: Completeness::Complete,
    })
}

#[allow(clippy::too_many_arguments)]
fn tq_quad_roots_tcb(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    param: Option<&SymbolId>,
    sample: &Rat,
    av: &Rat,
    bv: &Rat,
    at_pt: bool,
) -> Option<Option<Vec<(QuadSurd, Expr)>>> {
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
        return Some(None);
    }
    let two = Rat::from_i64(2);
    let two_a = av.checked_mul(&two).ok()?;
    let mid = bv.neg_val().checked_div(&two_a).ok()?;
    if dv.is_zero() {
        let te = if at_pt {
            rat_expr_tcb(&mid)
        } else {
            poly_ratio_tcb(&b.checked_neg().ok()?, &a.checked_scale(&two).ok()?, param?)?
        };
        return Some(Some(vec![(QuadSurd::from_rat(&mid), te)]));
    }
    let sd = QuadSurd::from_sqrt_rat(&dv).ok()?;
    let delta = sd.checked_div(&QuadSurd::from_rat(&two_a)).ok()?;
    let ms = QuadSurd::from_rat(&mid);
    let (v1, v2) = (ms.checked_sub(&delta).ok()?, ms.checked_add(&delta).ok()?);
    let (e1, e2) = if at_pt {
        (v1.to_expr(), v2.to_expr())
    } else {
        sym_tq_roots_tcb(a, b, &disc, param?, sample)?
    };
    Some(Some(vec![(v1, e1), (v2, e2)]))
}

fn sym_tq_roots_tcb(
    a: &UniPoly,
    b: &UniPoly,
    disc: &UniPoly,
    p: &SymbolId,
    sample: &Rat,
) -> Option<(Expr, Expr)> {
    let two = Rat::from_i64(2);
    let den = a.checked_scale(&two).ok()?;
    if let Some(q) = exact_sqrt_poly_tcb(disc) {
        let em = poly_ratio_tcb(&b.checked_neg().ok()?.checked_sub(&q).ok()?, &den, p)?;
        let ep = poly_ratio_tcb(&b.checked_neg().ok()?.checked_add(&q).ok()?, &den, p)?;
        return Some(if q.eval_rat(sample).ok()?.is_negative() {
            (ep, em)
        } else {
            (em, ep)
        });
    }
    let sde = Expr::func(FuncKind::Sqrt, vec![disc.to_expr(p)]);
    let nb = b.checked_neg().ok()?.to_expr(p);
    let de = den.to_expr(p);
    let mk = |s: i64| {
        Expr::mul(vec![
            Expr::add(vec![nb.clone(), Expr::mul(vec![Expr::int(s), sde.clone()])]),
            Expr::pow(de.clone(), Expr::int(-1)),
        ])
    };
    Some((mk(-1), mk(1)))
}
