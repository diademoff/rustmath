//! Independent TCB critical parameter polynomial collector for Part A verification.
#![forbid(unsafe_code)]

use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::alg::{bipoly_disc_quad, bipoly_resultant_deg2, eval_bipoly_at_x_poly, wronskian_deg2};
use super::ir::{VBiPoly, VDom, VDomIv, VEnd, VNode, VPred, VRootCons};

pub(super) fn collect_param_dom_crit(dom: &VDom, out: &mut Vec<UniPoly>) {
    let p_uni =
        UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).unwrap_or_else(|_| UniPoly::zero());
    for pt in dom.finite_polys() {
        if let Ok(diff) = p_uni.checked_sub(pt) {
            push_nonconst(diff, out);
        }
    }
}

pub(super) fn collect_vnode_crit(node: &VNode, out: &mut Vec<UniPoly>) -> Option<()> {
    match node {
        VNode::Quant1D { dom, body, .. } | VNode::CardConst { dom, body, .. } => {
            let mut polys = Vec::new();
            collect_vpred_polys(body, &mut polys);
            add_system_crit(&polys, dom, out)?;
        }
        VNode::CardCmp {
            dom1,
            body1,
            dom2,
            body2,
            ..
        }
        | VNode::SetSubset {
            lhs_dom: dom1,
            lhs_body: body1,
            rhs_dom: dom2,
            rhs_body: body2,
            ..
        }
        | VNode::SetEq {
            lhs_dom: dom1,
            lhs_body: body1,
            rhs_dom: dom2,
            rhs_body: body2,
            ..
        } => add_vpair_crit((dom1, body1), (dom2, body2), out)?,
        other => collect_vnode_crit_ext(other, out)?,
    }
    Some(())
}

fn collect_vnode_crit_ext(node: &VNode, out: &mut Vec<UniPoly>) -> Option<()> {
    match node {
        VNode::EvenCardConst {
            shift,
            x_dom,
            u_poly,
            ..
        } => {
            add_even_crit(shift, x_dom, u_poly, out)?;
        }
        VNode::EvenCardCmp {
            shift,
            x_dom1,
            x_dom2,
            u_poly,
            ..
        } => {
            add_even_crit(shift, x_dom1, u_poly, out)?;
            add_even_crit(shift, x_dom2, u_poly, out)?;
        }
        VNode::RangeSubset {
            target,
            dom,
            num,
            den,
        } => {
            add_range_crit(target, dom, num, den, out)?;
        }
        VNode::RootLoc { quad, constraints } => add_root_loc_crit(quad, constraints, out)?,
        VNode::And(xs) | VNode::Or(xs) => {
            for item in xs {
                collect_vnode_crit(item, out)?;
            }
        }
        _ => {}
    }
    Some(())
}

fn add_vpair_crit(a: (&VDom, &VPred), b: (&VDom, &VPred), out: &mut Vec<UniPoly>) -> Option<()> {
    let mut polys = Vec::new();
    collect_vpred_polys(a.1, &mut polys);
    collect_vpred_polys(b.1, &mut polys);
    add_system_crit(&polys, a.0, out)?;
    add_system_crit(&polys, b.0, out)
}

fn collect_vpred_polys<'a>(pred: &'a VPred, out: &mut Vec<&'a VBiPoly>) {
    match pred {
        VPred::RatRel { num, den, .. } => {
            out.push(num);
            out.push(den);
        }
        VPred::FactoredRel {
            num_factors,
            den_factors,
            ..
        } => {
            for (bp, _) in num_factors.iter().chain(den_factors.iter()) {
                out.push(bp);
            }
        }
        VPred::And(xs) | VPred::Or(xs) => {
            for it in xs {
                collect_vpred_polys(it, out);
            }
        }
        VPred::Not(inner) => collect_vpred_polys(inner, out),
        VPred::Implies(a, b) => {
            collect_vpred_polys(a, out);
            collect_vpred_polys(b, out);
        }
        VPred::True => {}
    }
}

fn add_system_crit(polys: &[&VBiPoly], dom: &VDom, out: &mut Vec<UniPoly>) -> Option<()> {
    let ends = dom.finite_polys();
    for (i, p) in polys.iter().enumerate() {
        for c in &p.coeffs {
            push_nonconst(c.clone(), out);
        }
        if p.deg_x() == Some(2) {
            push_nonconst(bipoly_disc_quad(p)?, out);
        }
        for e in &ends {
            push_nonconst(eval_bipoly_at_x_poly(p, e)?, out);
            if p.deg_x() == Some(2) {
                let two_ae = p
                    .coeff(2)
                    .checked_mul(e)
                    .ok()?
                    .checked_scale(&Rat::from_i64(2))
                    .ok()?;
                push_nonconst(two_ae.checked_add(&p.coeff(1)).ok()?, out);
            }
        }
        for q in &polys[(i + 1)..] {
            if p.deg_x().is_some_and(|d| d >= 1) && q.deg_x().is_some_and(|d| d >= 1) {
                push_nonconst(bipoly_resultant_deg2(p, q)?, out);
            }
        }
    }
    for (i, e1) in ends.iter().enumerate() {
        for e2 in &ends[(i + 1)..] {
            push_nonconst(e1.checked_sub(e2).ok()?, out);
        }
    }
    Some(())
}

fn add_even_crit(
    shift: &UniPoly,
    x_dom: &VDom,
    u_poly: &VBiPoly,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    for c in &u_poly.coeffs {
        push_nonconst(c.clone(), out);
    }
    if u_poly.deg_x() == Some(2) {
        push_nonconst(bipoly_disc_quad(u_poly)?, out);
    }
    let ends = x_dom.finite_polys();
    for (i, e) in ends.iter().enumerate() {
        let diff = e.checked_sub(shift).ok()?;
        push_nonconst(diff.clone(), out);
        let u_val = diff.checked_mul(&diff).ok()?;
        push_nonconst(eval_bipoly_at_x_poly(u_poly, &u_val)?, out);
        for e2 in &ends[(i + 1)..] {
            push_nonconst(e.checked_sub(e2).ok()?, out);
        }
    }
    Some(())
}

fn add_range_crit(
    target: &VDomIv,
    dom: &VDom,
    num: &VBiPoly,
    den: &VBiPoly,
    out: &mut Vec<UniPoly>,
) -> Option<()> {
    if let (VEnd::Poly(lo), VEnd::Poly(hi)) = (&target.lo, &target.hi) {
        push_nonconst(lo.checked_sub(hi).ok()?, out);
    }
    let w = wronskian_deg2(num, den)?;
    add_system_crit(&[num, den, &w], dom, out)?;
    for end in [&target.lo, &target.hi] {
        let VEnd::Poly(y_poly) = end else {
            continue;
        };
        let len = num.coeffs.len().max(den.coeffs.len());
        let mut coeffs = Vec::with_capacity(len);
        for k in 0..len {
            let term = den.coeff(k).checked_mul(y_poly).ok()?;
            coeffs.push(num.coeff(k).checked_sub(&term).ok()?);
        }
        let shifted = VBiPoly::from_coeffs(coeffs);
        add_system_crit(&[&shifted, &w], dom, out)?;
    }
    Some(())
}

fn add_root_loc_crit(quad: &VBiPoly, cons: &[VRootCons], out: &mut Vec<UniPoly>) -> Option<()> {
    for c in &quad.coeffs {
        push_nonconst(c.clone(), out);
    }
    push_nonconst(bipoly_disc_quad(quad)?, out);
    for c in cons {
        if let VRootCons::CmpBound { bound, .. } = c {
            push_nonconst(eval_bipoly_at_x_poly(quad, bound)?, out);
            let two_ab = quad
                .coeff(2)
                .checked_mul(bound)
                .ok()?
                .checked_scale(&Rat::from_i64(2))
                .ok()?;
            push_nonconst(two_ab.checked_add(&quad.coeff(1)).ok()?, out);
        }
    }
    Some(())
}

fn push_nonconst(poly: UniPoly, out: &mut Vec<UniPoly>) {
    if poly.degree().is_some_and(|d| d >= 1) && !out.contains(&poly) {
        out.push(poly);
    }
}
