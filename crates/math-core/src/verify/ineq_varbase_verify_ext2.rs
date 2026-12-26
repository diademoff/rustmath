//! Independent TCB parser for nested variable-base log inequality shapes
//! (`log_{B1}(log_{B2}(A)) op 0` including `sqrt` arg & log outer base).

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::exact_eval;
use super::super::ineq_varbase_verify::{
    VarBaseModel, log_pair, push_base_req, push_rat_pos, rat_parts,
};
use super::is_zero_const;

fn arg_or_sqrt_parts(expr: &Expr, var: &SymbolId) -> Option<(bool, UniPoly, UniPoly, Expr)> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
        && let Some((n, d)) = rat_parts(&args[0], var)
    {
        return Some((true, n, d, args[0].clone()));
    }
    rat_parts(expr, var).map(|(n, d)| (false, n, d, expr.clone()))
}

struct OuterBaseModel {
    bm1_factors: Vec<UniPoly>,
    pos_clauses: Vec<Vec<UniPoly>>,
    neq_polys: Vec<UniPoly>,
    req_pos: Vec<Expr>,
    req_neq: Vec<Expr>,
}

fn unwrap_recip(expr: &Expr) -> (bool, &Expr) {
    match expr {
        Expr::Pow(b, e) if exact_eval::constant_rational(e) == Some(Rat::from_i64(-1)) => {
            (true, b.as_ref())
        }
        Expr::Mul(xs)
            if xs.len() == 2
                && exact_eval::constant_rational(&xs[0]) == Some(Rat::one())
                && matches!(
                    &xs[1],
                    Expr::Pow(_, e) if exact_eval::constant_rational(e) == Some(Rat::from_i64(-1))
                ) =>
        {
            if let Expr::Pow(b, _) = &xs[1] {
                (true, b.as_ref())
            } else {
                (false, expr)
            }
        }
        other => (false, other),
    }
}

fn parse_recip_log_outer_base(base_e: &Expr, var: &SymbolId) -> Option<OuterBaseModel> {
    let (is_recip, inner_log) = unwrap_recip(base_e);
    let (arg_e, c_e) = log_pair(inner_log)?;
    let c = exact_eval::constant_rational(c_e).filter(|c| c.is_positive() && !c.is_one())?;
    let (an, ad) = rat_parts(arg_e, var)?;
    let (mut pos, mut neq, mut req_pos, mut req_neq) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    push_rat_pos(
        &an,
        &ad,
        arg_e,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
    );
    req_pos.push(base_e.clone());
    req_neq.push(Expr::add(vec![base_e.clone(), Expr::int(-1)]));
    let c_sign = if c > Rat::one() {
        UniPoly::one()
    } else {
        UniPoly::constant(Rat::from_i64(-1))
    };
    pos.push(vec![c_sign.clone(), an.checked_sub(&ad).ok()?, ad.clone()]);
    let a_mc = an.checked_sub(&ad.checked_scale(&c).ok()?).ok()?;
    neq.push(a_mc.clone());
    let flip = if is_recip {
        UniPoly::constant(Rat::from_i64(-1))
    } else {
        UniPoly::one()
    };
    Some(OuterBaseModel {
        bm1_factors: vec![flip, c_sign, a_mc, ad],
        pos_clauses: pos,
        neq_polys: neq,
        req_pos,
        req_neq,
    })
}

fn parse_outer_base(base_e: &Expr, var: &SymbolId) -> Option<OuterBaseModel> {
    if let Some((bn, bd)) = rat_parts(base_e, var) {
        let (mut pos, mut neq, mut req_pos, mut req_neq) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let bm1 = push_base_req(
            &bn,
            &bd,
            base_e,
            var,
            &mut pos,
            &mut neq,
            &mut req_pos,
            &mut req_neq,
        )?;
        return Some(OuterBaseModel {
            bm1_factors: vec![bm1, bd],
            pos_clauses: pos,
            neq_polys: neq,
            req_pos,
            req_neq,
        });
    }
    parse_recip_log_outer_base(base_e, var)
}

fn resolve_inner_base(
    base2_e: &Expr,
    b2n: &UniPoly,
    b2d: &UniPoly,
    ob: &mut OuterBaseModel,
    var: &SymbolId,
) -> Option<UniPoly> {
    if base2_e.free_symbols().contains(var) {
        push_base_req(
            b2n,
            b2d,
            base2_e,
            var,
            &mut ob.pos_clauses,
            &mut ob.neq_polys,
            &mut ob.req_pos,
            &mut ob.req_neq,
        )
    } else if exact_eval::constant_rational(base2_e).is_some_and(|c| c.is_positive() && !c.is_one())
    {
        b2n.checked_sub(b2d).ok()
    } else {
        None
    }
}

fn finish_nested_inner(
    op: RelOp,
    inner_e: &Expr,
    arg2_e: &Expr,
    base2_e: &Expr,
    mut ob: OuterBaseModel,
    var: &SymbolId,
) -> Option<VarBaseModel> {
    let ((b2n, b2d), (is_sqrt, an, ad, raw_a)) =
        (rat_parts(base2_e, var)?, arg_or_sqrt_parts(arg2_e, var)?);
    let b2_m1 = resolve_inner_base(base2_e, &b2n, &b2d, &mut ob, var)?;
    push_rat_pos(
        &an,
        &ad,
        &raw_a,
        var,
        &mut ob.pos_clauses,
        &mut ob.neq_polys,
        &mut ob.req_pos,
        &mut ob.req_neq,
    );
    ob.req_pos.push(inner_e.clone());
    ob.pos_clauses.push(vec![
        b2_m1.clone(),
        b2d.clone(),
        an.checked_sub(&ad).ok()?,
        ad.clone(),
    ]);
    let a_sub_b2 = if is_sqrt {
        an.checked_mul(&b2d.checked_mul(&b2d).ok()?)
            .ok()?
            .checked_sub(&ad.checked_mul(&b2n.checked_mul(&b2n).ok()?).ok()?)
            .ok()?
    } else {
        an.checked_mul(&b2d)
            .ok()?
            .checked_sub(&ad.checked_mul(&b2n).ok()?)
            .ok()?
    };
    let mut factors = ob.bm1_factors;
    factors.extend([b2_m1, a_sub_b2, ad]);
    if !is_sqrt {
        factors.push(b2d);
    }
    Some(VarBaseModel {
        op,
        equiv_factors: factors,
        pos_clauses: ob.pos_clauses,
        neq_polys: ob.neq_polys,
        req_pos_exprs: ob.req_pos,
        req_neq_exprs: ob.req_neq,
    })
}

pub(super) fn parse_nested_log_zero(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<VarBaseModel> {
    if !is_zero_const(right) {
        return None;
    }
    let (inner_e, outer_base_e) = log_pair(left)?;
    let mut ob = parse_outer_base(outer_base_e, var)?;
    if let Some((arg2_e, base2_e)) = log_pair(inner_e) {
        return finish_nested_inner(op, inner_e, arg2_e, base2_e, ob, var);
    }
    if rat_parts(outer_base_e, var).is_some() {
        return None;
    }
    let (an, ad) = rat_parts(inner_e, var)?;
    push_rat_pos(
        &an,
        &ad,
        inner_e,
        var,
        &mut ob.pos_clauses,
        &mut ob.neq_polys,
        &mut ob.req_pos,
        &mut ob.req_neq,
    );
    let mut factors = ob.bm1_factors;
    factors.extend([an.checked_sub(&ad).ok()?, ad]);
    Some(VarBaseModel {
        op,
        equiv_factors: factors,
        pos_clauses: ob.pos_clauses,
        neq_polys: ob.neq_polys,
        req_pos_exprs: ob.req_pos,
        req_neq_exprs: ob.req_neq,
    })
}
