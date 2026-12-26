//! Independent TCB parser for extended variable-base log/exp inequality shapes
//! (`log_B(a^P) op 0`, `log_{B1}(c) op log_{B2}(c)`, nested `log_{B1}(log_{B2}(A)) op 0`,
//! and `B^E op 1` / `|B|^E op 1`).

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exact_eval;
use super::ineq_log_sum_parse::{has_var_log, rat_log_sum};
use super::ineq_varbase_verify::{
    VarBaseModel, flip_op, log_const_base, log_pair, push_base_req, push_rat_pos, rat_parts,
};

#[path = "ineq_varbase_verify_ext2.rs"]
mod ext2;

pub(super) fn parse_extended(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<VarBaseModel> {
    if let Some(m) = parse_exp_exp(op, left, right, var) {
        return Some(m);
    }
    for (o, l, r) in [(op, left, right), (flip_op(op), right, left)] {
        if let Some(m) = parse_recip_log(o, l, r, var) {
            return Some(m);
        }
        if let Some(m) = parse_log_exp_zero(o, l, r, var) {
            return Some(m);
        }
        if let Some(m) = ext2::parse_nested_log_zero(o, l, r, var) {
            return Some(m);
        }
        if let Some(m) = parse_pow_one(o, l, r, var) {
            return Some(m);
        }
        if let Some(m) = parse_log_even_pow_zero(o, l, r, var) {
            return Some(m);
        }
    }
    parse_same_const_arg_logs(op, left, right, var)
}

fn parse_exp_exp(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<VarBaseModel> {
    let (Expr::Pow(bl_e, pl_e), Expr::Pow(br_e, pr_e)) = (left, right) else {
        return None;
    };
    if !bl_e.free_symbols().contains(var)
        || (!pl_e.free_symbols().contains(var) && !pr_e.free_symbols().contains(var))
    {
        return None;
    }
    let ((bn1, bd1), (bn2, bd2), (pl_n, pl_d), (pr_n, pr_d)) = (
        rat_parts(bl_e, var)?,
        rat_parts(br_e, var)?,
        rat_parts(pl_e, var)?,
        rat_parts(pr_e, var)?,
    );
    if bn1.checked_mul(&bd2).ok()? != bn2.checked_mul(&bd1).ok()?
        || (bn1.degree().unwrap_or(0) == 0 && bd1.degree().unwrap_or(0) == 0)
    {
        return None;
    }
    let (mut pos, mut neq, mut req_pos, mut req_neq) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    push_rat_pos(
        &bn1,
        &bd1,
        bl_e,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
    );
    for d in [&pl_d, &pr_d] {
        if d.degree().unwrap_or(0) > 0 {
            neq.push(d.clone());
            req_neq.push(d.to_expr(var));
        }
    }
    let b_m1 = bn1.checked_sub(&bd1).ok()?;
    let diff = pl_n
        .checked_mul(&pr_d)
        .ok()?
        .checked_sub(&pr_n.checked_mul(&pl_d).ok()?)
        .ok()?;
    Some(VarBaseModel {
        op,
        equiv_factors: vec![b_m1, bd1, diff, pl_d, pr_d],
        pos_clauses: pos,
        neq_polys: neq,
        req_pos_exprs: req_pos,
        req_neq_exprs: req_neq,
    })
}

fn parse_recip_log(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<VarBaseModel> {
    let ((arg_l, a), (arg_r, base_r)) = (log_const_base(left)?, log_pair(right)?);
    if !base_r.free_symbols().contains(var) || !arg_r.free_symbols().is_empty() {
        return None;
    }
    let target = exact_eval::constant_rational(arg_r)?;
    let k = (-8..=8).find(|&k| a.checked_pow(k).ok().as_ref() == Some(&target))?;
    let b_l = UniPoly::from_expr(arg_l, var).ok()??;
    let b_r = UniPoly::from_expr(base_r, var).ok()??;
    if b_l != b_r || b_l.degree().unwrap_or(0) == 0 {
        return None;
    }
    let b_m1 = b_l.checked_sub(&UniPoly::one()).ok()?;
    let eff_op = if a < Rat::one() { flip_op(op) } else { op };
    let factors = if k <= 0 {
        vec![b_m1.clone()]
    } else {
        let m = (k as f64).sqrt().round() as i32;
        if m * m != k {
            return None;
        }
        let f1 = b_l
            .checked_sub(&UniPoly::constant(a.checked_pow(m).ok()?))
            .ok()?;
        let f2 = b_l
            .checked_sub(&UniPoly::constant(a.checked_pow(-m).ok()?))
            .ok()?;
        vec![b_m1.clone(), f1, f2]
    };
    Some(VarBaseModel {
        op: eff_op,
        equiv_factors: factors,
        pos_clauses: vec![vec![b_l]],
        neq_polys: vec![b_m1.clone()],
        req_pos_exprs: vec![base_r.clone()],
        req_neq_exprs: vec![b_m1.to_expr(var)],
    })
}

fn is_zero_const(e: &Expr) -> bool {
    exact_eval::constant_rational(e).is_some_and(|r| r.is_zero())
}

fn is_one_const(e: &Expr) -> bool {
    exact_eval::constant_rational(e).is_some_and(|r| r.is_one())
}

fn parse_log_exp_zero(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<VarBaseModel> {
    if !is_zero_const(right) {
        return None;
    }
    let (arg_e, base_e) = log_pair(left)?;
    let Expr::Pow(a_e, p_e) = arg_e else {
        return None;
    };
    let a = exact_eval::constant_rational(a_e)?;
    if !a.is_positive() || a.is_one() || !base_e.free_symbols().contains(var) {
        return None;
    }
    let ((bn, bd), (pn, pd)) = (rat_parts(base_e, var)?, rat_parts(p_e, var)?);
    let (mut pos, mut neq, mut req_pos, mut req_neq) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let b_m1 = push_base_req(
        &bn,
        &bd,
        base_e,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
    )?;
    if pd.degree().unwrap_or(0) > 0 {
        neq.push(pd.clone());
        req_neq.push(pd.to_expr(var));
    }
    let eff_op = if a < Rat::one() { flip_op(op) } else { op };
    Some(VarBaseModel {
        op: eff_op,
        equiv_factors: vec![b_m1, bd, pn, pd],
        pos_clauses: pos,
        neq_polys: neq,
        req_pos_exprs: req_pos,
        req_neq_exprs: req_neq,
    })
}

fn parse_same_const_arg_logs(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<VarBaseModel> {
    let ((al, bl), (ar, br)) = (log_pair(left)?, log_pair(right)?);
    if !al.free_symbols().is_empty() || !ar.free_symbols().is_empty() {
        return None;
    }
    let (cl, cr) = (
        exact_eval::constant_rational(al)?,
        exact_eval::constant_rational(ar)?,
    );
    if cl != cr || !cl.is_positive() || cl.is_one() {
        return None;
    }
    let ((bn1, bd1), (bn2, bd2)) = (rat_parts(bl, var)?, rat_parts(br, var)?);
    let (mut pos, mut neq, mut req_pos, mut req_neq) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let b1_m1 = push_base_req(
        &bn1,
        &bd1,
        bl,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
    )?;
    let b2_m1 = push_base_req(
        &bn2,
        &bd2,
        br,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
    )?;
    let b2_sub_b1 = bn2
        .checked_mul(&bd1)
        .ok()?
        .checked_sub(&bn1.checked_mul(&bd2).ok()?)
        .ok()?;
    let eff_op = if cl < Rat::one() { flip_op(op) } else { op };
    Some(VarBaseModel {
        op: eff_op,
        equiv_factors: vec![b2_sub_b1, b1_m1, b2_m1],
        pos_clauses: pos,
        neq_polys: neq,
        req_pos_exprs: req_pos,
        req_neq_exprs: req_neq,
    })
}

fn push_pow_base_factors(
    base_e: &Expr,
    var: &SymbolId,
    pos: &mut Vec<Vec<UniPoly>>,
    neq: &mut Vec<UniPoly>,
    req_pos: &mut Vec<Expr>,
    req_neq: &mut Vec<Expr>,
    factors: &mut Vec<UniPoly>,
) -> Option<()> {
    if let Expr::Func(FuncKind::Abs, args) = base_e
        && args.len() == 1
    {
        let (bn, bd) = rat_parts(&args[0], var)?;
        neq.push(bn.clone());
        req_neq.push(args[0].clone());
        if bd.degree().unwrap_or(0) > 0 {
            neq.push(bd.clone());
            req_neq.push(bd.to_expr(var));
        }
        factors.push(bn.checked_sub(&bd).ok()?);
        factors.push(bn.checked_add(&bd).ok()?);
        return Some(());
    }
    let (bn, bd) = rat_parts(base_e, var)?;
    push_rat_pos(&bn, &bd, base_e, var, pos, neq, req_pos, req_neq);
    factors.push(bn.checked_sub(&bd).ok()?);
    factors.push(bd);
    Some(())
}

fn parse_pow_one(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<VarBaseModel> {
    if !is_one_const(right) {
        return None;
    }
    let Expr::Pow(base_e, exp_e) = left else {
        return None;
    };
    if !base_e.free_symbols().contains(var) || !exp_e.free_symbols().contains(var) {
        return None;
    }
    let (mut pos, mut neq, mut req_pos, mut req_neq) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut factors = Vec::new();
    push_pow_base_factors(
        base_e,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
        &mut factors,
    )?;
    if has_var_log(exp_e, var) {
        let sub = rat_log_sum(exp_e, var)?;
        factors.push(sub.sign_poly);
        for p in sub.pos_polys {
            pos.push(vec![p]);
        }
        neq.extend(sub.neq_polys);
        req_pos.extend(sub.req_pos);
        req_neq.extend(sub.req_neq);
    } else {
        let (en, ed) = rat_parts(exp_e, var)?;
        if ed.degree().unwrap_or(0) > 0 {
            neq.push(ed.clone());
            req_neq.push(ed.to_expr(var));
        }
        factors.push(en);
        factors.push(ed);
    }
    Some(VarBaseModel {
        op,
        equiv_factors: factors,
        pos_clauses: pos,
        neq_polys: neq,
        req_pos_exprs: req_pos,
        req_neq_exprs: req_neq,
    })
}

fn parse_log_even_pow_zero(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<VarBaseModel> {
    if !is_zero_const(right) {
        return None;
    }
    let Expr::Pow(inner, exp) = left else {
        return None;
    };
    let k = exact_eval::constant_rational(exp)
        .filter(Rat::is_integer)
        .and_then(|r| r.numer().to_i64())?;
    if !(2..=8).contains(&k) || k % 2 != 0 {
        return None;
    }
    let (arg_e, base_e) = log_pair(inner)?;
    if !base_e.free_symbols().contains(var) || !arg_e.free_symbols().contains(var) {
        return None;
    }
    let ((bn, bd), (an, ad)) = (rat_parts(base_e, var)?, rat_parts(arg_e, var)?);
    let (mut pos, mut neq, mut req_pos, mut req_neq) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    push_base_req(
        &bn,
        &bd,
        base_e,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
    )?;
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
    let diff = an.checked_sub(&ad).ok()?;
    Some(VarBaseModel {
        op,
        equiv_factors: vec![diff.clone(), diff],
        pos_clauses: pos,
        neq_polys: neq,
        req_pos_exprs: req_pos,
        req_neq_exprs: req_neq,
    })
}
