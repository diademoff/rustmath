//! Extended variable-base logarithmic and exponential inequality shapes:
//! - `log_{B(x)}(a^{P(x)}) op 0` (constant base `a > 0, a != 1`)
//! - `log_{B_1(x)}(c) op log_{B_2(x)}(c)` (same constant arg `c > 0, c != 1`)
//! - Nested `log_{B_1(x)}(log_{B_2(x)}(A(x))) op 0` (including `sqrt` arg & log outer base)
//! - `B(x)^{E(x)} op 1` and `|B(x)|^{E(x)} op 1` (rational or log-sum `E(x)`).

#![forbid(unsafe_code)]

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::flip_op;
use super::ineq_log_sum_parse::{has_var_log, push_unique, rationalize_log_sum};
use super::ineq_varbase::{
    Rationalized, const_rat, log_pair, push_base_guards, push_rat_pos, rat_parts,
};

pub(super) fn parse_extended(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    for (o, l, r) in [(op, left, right), (flip_op(op), right, left)] {
        if let Some(p) = try_varbase_log_exp_zero(o, l, r, var)? {
            return Ok(Some(p));
        }
        if let Some(p) = try_nested_log_zero(o, l, r, var)? {
            return Ok(Some(p));
        }
        if let Some(p) = try_varbase_pow_one(o, l, r, var)? {
            return Ok(Some(p));
        }
        if let Some(p) = try_log_even_pow_zero(o, l, r, var)? {
            return Ok(Some(p));
        }
    }
    try_same_const_arg_logs(op, left, right, var)
}

fn is_zero_const(expr: &Expr) -> bool {
    const_rat(expr).is_some_and(|r| r.is_zero())
}

fn is_one_const(expr: &Expr) -> bool {
    const_rat(expr).is_some_and(|r| r.is_one())
}

fn try_varbase_log_exp_zero(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    if !is_zero_const(right) {
        return Ok(None);
    }
    let Some((arg_e, base_e)) = log_pair(left) else {
        return Ok(None);
    };
    let Expr::Pow(a_e, p_e) = arg_e else {
        return Ok(None);
    };
    let Some(a) = const_rat(a_e) else {
        return Ok(None);
    };
    if !a.is_positive() || a.is_one() || !base_e.free_symbols().contains(var) {
        return Ok(None);
    }
    let (Some((bn, bd)), Some((pn, pd))) = (rat_parts(base_e, var)?, rat_parts(p_e, var)?) else {
        return Ok(None);
    };
    let (mut pos_clauses, mut neq_polys, mut guards) = (Vec::new(), Vec::new(), Vec::new());
    let b_m1 = push_base_guards(
        &bn,
        &bd,
        base_e,
        var,
        &mut pos_clauses,
        &mut neq_polys,
        &mut guards,
    )?;
    if pd.degree().unwrap_or(0) > 0 {
        neq_polys.push(pd.clone());
        push_unique(&mut guards, Constraint::non_zero(pd.to_expr(var)));
    }
    let eff_op = if a < Rat::one() { flip_op(op) } else { op };
    Ok(Some(Rationalized {
        op: eff_op,
        equiv_factors: vec![b_m1, bd, pn, pd],
        pos_clauses,
        neq_polys,
        guards,
    }))
}

fn try_same_const_arg_logs(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    let (Some((al, bl)), Some((ar, br))) = (log_pair(left), log_pair(right)) else {
        return Ok(None);
    };
    if !al.free_symbols().is_empty() || !ar.free_symbols().is_empty() {
        return Ok(None);
    }
    let (Some(cl), Some(cr)) = (const_rat(al), const_rat(ar)) else {
        return Ok(None);
    };
    if cl != cr || !cl.is_positive() || cl.is_one() {
        return Ok(None);
    }
    let (Some((bn1, bd1)), Some((bn2, bd2))) = (rat_parts(bl, var)?, rat_parts(br, var)?) else {
        return Ok(None);
    };
    let (mut pos_clauses, mut neq_polys, mut guards) = (Vec::new(), Vec::new(), Vec::new());
    let b1_m1 = push_base_guards(
        &bn1,
        &bd1,
        bl,
        var,
        &mut pos_clauses,
        &mut neq_polys,
        &mut guards,
    )?;
    let b2_m1 = push_base_guards(
        &bn2,
        &bd2,
        br,
        var,
        &mut pos_clauses,
        &mut neq_polys,
        &mut guards,
    )?;
    // sign(log_{B1}(c) - log_{B2}(c)) == sign((c - 1)(B2 - B1)(B1 - 1)(B2 - 1)).
    let b2_sub_b1 = bn2
        .checked_mul(&bd1)?
        .checked_sub(&bn1.checked_mul(&bd2)?)?;
    let eff_op = if cl < Rat::one() { flip_op(op) } else { op };
    Ok(Some(Rationalized {
        op: eff_op,
        equiv_factors: vec![b2_sub_b1, b1_m1, b2_m1],
        pos_clauses,
        neq_polys,
        guards,
    }))
}

/// Extracts `(is_sqrt, numer, denom, inner_expr)` from `P/Q` or `sqrt(P/Q)`.
fn arg_or_sqrt_parts(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<(bool, UniPoly, UniPoly, Expr)>, Unsupported> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
        && let Some((n, d)) = rat_parts(&args[0], var)?
    {
        return Ok(Some((true, n, d, args[0].clone())));
    }
    Ok(rat_parts(expr, var)?.map(|(n, d)| (false, n, d, expr.clone())))
}

/// Sign model of an outer base `B_1(x)` (either rational `P/Q`, `log_c(R)`, or `1/log_c(R)`).
struct OuterBaseSign {
    bm1_factors: Vec<UniPoly>,
    pos_clauses: Vec<Vec<UniPoly>>,
    neq_polys: Vec<UniPoly>,
    guards: Vec<Constraint>,
}

fn unwrap_recip(expr: &Expr) -> (bool, &Expr) {
    match expr {
        Expr::Pow(b, e) if const_rat(e) == Some(Rat::from_i64(-1)) => (true, b.as_ref()),
        Expr::Mul(xs)
            if xs.len() == 2
                && const_rat(&xs[0]) == Some(Rat::one())
                && matches!(&xs[1], Expr::Pow(_, e) if const_rat(e) == Some(Rat::from_i64(-1))) =>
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

fn parse_outer_base(base_e: &Expr, var: &SymbolId) -> Result<Option<OuterBaseSign>, Unsupported> {
    if let Some((bn, bd)) = rat_parts(base_e, var)? {
        let (mut pos, mut neq, mut guards) = (Vec::new(), Vec::new(), Vec::new());
        let bm1 = push_base_guards(&bn, &bd, base_e, var, &mut pos, &mut neq, &mut guards)?;
        return Ok(Some(OuterBaseSign {
            bm1_factors: vec![bm1, bd],
            pos_clauses: pos,
            neq_polys: neq,
            guards,
        }));
    }
    let (is_recip, inner_log) = unwrap_recip(base_e);
    let Some((arg_e, c_e)) = log_pair(inner_log) else {
        return Ok(None);
    };
    let Some(c) = const_rat(c_e).filter(|c| c.is_positive() && !c.is_one()) else {
        return Ok(None);
    };
    let Some((an, ad)) = rat_parts(arg_e, var)? else {
        return Ok(None);
    };
    let (mut pos, mut neq, mut guards) = (Vec::new(), Vec::new(), Vec::new());
    push_rat_pos(&an, &ad, arg_e, var, &mut pos, &mut neq, &mut guards);
    push_unique(&mut guards, Constraint::positive(base_e.clone()));
    push_unique(
        &mut guards,
        Constraint::non_zero(Expr::add(vec![base_e.clone(), Expr::int(-1)])),
    );
    let c_sign = if c > Rat::one() {
        UniPoly::one()
    } else {
        UniPoly::constant(Rat::from_i64(-1))
    };
    pos.push(vec![c_sign.clone(), an.checked_sub(&ad)?, ad.clone()]);
    let a_mc = an.checked_sub(&ad.checked_scale(&c)?)?;
    neq.push(a_mc.clone());
    let flip = if is_recip {
        UniPoly::constant(Rat::from_i64(-1))
    } else {
        UniPoly::one()
    };
    Ok(Some(OuterBaseSign {
        bm1_factors: vec![flip, c_sign, a_mc, ad],
        pos_clauses: pos,
        neq_polys: neq,
        guards,
    }))
}

fn finish_nested_inner_log(
    op: RelOp,
    inner_e: &Expr,
    arg2_e: &Expr,
    base2_e: &Expr,
    mut ob: OuterBaseSign,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    let (Some((b2n, b2d)), Some((is_sqrt, an, ad, raw_a))) =
        (rat_parts(base2_e, var)?, arg_or_sqrt_parts(arg2_e, var)?)
    else {
        return Ok(None);
    };
    let b2_m1 = if base2_e.free_symbols().contains(var) {
        push_base_guards(
            &b2n,
            &b2d,
            base2_e,
            var,
            &mut ob.pos_clauses,
            &mut ob.neq_polys,
            &mut ob.guards,
        )?
    } else if const_rat(base2_e).is_some_and(|c| c.is_positive() && !c.is_one()) {
        b2n.checked_sub(&b2d)?
    } else {
        return Ok(None);
    };
    push_rat_pos(
        &an,
        &ad,
        &raw_a,
        var,
        &mut ob.pos_clauses,
        &mut ob.neq_polys,
        &mut ob.guards,
    );
    push_unique(&mut ob.guards, Constraint::positive(inner_e.clone()));
    if is_sqrt {
        push_unique(&mut ob.guards, Constraint::positive(arg2_e.clone()));
    }
    ob.pos_clauses.push(vec![
        b2_m1.clone(),
        b2d.clone(),
        an.checked_sub(&ad)?,
        ad.clone(),
    ]);
    let a_sub_b2 = if is_sqrt {
        an.checked_mul(&b2d.checked_mul(&b2d)?)?
            .checked_sub(&ad.checked_mul(&b2n.checked_mul(&b2n)?)?)?
    } else {
        an.checked_mul(&b2d)?.checked_sub(&ad.checked_mul(&b2n)?)?
    };
    let mut factors = ob.bm1_factors;
    factors.extend([b2_m1, a_sub_b2, ad]);
    if !is_sqrt {
        factors.push(b2d);
    }
    Ok(Some(Rationalized {
        op,
        equiv_factors: factors,
        pos_clauses: ob.pos_clauses,
        neq_polys: ob.neq_polys,
        guards: ob.guards,
    }))
}

fn try_nested_log_zero(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    if !is_zero_const(right) {
        return Ok(None);
    }
    let Some((inner_e, outer_base_e)) = log_pair(left) else {
        return Ok(None);
    };
    let Some(mut ob) = parse_outer_base(outer_base_e, var)? else {
        return Ok(None);
    };
    if let Some((arg2_e, base2_e)) = log_pair(inner_e) {
        return finish_nested_inner_log(op, inner_e, arg2_e, base2_e, ob, var);
    }
    if rat_parts(outer_base_e, var)?.is_some() {
        return Ok(None);
    }
    let Some((an, ad)) = rat_parts(inner_e, var)? else {
        return Ok(None);
    };
    push_rat_pos(
        &an,
        &ad,
        inner_e,
        var,
        &mut ob.pos_clauses,
        &mut ob.neq_polys,
        &mut ob.guards,
    );
    let mut factors = ob.bm1_factors;
    factors.extend([an.checked_sub(&ad)?, ad]);
    Ok(Some(Rationalized {
        op,
        equiv_factors: factors,
        pos_clauses: ob.pos_clauses,
        neq_polys: ob.neq_polys,
        guards: ob.guards,
    }))
}

fn push_pow_one_exp(
    exp_e: &Expr,
    var: &SymbolId,
    equiv_factors: &mut Vec<UniPoly>,
    pos_clauses: &mut Vec<Vec<UniPoly>>,
    neq_polys: &mut Vec<UniPoly>,
    guards: &mut Vec<Constraint>,
) -> Result<bool, Unsupported> {
    if has_var_log(exp_e, var) {
        let Some(sub) = rationalize_log_sum(exp_e, var)? else {
            return Ok(false);
        };
        equiv_factors.push(sub.sign_poly);
        pos_clauses.extend(sub.pos_polys.into_iter().map(|p| vec![p]));
        neq_polys.extend(sub.neq_polys);
        sub.guards.into_iter().for_each(|g| push_unique(guards, g));
        return Ok(true);
    }
    let Some((en, ed)) = rat_parts(exp_e, var)? else {
        return Ok(false);
    };
    if ed.degree().unwrap_or(0) > 0 {
        neq_polys.push(ed.clone());
        push_unique(guards, Constraint::non_zero(ed.to_expr(var)));
    }
    equiv_factors.extend([en, ed]);
    Ok(true)
}

fn try_varbase_pow_one(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    let Expr::Pow(base_e, exp_e) = left else {
        return Ok(None);
    };
    if !is_one_const(right)
        || !base_e.free_symbols().contains(var)
        || !exp_e.free_symbols().contains(var)
    {
        return Ok(None);
    }
    let (mut pos_clauses, mut neq_polys, mut guards, mut equiv_factors) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    if let Expr::Func(FuncKind::Abs, args) = base_e.as_ref()
        && args.len() == 1
    {
        let Some((bn, bd)) = rat_parts(&args[0], var)? else {
            return Ok(None);
        };
        neq_polys.push(bn.clone());
        push_unique(&mut guards, Constraint::non_zero(args[0].clone()));
        if bd.degree().unwrap_or(0) > 0 {
            neq_polys.push(bd.clone());
            push_unique(&mut guards, Constraint::non_zero(bd.to_expr(var)));
        }
        equiv_factors.extend([bn.checked_sub(&bd)?, bn.checked_add(&bd)?]);
    } else if let Some((bn, bd)) = rat_parts(base_e, var)? {
        push_rat_pos(
            &bn,
            &bd,
            base_e,
            var,
            &mut pos_clauses,
            &mut neq_polys,
            &mut guards,
        );
        equiv_factors.extend([bn.checked_sub(&bd)?, bd]);
    } else {
        return Ok(None);
    }
    if !push_pow_one_exp(
        exp_e,
        var,
        &mut equiv_factors,
        &mut pos_clauses,
        &mut neq_polys,
        &mut guards,
    )? {
        return Ok(None);
    }
    Ok(Some(Rationalized {
        op,
        equiv_factors,
        pos_clauses,
        neq_polys,
        guards,
    }))
}

fn try_log_even_pow_zero(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    if !is_zero_const(right) {
        return Ok(None);
    }
    let Expr::Pow(inner, exp) = left else {
        return Ok(None);
    };
    let Some(k) = const_rat(exp)
        .filter(Rat::is_integer)
        .and_then(|r| r.numer().to_i64())
        .filter(|&k| (2..=8).contains(&k) && k % 2 == 0)
    else {
        return Ok(None);
    };
    let _ = k;
    let Some((arg_e, base_e)) = log_pair(inner) else {
        return Ok(None);
    };
    if !base_e.free_symbols().contains(var) || !arg_e.free_symbols().contains(var) {
        return Ok(None);
    }
    let (Some((bn, bd)), Some((an, ad))) = (rat_parts(base_e, var)?, rat_parts(arg_e, var)?) else {
        return Ok(None);
    };
    let (mut pos_clauses, mut neq_polys, mut guards) = (Vec::new(), Vec::new(), Vec::new());
    push_base_guards(
        &bn,
        &bd,
        base_e,
        var,
        &mut pos_clauses,
        &mut neq_polys,
        &mut guards,
    )?;
    push_rat_pos(
        &an,
        &ad,
        arg_e,
        var,
        &mut pos_clauses,
        &mut neq_polys,
        &mut guards,
    );
    let diff = an.checked_sub(&ad)?;
    Ok(Some(Rationalized {
        op,
        equiv_factors: vec![diff.clone(), diff],
        pos_clauses,
        neq_polys,
        guards,
    }))
}
