//! Parametric linear absolute-value inequality solver for:
//! - `c * |p*x + q| + R(a) op 0` (nonzero rational `c, p`, polynomial `R(a)`)
//! - `L(a) * |p*x + q| + c op 0` (linear `L(a)`, nonzero rational `p, c`).
#![forbid(unsafe_code)]

use crate::ast::{Answer, Bound, Expr, FuncKind, Interval, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::ineq_param::{Branch, branch, condition, flip, guard, obligation_for};
use super::ineq_param_quad::{all_reals, no_solution};
use super::poly_extract::rat_expr;

pub(super) struct ParamAbsForm {
    pub(super) op: RelOp,
    pub(super) p: Rat,
    pub(super) q: Rat,
    pub(super) abs_coeff: MultiPoly,
    pub(super) rest: MultiPoly,
}

fn linear_var_poly(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let mp = MultiPoly::from_expr(expr).ok()??;
    if !mp.to_expr().free_symbols().iter().all(|s| s == var) {
        return None;
    }
    let coeffs = mp.coeffs_in(var);
    if coeffs.keys().any(|&d| d > 1) {
        return None;
    }
    let p = coeffs.get(&1)?.as_constant()?.clone();
    if p.is_zero() {
        return None;
    }
    let q = coeffs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    if p.is_negative() {
        Some((p.neg_val(), q.neg_val()))
    } else {
        Some((p, q))
    }
}

fn replace_abs_with_sym(expr: &Expr, target: &Expr, sym: &SymbolId) -> Expr {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 && &args[0] == target => {
            Expr::Symbol(sym.clone())
        }
        Expr::Add(v) => Expr::add(
            v.iter()
                .map(|c| replace_abs_with_sym(c, target, sym))
                .collect(),
        ),
        Expr::Mul(v) => Expr::mul(
            v.iter()
                .map(|c| replace_abs_with_sym(c, target, sym))
                .collect(),
        ),
        Expr::Pow(a, b) => Expr::pow(
            replace_abs_with_sym(a, target, sym),
            replace_abs_with_sym(b, target, sym),
        ),
        Expr::Rel(op, a, b) => Expr::rel(
            *op,
            replace_abs_with_sym(a, target, sym),
            replace_abs_with_sym(b, target, sym),
        ),
        Expr::Func(k, v) => Expr::func(
            *k,
            v.iter()
                .map(|c| replace_abs_with_sym(c, target, sym))
                .collect(),
        ),
        other => other.clone(),
    }
}

pub(super) fn parse_param_abs(input: &Expr, var: &SymbolId) -> Option<ParamAbsForm> {
    let Expr::Rel(op, left, right) = input else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let abs_arg = super::abs_eq_general::single_abs_arg(input, var)?;
    let (p, q) = linear_var_poly(&abs_arg, var)?;
    let marker = SymbolId::new("__abs_slot__");
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    let replaced = replace_abs_with_sym(&residual, &abs_arg, &marker);
    if replaced.free_symbols().contains(var) {
        return None;
    }
    let poly = MultiPoly::from_expr(&replaced).ok()??;
    let coeffs = poly.coeffs_in(&marker);
    if coeffs.keys().any(|&d| d > 1) {
        return None;
    }
    let abs_coeff = coeffs.get(&1)?.clone();
    if abs_coeff.is_zero() {
        return None;
    }
    let rest = coeffs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let mut params = abs_coeff.to_expr().free_symbols();
    params.extend(rest.to_expr().free_symbols());
    if params.len() != 1 || params.contains(var) {
        return None;
    }
    let param = params.into_iter().next()?;
    let valid_shape = (abs_coeff.as_constant().is_some() && rest.degree_in(&param) <= 2)
        || (abs_coeff.degree_in(&param) == 1 && rest.as_constant().is_some());
    valid_shape.then_some(ParamAbsForm {
        op: *op,
        p,
        q,
        abs_coeff,
        rest,
    })
}

pub(crate) fn is_supported(input: &Expr, var: &SymbolId) -> bool {
    parse_param_abs(input, var).is_some()
}

fn lin_bound(p: &Rat, q: &Rat, radius: &Expr, neg_radius: bool) -> Result<Expr, Unsupported> {
    let r_part = if neg_radius {
        Expr::mul(vec![Expr::int(-1), radius.clone()])
    } else {
        radius.clone()
    };
    let numer = if q.is_zero() {
        r_part
    } else {
        Expr::add(vec![r_part, rat_expr(&q.neg_val())])
    };
    if p.is_one() {
        canon(&numer)
    } else {
        let inv = Rat::one()
            .checked_div(p)
            .map_err(super::poly_extract::num_error)?;
        canon(&Expr::mul(vec![rat_expr(&inv), numer]))
    }
}

fn abs_pos_radius_answer(
    var: &SymbolId,
    op: RelOp,
    p: &Rat,
    q: &Rat,
    radius: &Expr,
) -> Result<Answer, Unsupported> {
    let lo = lin_bound(p, q, radius, true)?;
    let hi = lin_bound(p, q, radius, false)?;
    let intervals = match op {
        RelOp::Lt => vec![Interval::new(Bound::open(lo), Bound::open(hi))?],
        RelOp::Le => vec![Interval::new(Bound::closed(lo), Bound::closed(hi))?],
        RelOp::Gt => vec![
            Interval::new(Bound::neg_inf(), Bound::open(lo))?,
            Interval::new(Bound::open(hi), Bound::pos_inf())?,
        ],
        RelOp::Ge => vec![
            Interval::new(Bound::neg_inf(), Bound::closed(lo))?,
            Interval::new(Bound::closed(hi), Bound::pos_inf())?,
        ],
        RelOp::Eq | RelOp::Neq => return Err(Unsupported::OutOfScope("param_abs_op")),
    };
    Ok(Answer::IntervalSet {
        var: var.clone(),
        intervals,
    })
}

fn zero_radius_answer(var: &SymbolId, op: RelOp, p: &Rat, q: &Rat) -> Result<Answer, Unsupported> {
    let center = lin_bound(p, q, &Expr::int(0), false)?;
    Ok(match op {
        RelOp::Lt => no_solution(),
        RelOp::Le => Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::point(center)],
        },
        RelOp::Gt => Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![
                Interval::new(Bound::neg_inf(), Bound::open(center.clone()))?,
                Interval::new(Bound::open(center), Bound::pos_inf())?,
            ],
        },
        RelOp::Ge => all_reals(var),
        RelOp::Eq | RelOp::Neq => return Err(Unsupported::OutOfScope("param_abs_op")),
    })
}

fn const_coeff_branches(
    op: RelOp,
    c: &Rat,
    p: &Rat,
    q: &Rat,
    rest: &MultiPoly,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    let eff_op = if c.is_negative() { flip(op) } else { op };
    let inv = Rat::one()
        .checked_div(c)
        .map_err(super::poly_extract::num_error)?;
    let rhs_poly = rest.checked_neg()?.checked_scale(&inv)?;
    let rhs_expr = canon(&rhs_poly.to_expr())?;
    let pos_ans = abs_pos_radius_answer(var, eff_op, p, q, &rhs_expr)?;
    let neg_ans = match eff_op {
        RelOp::Lt | RelOp::Le => no_solution(),
        RelOp::Gt | RelOp::Ge => all_reals(var),
        RelOp::Eq | RelOp::Neq => return Ok(Vec::new()),
    };
    if let Some((q_poly, scale)) = super::parametric_guards::perfect_square_poly(&rhs_poly) {
        let zero_ans = zero_radius_answer(var, eff_op, p, q)?;
        return perfect_square_abs_branches(
            eff_op,
            &q_poly,
            scale.is_negative(),
            &pos_ans,
            &neg_ans,
            &zero_ans,
        );
    }
    let pos_branch = branch(
        condition(vec![guard(RelOp::Gt, &rhs_poly)?]),
        pos_ans.clone(),
        obligation_for(&pos_ans),
    );
    match eff_op {
        RelOp::Lt | RelOp::Ge => Ok(vec![
            branch(
                condition(vec![guard(RelOp::Le, &rhs_poly)?]),
                neg_ans.clone(),
                obligation_for(&neg_ans),
            ),
            pos_branch,
        ]),
        RelOp::Le | RelOp::Gt => {
            let zero_ans = zero_radius_answer(var, eff_op, p, q)?;
            Ok(vec![
                branch(
                    condition(vec![guard(RelOp::Lt, &rhs_poly)?]),
                    neg_ans.clone(),
                    obligation_for(&neg_ans),
                ),
                branch(
                    condition(vec![guard(RelOp::Eq, &rhs_poly)?]),
                    zero_ans.clone(),
                    obligation_for(&zero_ans),
                ),
                pos_branch,
            ])
        }
        RelOp::Eq | RelOp::Neq => Ok(Vec::new()),
    }
}

fn perfect_square_abs_branches(
    eff_op: RelOp,
    q_poly: &MultiPoly,
    neg_scale: bool,
    pos_ans: &Answer,
    neg_ans: &Answer,
    zero_ans: &Answer,
) -> Result<Vec<Branch>, Unsupported> {
    if neg_scale {
        return match eff_op {
            RelOp::Lt | RelOp::Ge => Ok(vec![branch(
                condition(Vec::new()),
                neg_ans.clone(),
                obligation_for(neg_ans),
            )]),
            RelOp::Le | RelOp::Gt => Ok(vec![
                branch(
                    condition(vec![guard(RelOp::Neq, q_poly)?]),
                    neg_ans.clone(),
                    obligation_for(neg_ans),
                ),
                branch(
                    condition(vec![guard(RelOp::Eq, q_poly)?]),
                    zero_ans.clone(),
                    obligation_for(zero_ans),
                ),
            ]),
            RelOp::Eq | RelOp::Neq => Ok(Vec::new()),
        };
    }
    Ok(vec![
        branch(
            condition(vec![guard(RelOp::Neq, q_poly)?]),
            pos_ans.clone(),
            obligation_for(pos_ans),
        ),
        branch(
            condition(vec![guard(RelOp::Eq, q_poly)?]),
            zero_ans.clone(),
            obligation_for(zero_ans),
        ),
    ])
}

fn linear_coeff_branches(
    op: RelOp,
    coeff: &MultiPoly,
    p: &Rat,
    q: &Rat,
    c: &Rat,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    let mut out = Vec::new();
    let z_ans = {
        let sign = c.cmp(&Rat::zero());
        let holds = match op {
            RelOp::Lt => sign.is_lt(),
            RelOp::Le => !sign.is_gt(),
            RelOp::Gt => sign.is_gt(),
            RelOp::Ge => !sign.is_lt(),
            RelOp::Eq | RelOp::Neq => false,
        };
        if holds { all_reals(var) } else { no_solution() }
    };
    out.push(branch(
        condition(vec![guard(RelOp::Eq, coeff)?]),
        z_ans.clone(),
        obligation_for(&z_ans),
    ));
    let neg_c = c.neg_val();
    for (g_op, eff_op, sign_mul) in [(RelOp::Gt, op, 1i64), (RelOp::Lt, flip(op), -1i64)] {
        let radius_sign = neg_c
            .checked_mul(&Rat::from_i64(sign_mul))
            .map_err(super::poly_extract::num_error)?;
        let ans = if radius_sign.is_positive() {
            let rad = canon(&Expr::mul(vec![
                rat_expr(&neg_c),
                Expr::pow(coeff.to_expr(), Expr::int(-1)),
            ]))?;
            abs_pos_radius_answer(var, eff_op, p, q, &rad)?
        } else if radius_sign.is_zero() {
            zero_radius_answer(var, eff_op, p, q)?
        } else if matches!(eff_op, RelOp::Lt | RelOp::Le) {
            no_solution()
        } else {
            all_reals(var)
        };
        out.push(branch(
            condition(vec![guard(g_op, coeff)?]),
            ans.clone(),
            obligation_for(&ans),
        ));
    }
    Ok(out)
}

/// Solves a parametric linear absolute-value inequality into conditional branches.
pub(super) fn branches(input: &Expr, var: &SymbolId) -> Result<Option<Vec<Branch>>, Unsupported> {
    let Some(form) = parse_param_abs(input, var) else {
        return Ok(None);
    };
    if let Some(c) = form.abs_coeff.as_constant() {
        return Ok(Some(const_coeff_branches(
            form.op, c, &form.p, &form.q, &form.rest, var,
        )?));
    }
    if let Some(c) = form.rest.as_constant() {
        return Ok(Some(linear_coeff_branches(
            form.op,
            &form.abs_coeff,
            &form.p,
            &form.q,
            c,
            var,
        )?));
    }
    Ok(None)
}
