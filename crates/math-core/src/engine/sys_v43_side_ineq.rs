//! Side-inequality filtering, tight SOS quadratic-inequality point systems,
//! and exact integer floor/ceil bound helpers for `sys_v43_constrained`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    Constraint, Domain, Expr, Opts, RelOp, Solution, StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::constrained::{IntSetKind, IntSpec};
use super::eval::{exact_cmp_real, expr_from_rat, rat_from_expr, tuple_satisfies_all};
use super::guards::{collect_intrinsic_guards, real_vars_of};
use super::helpers::{
    Tuple, build_root_solution, build_tuple_solution, diff_expr, extract_tuples, solve_sub_clean,
    sub_expr, sub_one, subproof_from,
};
use super::sym_poly::isolate_linear_var_poly;
use super::sym_sos::unique_pd_quad_zero;

/// Exact ceiling integer `k >= expr` (or `k > expr` when `!inclusive`).
pub(super) fn ceil_expr(expr: &Expr, inclusive: bool) -> Option<i64> {
    if let Some(r) = rat_from_expr(expr) {
        let q = r.numer().checked_div_euclid(&r.denom()).ok()?.to_i64()?;
        let rem = r.numer().checked_rem_euclid(&r.denom()).ok()?;
        return Some(if !rem.is_zero() || !inclusive {
            q + 1
        } else {
            q
        });
    }
    bracket_int_bound(expr, true, inclusive)
}

/// Exact floor integer `k <= expr` (or `k < expr` when `!inclusive`).
pub(super) fn floor_expr(expr: &Expr, inclusive: bool) -> Option<i64> {
    if let Some(r) = rat_from_expr(expr) {
        let q = r.numer().checked_div_euclid(&r.denom()).ok()?.to_i64()?;
        let rem = r.numer().checked_rem_euclid(&r.denom()).ok()?;
        return Some(if rem.is_zero() && !inclusive {
            q - 1
        } else {
            q
        });
    }
    bracket_int_bound(expr, false, inclusive)
}

fn bracket_int_bound(expr: &Expr, is_ceil: bool, inclusive: bool) -> Option<i64> {
    let (mut lo, mut hi) = (-256i64, 256i64);
    if exact_cmp_real(expr, &Expr::int(lo)) == Some(Ordering::Less)
        || exact_cmp_real(expr, &Expr::int(hi)) == Some(Ordering::Greater)
    {
        return None;
    }
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        match exact_cmp_real(&Expr::int(mid), expr)? {
            Ordering::Less => lo = mid,
            Ordering::Greater => hi = mid,
            Ordering::Equal => {
                return Some(if inclusive {
                    mid
                } else if is_ceil {
                    mid + 1
                } else {
                    mid - 1
                });
            }
        }
    }
    Some(if is_ceil { hi } else { lo })
}

/// Extracts exact 1-variable integer bounds from linear intrinsic domain guards and inequalities.
pub(super) fn intrinsic_1var_int_box(
    rels: &[Expr],
    spec: &IntSpec,
    domain: &Domain,
) -> Option<(i64, i64)> {
    if !spec.scale.is_one() || !spec.shift.is_zero() {
        return None;
    }
    let mut lo: Option<i64> = match spec.kind {
        IntSetKind::NatN => Some(1),
        IntSetKind::NonNegZ0 => Some(0),
        _ => None,
    };
    let mut hi: Option<i64> = None;
    for c in &domain.constraints {
        match c {
            Constraint::Positive(e) => tighten_linear_bound(e, &spec.var, false, &mut lo, &mut hi),
            Constraint::NonNegative(e) => {
                tighten_linear_bound(e, &spec.var, true, &mut lo, &mut hi)
            }
            _ => {}
        }
    }
    for rel in rels {
        if let Expr::Rel(op, l, r) = rel {
            let d = diff_expr(l, r);
            match op {
                RelOp::Gt => tighten_linear_bound(&d, &spec.var, false, &mut lo, &mut hi),
                RelOp::Ge => tighten_linear_bound(&d, &spec.var, true, &mut lo, &mut hi),
                RelOp::Lt => tighten_linear_bound(
                    &Expr::mul(vec![Expr::int(-1), d]),
                    &spec.var,
                    false,
                    &mut lo,
                    &mut hi,
                ),
                RelOp::Le => tighten_linear_bound(
                    &Expr::mul(vec![Expr::int(-1), d]),
                    &spec.var,
                    true,
                    &mut lo,
                    &mut hi,
                ),
                _ => {}
            }
        }
    }
    Some((lo?, hi?))
}

fn tighten_linear_bound(
    ge_zero: &Expr,
    var: &SymbolId,
    inclusive: bool,
    lo: &mut Option<i64>,
    hi: &mut Option<i64>,
) {
    let Ok(Some(poly)) = MultiPoly::from_expr(ge_zero) else {
        return;
    };
    if ge_zero.free_symbols().iter().any(|s| s != var) {
        return;
    }
    let coeffs = poly.coeffs_in(var);
    if coeffs.keys().any(|&d| d > 1) {
        return;
    }
    let Some(a) = coeffs.get(&1).and_then(MultiPoly::as_constant) else {
        return;
    };
    if a.is_zero() {
        return;
    }
    let b = coeffs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let Ok(bound) = b.neg_val().checked_div(a) else {
        return;
    };
    if a.is_positive() {
        if let Some(k) = ceil_expr(&expr_from_rat(&bound), inclusive) {
            *lo = Some(lo.map_or(k, |p| p.max(k)));
        }
    } else if let Some(k) = floor_expr(&expr_from_rat(&bound), inclusive) {
        *hi = Some(hi.map_or(k, |p| p.min(k)));
    }
}

/// Route C3: Equations + side inequalities `{eqs, side_ineqs}`.
pub(super) fn solve_eqs_with_side_ineqs(
    input: &Expr,
    rels: &[Expr],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    let (eqs, has_ineq) = split_eqs_and_check_ineqs(rels);
    let vars = real_vars_of(rels);
    if eqs.is_empty() || !has_ineq || vars.is_empty() || real_vars_of(&eqs) != vars {
        return Ok(None);
    }
    let eq_prob = if eqs.len() == 1 {
        eqs[0].clone()
    } else {
        Expr::system(eqs)
    };
    let Some(sub_sol) = solve_sub_clean(&eq_prob, opts) else {
        return Ok(None);
    };
    let Some(raw) = extract_tuples(&sub_sol.answer, &vars) else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    rels.iter()
        .for_each(|r| collect_intrinsic_guards(r, &mut domain));
    let kept: Vec<Tuple> = raw
        .into_iter()
        .filter(|t| tuple_satisfies_all(rels, t, &domain))
        .collect();
    let detail = Some(StepDetail::SubProof(Box::new(subproof_from(sub_sol))));
    Ok(Some(finish_side_ineq(input, vars, kept, domain, detail)))
}

fn split_eqs_and_check_ineqs(rels: &[Expr]) -> (Vec<Expr>, bool) {
    let mut eqs = Vec::new();
    let mut has_ineq = false;
    for r in rels {
        if matches!(r, Expr::Rel(RelOp::Eq, _, _)) {
            eqs.push(r.clone());
        } else {
            has_ineq = true;
        }
    }
    (eqs, has_ineq)
}

fn finish_side_ineq(
    input: &Expr,
    vars: Vec<SymbolId>,
    kept: Vec<Tuple>,
    domain: Domain,
    detail: Option<StepDetail>,
) -> Solution {
    if vars.len() == 1 {
        let roots = kept
            .into_iter()
            .filter_map(|t| t.get(&vars[0]).cloned())
            .collect();
        return build_root_solution(
            input,
            vars[0].clone(),
            roots,
            domain,
            "sys_v43_side_ineq",
            Vec::new(),
            detail,
        );
    }
    build_tuple_solution(
        input,
        vars,
        kept,
        domain,
        "sys_v43_side_ineq",
        Vec::new(),
        detail,
    )
}

/// Route C4: Tight SOS quadratic-inequality point systems (`{eq(x,y,z), ineq(x,y,z)}`).
pub(super) fn solve_tight_sos_ineq(
    input: &Expr,
    rels: &[Expr],
) -> Result<Option<Solution>, Unsupported> {
    let vars = real_vars_of(rels);
    if rels.len() != 2 || vars.len() != 3 {
        return Ok(None);
    }
    for (eq_idx, ineq_idx) in [(0, 1), (1, 0)] {
        if let Some(sol) = try_sos_ineq_pair(input, rels, &vars, &rels[eq_idx], &rels[ineq_idx])? {
            return Ok(Some(sol));
        }
    }
    Ok(None)
}

fn try_sos_ineq_pair(
    input: &Expr,
    rels: &[Expr],
    vars: &[SymbolId],
    eq_row: &Expr,
    ineq_row: &Expr,
) -> Result<Option<Solution>, Unsupported> {
    let (Expr::Rel(RelOp::Eq, el, er), Expr::Rel(op, il, ir)) = (eq_row, ineq_row) else {
        return Ok(None);
    };
    if !matches!(op, RelOp::Le | RelOp::Ge) {
        return Ok(None);
    }
    let Some(ep) = MultiPoly::from_expr(&diff_expr(el, er))? else {
        return Ok(None);
    };
    let raw_i = if *op == RelOp::Le {
        diff_expr(il, ir)
    } else {
        diff_expr(ir, il)
    };
    let Some((z, z_expr)) = isolate_linear_var_poly(&ep, vars) else {
        return Ok(None);
    };
    let Some(q2) = MultiPoly::from_expr(&sub_one(&raw_i, &z, &z_expr))? else {
        return Ok(None);
    };
    let rem: Vec<SymbolId> = vars.iter().filter(|v| *v != &z).cloned().collect();
    // Strictly require positive-definite `Q(x,y) <= 0` (`allow_neg = false`).
    let Some((x0, y0)) = unique_pd_quad_zero(&q2, &rem[0], &rem[1], false) else {
        return Ok(None);
    };
    let mut m = BTreeMap::from([
        (rem[0].clone(), expr_from_rat(&x0)),
        (rem[1].clone(), expr_from_rat(&y0)),
    ]);
    m.insert(z.clone(), canon(&sub_expr(&z_expr, &m))?);
    let domain = Domain::real();
    if !tuple_satisfies_all(rels, &m, &domain) {
        return Ok(None);
    }
    Ok(Some(build_tuple_solution(
        input,
        vars.to_vec(),
        vec![m],
        domain,
        "sys_v43_sos_ineq",
        vec![Expr::Symbol(z)],
        None,
    )))
}
