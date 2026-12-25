//! Reciprocal linear system solver (`2x2` and `3x3`, numeric or parametric)
//! via exact substitution `u_i = 1 / x_i` and multivariate Cramer's rule.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Completeness, Constraint, Domain, Expr, RelOp, Solution, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::MultiPoly;

use super::alg_systems_v43::wrap_tuple_solution;
use super::poly_extract::rat_expr;

struct ReciprocalPlan {
    vars: Vec<SymbolId>,
    rows: Vec<(Vec<MultiPoly>, MultiPoly)>,
    guards: Vec<Constraint>,
}

pub(super) fn has_reciprocal_plan(eqs: &[Expr]) -> bool {
    extract_reciprocal_plan(eqs).is_some()
}

pub(super) fn try_solve_reciprocal(
    input: &Expr,
    eqs: &[Expr],
) -> Result<Option<Solution>, Unsupported> {
    let Some(plan) = extract_reciprocal_plan(eqs) else {
        return Ok(None);
    };
    let n = plan.vars.len();
    let matrix: Vec<Vec<MultiPoly>> = plan.rows.iter().map(|(c, _)| c.clone()).collect();
    let rhs: Vec<MultiPoly> = plan.rows.iter().map(|(_, b)| b.clone()).collect();
    let det = poly_det(&matrix)?;
    if det.is_zero() {
        return Ok(None);
    }
    let mut domain = Domain::real();
    for g in plan.guards {
        domain.insert(g);
    }
    if det.as_constant().is_none() {
        domain.insert(Constraint::non_zero(det.to_expr()));
    }
    let mut tuple = BTreeMap::new();
    for (col, var) in plan.vars.iter().enumerate() {
        let mut repl = matrix.clone();
        for r in 0..n {
            repl[r][col] = rhs[r].clone();
        }
        let num = poly_det(&repl)?;
        if num.is_zero() {
            return Ok(Some(wrap_tuple_solution(
                input,
                plan.vars,
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                },
                domain,
                None,
            )));
        }
        if num.as_constant().is_none() {
            domain.insert(Constraint::non_zero(num.to_expr()));
        }
        // u_col = num / det => x_col = det / num.
        let val = simplify_poly_ratio(&det, &num)?;
        tuple.insert(var.clone(), val);
    }
    let detail = Some(crate::ast::StepDetail::Calculations(vec![
        crate::ast::CalcLine {
            kind: crate::ast::CalcKind::ExprChain,
            lhs: Some(det.to_expr()),
            var: None,
            formula: None,
            chain: vec![det.to_expr()],
            confidence: crate::ast::Confidence::Proved,
        },
    ]));
    let answer = Answer::SolutionTuples {
        vars: plan.vars.clone(),
        tuples: vec![tuple],
        completeness: Completeness::Complete,
    };
    Ok(Some(wrap_tuple_solution(
        input, plan.vars, answer, domain, detail,
    )))
}

/// True when `eqs` is a 2x2 parametric Vieta system `{x + y = S(p), x*y = P(p)}`
/// whose discriminant `S^2 - 4P` is a perfect polynomial square.
pub(super) fn has_vieta_sym_2x2(eqs: &[Expr]) -> bool {
    extract_vieta_sym_2x2(eqs).is_some()
}

/// Solves `{x + y = S(p), x*y = P(p)}` when `S^2 - 4P = R^2` is a perfect polynomial square.
pub(super) fn try_solve_vieta_sym_2x2(
    input: &Expr,
    eqs: &[Expr],
) -> Result<Option<Solution>, Unsupported> {
    let Some((x, y, s_poly, p_poly, r_poly)) = extract_vieta_sym_2x2(eqs) else {
        return Ok(None);
    };
    let half = Rat::one()
        .checked_div(&Rat::from_i64(2))
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    let r1 = s_poly.checked_sub(&r_poly)?.checked_scale(&half)?.to_expr();
    let r2 = s_poly.checked_add(&r_poly)?.checked_scale(&half)?.to_expr();
    let r1_c = crate::canon::canon(&r1)?;
    let r2_c = crate::canon::canon(&r2)?;
    let mut t1 = BTreeMap::new();
    t1.insert(x.clone(), r1_c.clone());
    t1.insert(y.clone(), r2_c.clone());
    let mut t2 = BTreeMap::new();
    t2.insert(x.clone(), r2_c.clone());
    t2.insert(y.clone(), r1_c.clone());
    let tuples = if r1_c == r2_c { vec![t1] } else { vec![t1, t2] };
    let mut vars = vec![x, y];
    vars.sort();
    let sum_check = crate::ast::CalcLine {
        kind: crate::ast::CalcKind::ExprChain,
        lhs: Some(Expr::add(vec![r1_c.clone(), r2_c.clone()])),
        var: None,
        formula: None,
        chain: vec![s_poly.to_expr()],
        confidence: crate::ast::Confidence::Proved,
    };
    let prod_check = crate::ast::CalcLine {
        kind: crate::ast::CalcKind::ExprChain,
        lhs: Some(Expr::mul(vec![r1_c, r2_c])),
        var: None,
        formula: None,
        chain: vec![p_poly.to_expr()],
        confidence: crate::ast::Confidence::Proved,
    };
    let detail = Some(crate::ast::StepDetail::Calculations(vec![
        sum_check, prod_check,
    ]));
    let answer = Answer::SolutionTuples {
        vars: vars.clone(),
        tuples,
        completeness: Completeness::Complete,
    };
    Ok(Some(wrap_tuple_solution(
        input,
        vars,
        answer,
        Domain::real(),
        detail,
    )))
}

fn extract_vieta_sym_2x2(
    eqs: &[Expr],
) -> Option<(SymbolId, SymbolId, MultiPoly, MultiPoly, MultiPoly)> {
    if eqs.len() != 2 {
        return None;
    }
    let all_syms: BTreeSet<SymbolId> = eqs.iter().flat_map(Expr::free_symbols).collect();
    let (x, y) = (SymbolId::new("x"), SymbolId::new("y"));
    if all_syms.len() < 3 || !all_syms.contains(&x) || !all_syms.contains(&y) {
        return None;
    }
    let (s_poly, p_poly) = match (
        parse_sum_eq(&eqs[0], &x, &y),
        parse_prod_eq(&eqs[1], &x, &y),
    ) {
        (Some(s), Some(p)) => (s, p),
        _ => (
            parse_sum_eq(&eqs[1], &x, &y)?,
            parse_prod_eq(&eqs[0], &x, &y)?,
        ),
    };
    let disc = s_poly
        .checked_mul(&s_poly)
        .ok()?
        .checked_sub(&p_poly.checked_scale(&Rat::from_i64(4)).ok()?)
        .ok()?;
    if disc.is_zero() {
        return Some((x, y, s_poly, p_poly, MultiPoly::zero()));
    }
    let (r_poly, scale) = super::parametric_guards::perfect_square_poly(&disc)?;
    scale.is_one().then_some((x, y, s_poly, p_poly, r_poly))
}

fn parse_sum_eq(eq: &Expr, x: &SymbolId, y: &SymbolId) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let poly = MultiPoly::from_expr(&diff).ok()??;
    let xy_sum = MultiPoly::var(x.clone())
        .checked_add(&MultiPoly::var(y.clone()))
        .ok()?;
    for sign in [Rat::one(), Rat::from_i64(-1)] {
        let rem = poly.checked_sub(&xy_sum.checked_scale(&sign).ok()?).ok()?;
        if rem
            .terms()
            .keys()
            .all(|m| !m.contains_key(x) && !m.contains_key(y))
        {
            return rem.checked_scale(&sign.neg_val()).ok();
        }
    }
    None
}

fn parse_prod_eq(eq: &Expr, x: &SymbolId, y: &SymbolId) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let poly = MultiPoly::from_expr(&diff).ok()??;
    let xy_prod = MultiPoly::var(x.clone())
        .checked_mul(&MultiPoly::var(y.clone()))
        .ok()?;
    for sign in [Rat::one(), Rat::from_i64(-1)] {
        let rem = poly.checked_sub(&xy_prod.checked_scale(&sign).ok()?).ok()?;
        if rem
            .terms()
            .keys()
            .all(|m| !m.contains_key(x) && !m.contains_key(y))
        {
            return rem.checked_scale(&sign.neg_val()).ok();
        }
    }
    None
}

fn extract_reciprocal_plan(eqs: &[Expr]) -> Option<ReciprocalPlan> {
    let all_syms: BTreeSet<SymbolId> = eqs.iter().flat_map(Expr::free_symbols).collect();
    let n = eqs.len();
    let vars: Vec<SymbolId> = if all_syms.len() == n {
        all_syms.into_iter().collect()
    } else if all_syms.len() > n {
        let std_names: &[&str] = if n == 2 {
            &["x", "y"]
        } else {
            &["x", "y", "z"]
        };
        let cand: Vec<SymbolId> = std_names.iter().map(|s| SymbolId::new(*s)).collect();
        if !cand.iter().all(|v| all_syms.contains(v)) {
            return None;
        }
        cand
    } else {
        return None;
    };
    if !eqs.iter().any(|eq| contains_neg_power_of(eq, &vars)) {
        return None;
    }
    let mut rows = Vec::with_capacity(n);
    let mut guards: Vec<Constraint> = vars
        .iter()
        .map(|v| Constraint::non_zero(Expr::Symbol(v.clone())))
        .collect();
    for eq in eqs {
        let (row_coeffs, rhs, extra_guards) = extract_recip_row(eq, &vars)?;
        rows.push((row_coeffs, rhs));
        guards.extend(extra_guards);
    }
    Some(ReciprocalPlan { vars, rows, guards })
}

fn contains_neg_power_of(expr: &Expr, vars: &[SymbolId]) -> bool {
    match expr {
        Expr::Pow(b, e)
            if matches!(b.as_ref(), Expr::Symbol(s) if vars.contains(s))
                && crate::canon::eval::as_rat(e).is_some_and(|r| r == Rat::from_i64(-1)) =>
        {
            true
        }
        _ => expr.any_child(|c| contains_neg_power_of(c, vars)),
    }
}

fn extract_recip_row(
    eq: &Expr,
    vars: &[SymbolId],
) -> Option<(Vec<MultiPoly>, MultiPoly, Vec<Constraint>)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let u_names: Vec<SymbolId> = (0..vars.len())
        .map(|i| SymbolId::new(format!("__recip_u{i}")))
        .collect();
    let replaced = replace_reciprocals(&diff, vars, &u_names)?;
    let (num, den) = crate::poly::rational::extract_multivar_rational(&replaced).ok()??;
    if !den
        .terms()
        .keys()
        .all(|m| m.keys().all(|s| !vars.contains(s) && !u_names.contains(s)))
    {
        return None;
    }
    let (coeffs, constant) = split_linear_u_terms(&num, vars, &u_names)?;
    let mut guards = Vec::new();
    if den.as_constant().is_none() {
        guards.push(Constraint::non_zero(den.to_expr()));
    }
    Some((coeffs, constant.checked_neg().ok()?, guards))
}

fn split_linear_u_terms(
    num: &MultiPoly,
    vars: &[SymbolId],
    u_names: &[SymbolId],
) -> Option<(Vec<MultiPoly>, MultiPoly)> {
    let mut coeffs = vec![MultiPoly::zero(); vars.len()];
    let mut constant = MultiPoly::zero();
    for (mono, c) in num.terms() {
        if mono.keys().any(|s| vars.contains(s)) {
            return None;
        }
        let mut found = None;
        for (idx, u) in u_names.iter().enumerate() {
            if let Some(&exp) = mono.get(u)
                && (exp != 1 || found.replace(idx).is_some())
            {
                return None;
            }
        }
        let mut reduced = mono.clone();
        if let Some(idx) = found {
            reduced.remove(&u_names[idx]);
            let term = single_term(&reduced, c);
            coeffs[idx] = coeffs[idx].checked_add(&term).ok()?;
        } else {
            let term = single_term(&reduced, c);
            constant = constant.checked_add(&term).ok()?;
        }
    }
    Some((coeffs, constant))
}

fn replace_reciprocals(expr: &Expr, vars: &[SymbolId], us: &[SymbolId]) -> Option<Expr> {
    match expr {
        Expr::Symbol(s) if vars.contains(s) => None,
        Expr::Pow(b, e)
            if matches!(b.as_ref(), Expr::Symbol(s) if vars.contains(s))
                && crate::canon::eval::as_rat(e).is_some_and(|r| r == Rat::from_i64(-1)) =>
        {
            let Expr::Symbol(s) = b.as_ref() else {
                return None;
            };
            let idx = vars.iter().position(|v| v == s)?;
            Some(Expr::Symbol(us[idx].clone()))
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| replace_reciprocals(x, vars, us))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| replace_reciprocals(x, vars, us))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) => Some(Expr::pow(
            replace_reciprocals(b, vars, us)?,
            replace_reciprocals(e, vars, us)?,
        )),
        other => Some(other.clone()),
    }
}

fn single_term(mono: &BTreeMap<SymbolId, u32>, coeff: &Rat) -> MultiPoly {
    let mut e = rat_expr(coeff);
    for (s, &p) in mono {
        let factor = if p == 1 {
            Expr::Symbol(s.clone())
        } else {
            Expr::pow(Expr::Symbol(s.clone()), Expr::int(i64::from(p)))
        };
        e = Expr::mul(vec![e, factor]);
    }
    MultiPoly::from_expr(&e)
        .ok()
        .flatten()
        .unwrap_or_else(MultiPoly::zero)
}

fn simplify_poly_ratio(num: &MultiPoly, den: &MultiPoly) -> Result<Expr, Unsupported> {
    if let (Some(nc), Some(dc)) = (num.as_constant(), den.as_constant()) {
        let q = nc
            .checked_div(dc)
            .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?;
        return Ok(rat_expr(&q));
    }
    let ratio = crate::canon::canon(&Expr::mul(vec![
        num.to_expr(),
        Expr::pow(den.to_expr(), Expr::int(-1)),
    ]))?;
    if let Some((simple, _)) = super::multivar_rat::simplify(&ratio)? {
        return Ok(simple);
    }
    Ok(ratio)
}

fn poly_det(m: &[Vec<MultiPoly>]) -> Result<MultiPoly, Unsupported> {
    match m.len() {
        2 => {
            let ad = m[0][0].checked_mul(&m[1][1])?;
            let bc = m[0][1].checked_mul(&m[1][0])?;
            ad.checked_sub(&bc)
        }
        3 => {
            let m0 = m[1][1]
                .checked_mul(&m[2][2])?
                .checked_sub(&m[1][2].checked_mul(&m[2][1])?)?;
            let m1 = m[1][0]
                .checked_mul(&m[2][2])?
                .checked_sub(&m[1][2].checked_mul(&m[2][0])?)?;
            let m2 = m[1][0]
                .checked_mul(&m[2][1])?
                .checked_sub(&m[1][1].checked_mul(&m[2][0])?)?;
            m[0][0]
                .checked_mul(&m0)?
                .checked_sub(&m[0][1].checked_mul(&m1)?)?
                .checked_add(&m[0][2].checked_mul(&m2)?)
        }
        _ => Err(Unsupported::OutOfScope("det_size")),
    }
}
