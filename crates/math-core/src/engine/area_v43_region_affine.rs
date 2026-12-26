//! Affine L1-diamond area (direct evaluation and parameterized `area_of(...) = A` equation).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, FuncKind, MethodId, Obligation, RelOp,
    Root, RuleId, Solution, Step, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

#[path = "area_v43_region_geom.rs"]
mod geom;

pub(super) use geom::{try_solve_altitude_area, try_solve_vector_heron};

use super::surd::const_rat;

pub(super) struct DiamondSpec {
    pub(super) abs_det: Rat,
    pub(super) rhs: Expr,
}

/// Parses `|a1*x + b1*y + c1| + |a2*x + b2*y + c2| <= rhs` (or `< rhs`).
pub(super) fn parse_l1_diamond(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<DiamondSpec> {
    let Expr::Rel(op, lhs, rhs) = rel else {
        return None;
    };
    let (abs_sum, bound) = match op {
        RelOp::Le | RelOp::Lt => (lhs.as_ref(), rhs.as_ref()),
        RelOp::Ge | RelOp::Gt => (rhs.as_ref(), lhs.as_ref()),
        _ => return None,
    };
    let mut terms = Vec::new();
    flatten_add(abs_sum, &mut terms);
    let [t0, t1] = terms.as_slice() else {
        return None;
    };
    let (a1, b1) = parse_abs_linear(t0, x, y)?;
    let (a2, b2) = parse_abs_linear(t1, x, y)?;
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    (!det.is_zero()).then(|| DiamondSpec {
        abs_det: det.abs(),
        rhs: bound.clone(),
    })
}

/// Computes exact area `2 * R^2 / |det|` for standalone `area_of(L1-diamond)`.
pub(super) fn try_solve_diamond_area(
    rels: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
) -> Result<Option<(Expr, Vec<Expr>)>, Unsupported> {
    let [rel] = rels else {
        return Ok(None);
    };
    let Some(spec) = parse_l1_diamond(rel, x, y) else {
        return Ok(None);
    };
    let Some(r) = QuadSurd::try_from_expr(&spec.rhs)? else {
        return Ok(None);
    };
    if r.sign_real()? != Ordering::Greater {
        return Ok(None);
    }
    let r2 = r.checked_mul(&r)?;
    let coeff = Rat::from_i64(2)
        .checked_div(&spec.abs_det)
        .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?;
    let val = r2.checked_mul(&QuadSurd::from_rat(&coeff))?.to_expr();
    Ok(Some((canon(&val)?, vec![val])))
}

/// Solves `area_of(set_builder((x,y), |L1| + |L2| <= p)) = A` for parameter `p`.
pub(super) fn try_solve_diamond_eq(
    input: &Expr,
    region: &Expr,
    target: &Expr,
) -> Result<Option<Solution>, Unsupported> {
    let Some((x, y, rels)) = super::unwrap_set_builder(region) else {
        return Ok(None);
    };
    let [rel] = rels.as_slice() else {
        return Ok(None);
    };
    let Some(spec) = parse_l1_diamond(rel, &x, &y) else {
        return Ok(None);
    };
    let Some(area_val) = const_rat(target) else {
        return Ok(None);
    };
    let Some((param, slope, shift)) = extract_linear_param(&spec.rhs) else {
        return Ok(None);
    };
    if param == x || param == y {
        return Ok(None);
    }
    if area_val.is_negative() {
        return Ok(Some(diamond_no_solution(input, param)));
    }
    if area_val.is_zero() {
        return Ok(None);
    }
    let r_sq = area_val
        .checked_mul(&spec.abs_det)
        .and_then(|v| v.checked_div(&Rat::from_i64(2)))
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    let p_val = QuadSurd::from_sqrt_rat(&r_sq)?
        .checked_sub(&QuadSurd::from_rat(&shift))?
        .checked_div(&QuadSurd::from_rat(&slope))?;
    Ok(Some(diamond_root_solution(
        input,
        param,
        canon(&p_val.to_expr())?,
    )))
}

fn diamond_no_solution(input: &Expr, param: SymbolId) -> Solution {
    let step = Step::conclusion(
        RuleId::new("area_planar_region"),
        input.clone(),
        input.clone(),
        Obligation::NoSolutionProof,
        Confidence::Proved,
        Vec::new(),
    );
    Solution {
        problem: input.clone(),
        method: MethodId::LinearStandard,
        target_vars: vec![param],
        steps: vec![step],
        answer: Answer::NoSolution {
            base_set: BaseSet::Real,
        },
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    }
}

fn diamond_root_solution(input: &Expr, param: SymbolId, root_expr: Expr) -> Solution {
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(param.clone()), root_expr.clone());
    let step = Step {
        rule: RuleId::new("linear_isolate"),
        before: input.clone(),
        after,
        kind: StepKind::Conclusion,
        obligation: Obligation::RootIsolation { degree: 1 },
        confidence: Confidence::Proved,
        args: vec![root_expr.clone()],
        detail: None,
        substeps: Vec::new(),
    };
    Solution {
        problem: input.clone(),
        method: MethodId::LinearStandard,
        target_vars: vec![param],
        steps: vec![step],
        answer: Answer::RootSet {
            roots: vec![Root {
                expr: root_expr,
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        },
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    }
}

fn parse_abs_linear(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Func(FuncKind::Abs, args) = expr else {
        return None;
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    let poly = MultiPoly::from_expr(inner).ok()??;
    let (mut a, mut b) = (Rat::zero(), Rat::zero());
    for (mono, c) in poly.terms() {
        let ex = mono.get(x).copied().unwrap_or(0);
        let ey = mono.get(y).copied().unwrap_or(0);
        if !mono.keys().all(|s| s == x || s == y) {
            return None;
        }
        match (ex, ey) {
            (1, 0) => a = a.checked_add(c).ok()?,
            (0, 1) => b = b.checked_add(c).ok()?,
            (0, 0) => {}
            _ => return None,
        }
    }
    Some((a, b))
}

fn extract_linear_param(expr: &Expr) -> Option<(SymbolId, Rat, Rat)> {
    let syms = expr.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let p = UniPoly::from_expr(expr, &var).ok()??;
    (p.degree() == Some(1)).then(|| (var, p.coeff(1), p.coeff(0)))
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_add(i, out)),
        other => out.push(other),
    }
}
