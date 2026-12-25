//! Additive textbook rewrites for M2 equations and inequalities.
#![forbid(unsafe_code)]

use crate::ast::{
    AssignRole, CalcKind, CalcLine, Confidence, Expr, FuncKind, Obligation, PhaseId, RelOp,
    StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;

use super::abs_eq;
use super::kernels::{KernelOutcome, outcome};
use super::poly_extract;
use super::transcendental_eq::{ExpStep, exp_apply};
fn equation_parts(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => Some((left.as_ref(), right.as_ref())),
        _ => None,
    }
}

pub(crate) fn combine_log_eq_step(
    current: &Expr,
    _target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((left, right)) = equation_parts(current) else {
        return Ok(None);
    };
    let Expr::Add(items) = left else {
        return Ok(None);
    };
    if items.len() < 2 {
        return Ok(None);
    }
    let Some((base, pos, neg)) = collect_same_base_logs(items) else {
        return Ok(None);
    };
    let fold_mul = |mut v: Vec<Expr>| match v.len() {
        0 => Expr::int(1),
        1 => v.remove(0),
        _ => Expr::mul(v),
    };
    let arg = if neg.is_empty() {
        fold_mul(pos)
    } else {
        Expr::mul(vec![fold_mul(pos), Expr::pow(fold_mul(neg), Expr::int(-1))])
    };
    let combined = match &base {
        Expr::Const(crate::ast::MathConst::E) => Expr::ln(arg),
        Expr::Int(v) if v.to_i64() == Some(10) => Expr::log10(arg),
        other => Expr::log(arg, other.clone()),
    };
    Ok(Some(outcome(
        Expr::rel(RelOp::Eq, combined, right.clone()),
        Obligation::EqAddSub,
        None,
        Vec::new(),
    )))
}

fn collect_same_base_logs(items: &[Expr]) -> Option<(Expr, Vec<Expr>, Vec<Expr>)> {
    let mut base: Option<Expr> = None;
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    for item in items {
        let (negated, inner) = match item {
            Expr::Mul(f)
                if f.len() == 2 && matches!(&f[0], Expr::Int(v) if v.to_i64() == Some(-1)) =>
            {
                (true, &f[1])
            }
            other => (false, other),
        };
        let (arg, term_base) = super::log_eq_ext::normalized_log_parts(inner)?;
        if !super::transcendental_eq::is_valid_base(&term_base)
            || base.as_ref().is_some_and(|b| b != &term_base)
        {
            return None;
        }
        base = Some(term_base);
        if negated {
            neg.push(arg.clone());
        } else {
            pos.push(arg.clone());
        }
    }
    Some((base?, pos, neg))
}

pub(crate) fn align_exp_base(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(ExpStep::SameBase(relation)) = exp_apply(problem, var)? else {
        return super::eq_kernels_trans::isolate_scaled(current, problem);
    };
    let Some((exponent, value)) = equation_parts(&relation) else {
        return Ok(None);
    };
    let canonical = canon(problem)?;
    let Some((left, right)) = equation_parts(&canonical) else {
        return Ok(None);
    };
    let base = match (left, right) {
        (Expr::Pow(base, power), _) if power.as_ref() == exponent => base.as_ref().clone(),
        (_, Expr::Pow(base, power)) if power.as_ref() == exponent => base.as_ref().clone(),
        _ => return Ok(None),
    };
    let after = Expr::rel(
        RelOp::Eq,
        Expr::pow(base.clone(), exponent.clone()),
        Expr::pow(base.clone(), value.clone()),
    );
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::EqAddSub,
        None,
        vec![base, exponent.clone(), value.clone()],
    )))
}

fn abs_inner(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, args) => args.first(),
        _ => None,
    }
}

pub(crate) fn abs_split(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let (inner, other) = if let Some(inner) = abs_inner(left) {
        (inner, abs_inner(right).unwrap_or(right))
    } else if let Some(inner) = abs_inner(right) {
        (inner, left)
    } else {
        return isolate_abs_split(current, left, right, var);
    };
    if crate::canon::surd::QuadSurd::try_from_expr(&canon(other)?)?
        .is_some_and(|value| value.sign_real().ok() == Some(core::cmp::Ordering::Less))
    {
        return Ok(None);
    }
    let difference = Expr::add(vec![
        inner.clone(),
        Expr::mul(vec![Expr::int(-1), other.clone()]),
    ]);
    let sum = Expr::add(vec![inner.clone(), other.clone()]);
    let after = Expr::rel(RelOp::Eq, Expr::mul(vec![difference, sum]), Expr::int(0));
    if after == *current {
        return Ok(None);
    }
    let mut result = outcome(
        after,
        Obligation::ImplicationStep,
        None,
        vec![inner.clone(), other.clone()],
    );
    if let Some(items) = abs_eq::split_items(problem, var) {
        result.step.detail = Some(abs_eq::split_detail(items));
    }
    Ok(Some(result))
}

fn isolate_abs_split(
    current: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((inner, rhs)) = super::eq_kernels_trans::isolate_single_abs(left, right, var)? else {
        return Ok(None);
    };
    let isolated = Expr::rel(RelOp::Eq, Expr::func(FuncKind::Abs, vec![inner]), rhs);
    let residual = canon(&super::alg_eq::difference(left, right))?;
    let Some(scale) = super::eq_kernels_trans::flatten_terms(&residual)
        .iter()
        .find_map(|term| abs_eq::scaled_abs(term).map(|(r, _)| poly_extract::rat_expr(&r)))
    else {
        return Ok(None);
    };
    let Some(split) = abs_split(&isolated, &isolated, Some(var))? else {
        return Ok(None);
    };
    if split.step.detail.is_none() {
        return Ok(None);
    }
    if crate::verify::is_no_op(current, &isolated) {
        return Ok(Some(split));
    }
    let mut result = outcome(
        isolated,
        Obligation::EqScale {
            factor: scale.clone(),
        },
        None,
        vec![scale],
    );
    result.step.rule = Some("kernel_isolate_abs");
    result
        .extra_steps
        .push((Some("kernel_split_cases"), split.step));
    Ok(Some(result))
}

fn radical_term(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _))
}

pub(crate) fn isolate_radical(
    current: &Expr,
    problem: &Expr,
    _target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    if radical_term(left) || radical_term(right) {
        return Ok(None);
    }
    if let Some((coeff, deg, rad)) = super::m2_radical_filter::scaled_nth_root(left) {
        return scale_isolated_root(current, &coeff, deg, rad, right.clone());
    }
    if let Some((coeff, deg, rad)) = super::m2_radical_filter::scaled_nth_root(right) {
        return scale_isolated_root(current, &coeff, deg, rad, left.clone());
    }
    let (side, other) = if let Expr::Add(terms) = left {
        (terms, right)
    } else if let Expr::Add(terms) = right {
        (terms, left)
    } else {
        return Ok(None);
    };
    let mut radical: Option<Expr> = None;
    let mut scaled: Option<(crate::num::Rat, i64, Expr)> = None;
    let mut rest = Vec::new();
    for term in side {
        if radical.is_none() && scaled.is_none() && radical_term(term) {
            radical = Some(term.clone());
        } else if radical.is_none()
            && scaled.is_none()
            && let Some(item) = super::m2_radical_filter::scaled_nth_root(term)
        {
            scaled = Some(item);
        } else if radical_term(term) || super::m2_radical_filter::scaled_nth_root(term).is_some() {
            // Two-radical equations are squared directly by the kernel.
            return Ok(None);
        } else {
            rest.push(term.clone());
        }
    }
    let mut terms = vec![other.clone()];
    terms.extend(
        rest.into_iter()
            .map(|term| Expr::mul(vec![Expr::int(-1), term])),
    );
    let moved = Expr::add(terms);
    if let Some((coeff, deg, rad)) = scaled {
        return scale_isolated_root(current, &coeff, deg, rad, moved);
    }
    let Some(radical) = radical else {
        return Ok(None);
    };
    let after = canon(&Expr::rel(RelOp::Eq, radical, moved))?;
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(after, Obligation::EqAddSub, None, Vec::new())))
}

fn scale_isolated_root(
    current: &Expr,
    coeff: &crate::num::Rat,
    deg: i64,
    rad: Expr,
    rhs: Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let inv = crate::num::Rat::one()
        .checked_div(coeff)
        .map_err(poly_extract::num_error)?;
    let factor = poly_extract::rat_expr(&inv);
    let root_expr = Expr::func(FuncKind::Root, vec![Expr::int(deg), rad]);
    let rhs_scaled = canon(&Expr::mul(vec![factor.clone(), rhs]))?;
    let after = Expr::rel(RelOp::Eq, root_expr, rhs_scaled);
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::EqScale {
            factor: factor.clone(),
        },
        None,
        vec![factor],
    )))
}

pub(crate) fn substitute_exponential(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    if exponential_terms(problem, var) < 2 {
        return Ok(None);
    }
    if super::eq_kernels::quadratic_exp_solution(problem, var)?.is_none() {
        return Ok(None);
    }
    let Some(sub_expr) = super::transcendental_eq::substitution_expr(problem, var) else {
        return Ok(None);
    };
    let line = CalcLine {
        kind: CalcKind::Assign {
            role: AssignRole::SubExpr,
        },
        lhs: Some(Expr::sym("t")),
        var: Some(var.clone()),
        formula: None,
        chain: vec![sub_expr],
        confidence: Confidence::Proved,
    };
    let mut result = outcome(current.clone(), Obligation::EqAddSub, None, Vec::new());
    result.step.kind = StepKind::Conclusion;
    result.step.detail = Some(StepDetail::Calculations(vec![line]));
    Ok(Some(result))
}

fn exponential_terms(problem: &Expr, var: &SymbolId) -> usize {
    let Some(residual) = poly_extract::equation_residual(problem) else {
        return 0;
    };
    let mut count = 0;
    for term in super::eq_kernels_trans::flatten_terms(&residual) {
        if super::eq_kernels_trans::has_var_power(&term, var) {
            count += 1;
        }
    }
    count
}

pub(crate) fn linear_inequality_phase(
    phase: PhaseId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Expr::Rel(_, _, _) = current else {
        return Ok(None);
    };
    match phase {
        PhaseId::MoveConstsRight => move_const_right(current, var),
        PhaseId::CombineLikeTerms => {
            let Expr::Rel(op, left, right) = current else {
                return Ok(None);
            };
            let after = Expr::rel(*op, canon(left)?, canon(right)?);
            if after == *current {
                return Ok(None);
            }
            Ok(Some(outcome(
                after,
                Obligation::InequalityPreserved {
                    scale: None,
                    flipped: false,
                },
                None,
                Vec::new(),
            )))
        }
        PhaseId::MoveVarsLeft => move_vars_left(current, var, problem),
        _ => Ok(None),
    }
}

fn move_const_right(current: &Expr, var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Rel(op, left, right) = current else {
        return Ok(None);
    };
    let (left, right) = (left.as_ref(), right.as_ref());
    if right.free_symbols().contains(var) {
        return Ok(None);
    }
    let Expr::Add(terms) = left else {
        return Ok(None);
    };
    let mut variable = None;
    let mut constants = Vec::new();
    for term in terms {
        if term.free_symbols().contains(var) {
            if variable.replace(term.clone()).is_some() {
                return Ok(None);
            }
        } else {
            constants.push(term.clone());
        }
    }
    let Some(variable) = variable else {
        return Ok(None);
    };
    if constants.is_empty() {
        return Ok(None);
    }
    let mut rhs = vec![right.clone()];
    rhs.extend(
        constants
            .iter()
            .cloned()
            .map(|term| Expr::mul(vec![Expr::int(-1), term])),
    );
    let after = Expr::rel(*op, variable, Expr::add(rhs));
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        },
        None,
        constants,
    )))
}

fn move_vars_left(
    current: &Expr,
    var: &SymbolId,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Rel(op, _, _) = problem else {
        return Ok(None);
    };
    let Expr::Rel(_, left, right) = current else {
        return Ok(None);
    };
    let right = right.as_ref();
    if !right.free_symbols().contains(var) {
        return Ok(None);
    }
    let after = Expr::rel(
        *op,
        Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.clone()]),
        ]),
        Expr::int(0),
    );
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        },
        None,
        vec![right.clone()],
    )))
}
