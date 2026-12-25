//! Verification of `StepDetail::Calculations` lines.

use std::collections::BTreeMap;

use crate::ast::{
    AssignRole, CalcKind, CalcLine, Confidence, Expr, MatrixCheckKind, Obligation, RuleId, Step,
    SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::super::obligations::VerificationContext;
use super::super::{calc_verify, matrix_verify};
use super::{DetailOutcome, eval, reserved_symbols, residual_polynomial, validate_binding};

/// Verifies every calculation line and returns the assignments it establishes.
pub(super) fn verify(
    ctx: &VerificationContext<'_>,
    step: &Step,
    lines: &[CalcLine],
) -> DetailOutcome {
    if lines.is_empty() {
        return (
            None,
            vec![VerifyFailure::InvalidStepDetail("empty_calculations")],
            BTreeMap::new(),
        );
    }
    let mut known = ctx.prior_bindings.clone();
    let mut fresh = BTreeMap::new();
    let mut failures = Vec::new();
    let mut confidence: Option<Confidence> = None;
    for line in lines {
        match verify_line(ctx, step, line, &mut known, &mut fresh) {
            Ok(value) => confidence = Some(confidence.map_or(value, |old| old.combine(value))),
            Err(failure) => failures.push(failure),
        }
    }
    if failures.is_empty() {
        (confidence, failures, fresh)
    } else {
        (None, failures, BTreeMap::new())
    }
}

fn verify_line(
    ctx: &VerificationContext<'_>,
    step: &Step,
    line: &CalcLine,
    known: &mut BTreeMap<SymbolId, Expr>,
    fresh: &mut BTreeMap<SymbolId, Expr>,
) -> Result<Confidence, VerifyFailure> {
    let chain: Vec<Expr> = line
        .chain
        .iter()
        .map(|expr| substitute_bindings(expr, known))
        .collect();
    if matches!(
        line.kind,
        CalcKind::Limit {
            indeterminate: Some(_)
        }
    ) {
        if !matches!(line.formula, Some(Expr::Limit { .. })) {
            return Err(VerifyFailure::InvalidStepDetail("missing_limit_formula"));
        }
        if chain.windows(2).any(|pair| !expr_equiv(&pair[0], &pair[1])) {
            return Err(VerifyFailure::InvalidStepDetail("limit_chain_mismatch"));
        }
        return Ok(line.confidence);
    }
    if chain.is_empty() {
        return Err(VerifyFailure::InvalidStepDetail("empty_calc_chain"));
    }
    match line.kind {
        CalcKind::Assign { role } => verify_assign(ctx, step, line, role, &chain, known, fresh),
        CalcKind::ExprChain => verify_expr_chain(ctx, step, line, &chain, known, fresh),
        CalcKind::Deriv
        | CalcKind::Antideriv
        | CalcKind::Det
        | CalcKind::Limit {
            indeterminate: None,
        } => verify_calculus(ctx, line, &chain),
        CalcKind::Limit { .. } => Err(VerifyFailure::InvalidStepDetail("invalid_limit_line")),
    }
}

fn verify_assign(
    ctx: &VerificationContext<'_>,
    step: &Step,
    line: &CalcLine,
    role: AssignRole,
    chain: &[Expr],
    known: &mut BTreeMap<SymbolId, Expr>,
    fresh: &mut BTreeMap<SymbolId, Expr>,
) -> Result<Confidence, VerifyFailure> {
    if chain.windows(2).any(|pair| !expr_equiv(&pair[0], &pair[1])) {
        return Err(VerifyFailure::InvalidStepDetail("assign_chain_mismatch"));
    }
    let lhs = line
        .lhs
        .as_ref()
        .ok_or(VerifyFailure::InvalidStepDetail("missing_assign_lhs"))?;
    let value = chain
        .last()
        .ok_or(VerifyFailure::InvalidStepDetail("empty_calc_chain"))?;
    let is_vieta = matches!(role, AssignRole::VietaSum | AssignRole::VietaProduct);
    let sym = match atom_symbol(lhs) {
        Some(sym) => {
            validate_binding(ctx, step, known, &sym, value)?;
            Some(sym)
        }
        None if is_vieta => None,
        None => return Err(VerifyFailure::InvalidStepDetail("invalid_assign_target")),
    };
    if !role_ok(ctx, step, role, value) {
        return Err(VerifyFailure::InvalidStepDetail("assign_role_mismatch"));
    }
    if let Some(sym) = sym {
        known.insert(sym.clone(), value.clone());
        fresh.insert(sym, value.clone());
    }
    Ok(line.confidence)
}

fn verify_expr_chain(
    ctx: &VerificationContext<'_>,
    step: &Step,
    line: &CalcLine,
    chain: &[Expr],
    known: &mut BTreeMap<SymbolId, Expr>,
    fresh: &mut BTreeMap<SymbolId, Expr>,
) -> Result<Confidence, VerifyFailure> {
    if chain.windows(2).any(|pair| {
        !expr_equiv(&pair[0], &pair[1])
            && !super::super::sym_exp_verify::equivalent_radicals_in_domain(
                &pair[0],
                &pair[1],
                ctx.active_domain,
            )
    }) {
        return Err(VerifyFailure::InvalidStepDetail("expr_chain_mismatch"));
    }
    if step.obligation == Obligation::ExprIdentity
        && line.lhs.is_none()
        && step.before.free_symbols().is_empty()
        && (!contains_subexpr(&step.before, &chain[0])
            || !contains_subexpr(&step.after, &chain[chain.len() - 1]))
    {
        return Err(VerifyFailure::InvalidStepDetail("unrelated_arithmetic"));
    }
    if let Some(sym) = line.lhs.as_ref().and_then(atom_symbol)
        && !reserved_symbols(ctx, step).contains(&sym)
    {
        let value = chain
            .last()
            .ok_or(VerifyFailure::InvalidStepDetail("empty_calc_chain"))?;
        validate_binding(ctx, step, known, &sym, value)?;
        known.insert(sym.clone(), value.clone());
        fresh.insert(sym, value.clone());
    }
    Ok(line.confidence)
}

fn verify_calculus(
    ctx: &VerificationContext<'_>,
    line: &CalcLine,
    chain: &[Expr],
) -> Result<Confidence, VerifyFailure> {
    if chain.windows(2).any(|pair| !expr_equiv(&pair[0], &pair[1])) {
        return Err(VerifyFailure::InvalidStepDetail("calc_chain_mismatch"));
    }
    let formula = line
        .formula
        .as_ref()
        .ok_or(VerifyFailure::InvalidStepDetail("missing_calc_formula"))?;
    let obligation = calculus_obligation(line.kind, formula).ok_or(
        VerifyFailure::InvalidStepDetail("calc_formula_kind_mismatch"),
    )?;
    let after = chain
        .last()
        .ok_or(VerifyFailure::InvalidStepDetail("empty_calc_chain"))?;
    let synthetic = Step::transform(
        RuleId::new("detail"),
        formula.clone(),
        after.clone(),
        obligation,
        line.confidence,
        vec![after.clone()],
    );
    let local = VerificationContext {
        original_problem: formula,
        target_var: line.var.as_ref().or(ctx.target_var),
        target_vars: ctx.target_vars,
        active_domain: ctx.active_domain,
        answer: ctx.answer,
        prior_bindings: BTreeMap::new(),
    };
    let result = match line.kind {
        CalcKind::Deriv => calc_verify::check_derivative(&local, &synthetic),
        CalcKind::Antideriv => calc_verify::check_antiderivative(&local, &synthetic),
        CalcKind::Limit { .. } => calc_verify::check_limit(&local, &synthetic),
        CalcKind::Det => {
            matrix_verify::check_matrix(&local, &synthetic, MatrixCheckKind::Determinant)
        }
        CalcKind::Assign { .. } | CalcKind::ExprChain => {
            Err(VerifyFailure::InvalidStepDetail("invalid_calc_kind"))
        }
    };
    result.map(|value| line.confidence.combine(value))
}

fn calculus_obligation(kind: CalcKind, formula: &Expr) -> Option<Obligation> {
    match (kind, formula) {
        (CalcKind::Deriv, Expr::Deriv { .. }) => Some(Obligation::DerivativeCheck),
        (CalcKind::Antideriv, Expr::Integral { .. }) => Some(Obligation::AntiderivativeCheck),
        (CalcKind::Limit { .. }, Expr::Limit { .. }) => Some(Obligation::LimitCheck),
        (CalcKind::Det, Expr::Det(_)) => Some(Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        }),
        _ => None,
    }
}

fn role_ok(ctx: &VerificationContext<'_>, step: &Step, role: AssignRole, value: &Expr) -> bool {
    match role {
        AssignRole::PolyCoeff { degree } => coefficient_matches(ctx, step, degree, value),
        AssignRole::VietaSum => vieta_matches(ctx, step, value, true),
        AssignRole::VietaProduct => vieta_matches(ctx, step, value, false),
        AssignRole::SubExpr
        | AssignRole::FactorSplit
        | AssignRole::IntegralSplit
        | AssignRole::QuotientSplit => contains_subexpr(&step.before, value),
    }
}

fn coefficients(ctx: &VerificationContext<'_>, step: &Step) -> Option<BTreeMap<u32, QuadSurd>> {
    let var = ctx.target_var.cloned().or_else(|| {
        let symbols = step.before.free_symbols();
        (symbols.len() == 1)
            .then(|| symbols.into_iter().next())
            .flatten()
    })?;
    residual_polynomial(&step.before)
        .and_then(|poly| super::super::rational_eval::univariate(&poly, &var))
}

fn coefficient_matches(
    ctx: &VerificationContext<'_>,
    step: &Step,
    degree: u8,
    value: &Expr,
) -> bool {
    let Some(coefficients) = coefficients(ctx, step) else {
        return false;
    };
    let coefficient = coefficients
        .get(&u32::from(degree))
        .cloned()
        .unwrap_or_else(eval::zero_surd);
    expr_equiv(&coefficient.to_expr(), value)
}

fn vieta_matches(ctx: &VerificationContext<'_>, step: &Step, value: &Expr, sum: bool) -> bool {
    let Some(coefficients) = coefficients(ctx, step) else {
        return false;
    };
    let Some(degree) = coefficients.keys().next_back().copied() else {
        return false;
    };
    if degree == 0 {
        return false;
    }
    let leading = coefficients
        .get(&degree)
        .cloned()
        .unwrap_or_else(eval::zero_surd);
    let negative = QuadSurd::from_rat(&Rat::from_i64(-1));
    let expected = if sum {
        coefficients
            .get(&(degree - 1))
            .cloned()
            .unwrap_or_else(eval::zero_surd)
            .checked_div(&leading)
            .ok()
            .and_then(|ratio| ratio.checked_mul(&negative).ok())
    } else {
        coefficients
            .get(&0)
            .cloned()
            .unwrap_or_else(eval::zero_surd)
            .checked_div(&leading)
            .ok()
            .map(|ratio| {
                if degree % 2 == 0 {
                    ratio
                } else {
                    ratio.checked_mul(&negative).unwrap_or(ratio)
                }
            })
    };
    expected.is_some_and(|expected| expr_equiv(&expected.to_expr(), value))
}

fn atom_symbol(expr: &Expr) -> Option<SymbolId> {
    match expr {
        Expr::Symbol(name) => Some(name.clone()),
        Expr::FuncCall { name, order, args } if *order == 0 && args.is_empty() => {
            Some(name.clone())
        }
        _ => None,
    }
}

fn contains_subexpr(haystack: &Expr, needle: &Expr) -> bool {
    if expr_equiv(haystack, needle) {
        return true;
    }
    match haystack {
        Expr::Pow(base, exponent) => contains_pair(base, exponent, needle),
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().any(|item| contains_subexpr(item, needle))
        }
        Expr::Func(_, args) | Expr::FuncCall { args, .. } => {
            args.iter().any(|arg| contains_subexpr(arg, needle))
        }
        Expr::Rel(_, left, right) => contains_pair(left, right, needle),
        Expr::Deriv { body, .. }
        | Expr::Integral { body, .. }
        | Expr::EvalBar { body, .. }
        | Expr::Det(body) => contains_subexpr(body, needle),
        Expr::Limit { body, point, .. } => contains_pair(body, point, needle),
        Expr::Sum {
            body, lower, upper, ..
        } => contains_subexpr(body, needle) || contains_pair(lower, upper, needle),
        Expr::Matrix(rows) => rows
            .iter()
            .flatten()
            .any(|cell| contains_subexpr(cell, needle)),
        _ => false,
    }
}

fn contains_pair(left: &Expr, right: &Expr, needle: &Expr) -> bool {
    contains_subexpr(left, needle) || contains_subexpr(right, needle)
}

fn substitute_bindings(expr: &Expr, bindings: &BTreeMap<SymbolId, Expr>) -> Expr {
    let mut current = expr.clone();
    for (sym, value) in bindings {
        current = super::super::domain_check::substitute_expr(&current, sym, value);
    }
    current
}

pub(crate) fn calc_chain_equiv(left: &Expr, right: &Expr) -> bool {
    !contains_opaque(left) && !contains_opaque(right) && expr_equiv(left, right)
}

fn contains_opaque(expr: &Expr) -> bool {
    matches!(expr, Expr::Opaque(_)) || expr.any_child(contains_opaque)
}

fn expr_equiv(left: &Expr, right: &Expr) -> bool {
    if eval::equivalent(left, right)
        || super::super::trig_equiv::equivalent(left, right)
        || super::super::calc_deriv_equiv::equivalent_in_domain(
            left,
            right,
            &crate::ast::Domain::real(),
        )
        || super::super::complex_verify_core::equivalent(left, right)
    {
        return true;
    }
    let l = super::super::trig_equiv_identities::exact_values(left, 0);
    let r = super::super::trig_equiv_identities::exact_values(right, 0);
    eval::equivalent(&l, &r)
        || super::super::trig_equiv::equivalent(&l, &r)
        || super::super::calc_deriv_equiv::equivalent_in_domain(&l, &r, &crate::ast::Domain::real())
}
