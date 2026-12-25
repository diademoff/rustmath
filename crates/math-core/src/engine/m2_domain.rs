//! Domain-guard collection for M2 equations, expressions and inequalities.
//!
//! The collected guards are attached as a verified `DomainGuards` conclusion so
//! that no step-0 transform no-op is emitted for guarded problems.

use crate::ast::{
    Constraint, DomainGuardItem, Expr, MethodId, Obligation, RelOp, StepDetail, StepKind, SymbolId,
    Unsupported,
};

use super::kernels::{KernelOutcome, KernelStep};
use super::{log_eq, poly_extract, radical_eq, rational_eq};

pub(crate) fn collect_domain(
    current: &Expr,
    problem: &Expr,
    method: MethodId,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if method == MethodId::PowersLogsStandard {
        reject_ambiguous_symbolic_parity(problem)?;
        reject_unsimplifiable_nested(problem)?;
    }
    let guards = match target {
        Some(var) => domain_guards(method, current, problem, var)?,
        None => targetless_guards(method, current, problem),
    };
    if guards.is_empty() {
        return Ok(None);
    }
    let items = guards
        .iter()
        .cloned()
        .map(|constraint| {
            let simplified = simplify_guard(&constraint, target);
            DomainGuardItem {
                constraint,
                simplified,
            }
        })
        .collect();
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: current.clone(),
            obligation: relation_obligation(current),
            args: Vec::new(),
            kind: StepKind::Conclusion,
            rule: None,
            detail: Some(StepDetail::DomainGuards(items)),
            substeps: Vec::new(),
        },
        answer: None,
        guards,
        extra_steps: Vec::new(),
    }))
}

pub(super) fn relation_obligation(current: &Expr) -> Obligation {
    match current {
        Expr::Rel(RelOp::Eq, _, _) => Obligation::EqAddSub,
        Expr::Rel(_, _, _) => Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        },
        _ => Obligation::ExprIdentity,
    }
}

fn domain_guards(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Vec<Constraint>, Unsupported> {
    Ok(match method {
        MethodId::RationalStandard => {
            let mut guards = match poly_extract::rational_rewrite(problem, var) {
                Ok(Some(rewrite)) => rewrite.guards,
                Ok(None) | Err(Unsupported::OutOfScope("polynomial_degree_exceeded")) => {
                    super::multivar_rat::collect_denom_guards(problem)
                }
                Err(err) => return Err(err),
            };
            match poly_extract::rational_rewrite(current, var) {
                Ok(Some(rewrite)) => extend_guards(&mut guards, rewrite.guards),
                Ok(None) | Err(Unsupported::OutOfScope("polynomial_degree_exceeded")) => {
                    extend_guards(
                        &mut guards,
                        super::multivar_rat::collect_denom_guards(current),
                    );
                }
                Err(err) => return Err(err),
            }
            guards
        }
        MethodId::RationalEqStandard => rational_eq::rational_guards(problem, var)?
            .into_iter()
            .map(Constraint::non_zero)
            .collect(),
        MethodId::RadicalEqIsolateSquare => radical_eq::radical_guards(problem, var),
        MethodId::LogarithmicEqStandard => log_eq::log_guards(problem, var),
        MethodId::PowersLogsStandard => {
            let mut guards = Vec::new();
            let canonical = crate::canon::canon(problem).ok();
            let ref_expr = canonical.as_ref().unwrap_or(current);
            for sym in problem
                .free_symbols()
                .union(&current.free_symbols())
                .cloned()
                .collect::<std::collections::BTreeSet<_>>()
            {
                extend_guards(
                    &mut guards,
                    log_eq::powers_logs_guards(problem, ref_expr, &sym),
                );
            }
            collect_pow_guards(ref_expr, &mut guards);
            collect_pow_guards(problem, &mut guards);
            guards
        }
        MethodId::InequalitySignChart => inequality_guards(current, problem, var)?,
        MethodId::ExponentialEqStandard => exp_guards(current, problem, var)?,
        MethodId::ParametricStandard => super::m2_literal::guards(problem, var)?,
        MethodId::ArithmeticStandard | MethodId::PolyStandard | MethodId::AbsoluteEqSplit => {
            let mut guards = Vec::new();
            collect_pow_guards(current, &mut guards);
            collect_pow_guards(problem, &mut guards);
            guards
        }
        _ => return Ok(Vec::new()),
    })
}

fn targetless_guards(method: MethodId, current: &Expr, problem: &Expr) -> Vec<Constraint> {
    let mut guards = Vec::new();
    match method {
        MethodId::PowersLogsStandard => {
            let canonical = crate::canon::canon(problem).ok();
            let ref_expr = canonical.as_ref().unwrap_or(current);
            for sym in problem
                .free_symbols()
                .union(&current.free_symbols())
                .cloned()
                .collect::<std::collections::BTreeSet<_>>()
            {
                extend_guards(
                    &mut guards,
                    log_eq::powers_logs_guards(problem, ref_expr, &sym),
                );
            }
            collect_pow_guards(ref_expr, &mut guards);
            collect_pow_guards(problem, &mut guards);
        }
        MethodId::ArithmeticStandard | MethodId::PolyStandard | MethodId::AbsoluteEqSplit => {
            collect_pow_guards(current, &mut guards);
            collect_pow_guards(problem, &mut guards);
        }
        _ => {}
    }
    guards
}

pub(crate) fn collect_pow_guards(expr: &Expr, out: &mut Vec<Constraint>) {
    match expr {
        Expr::Pow(base, exp) => {
            if !base.free_symbols().is_empty() {
                if let Some(value) = super::steps_m1_arith::numeric(exp) {
                    if value.is_zero() || value.is_negative() {
                        extend_guards(out, [Constraint::non_zero(base.as_ref().clone())]);
                    }
                    if value
                        .denom()
                        .checked_rem_euclid(&crate::num::Int::from_i64(2))
                        .is_ok_and(|rem| rem.is_zero())
                    {
                        extend_guards(out, [Constraint::non_negative(base.as_ref().clone())]);
                    }
                } else if symbolic_exponent_needs_positive(exp, base) {
                    // A non-rational exponent needs a positive real base, except
                    // for an unrelated plain index such as `x^n`.
                    extend_guards(out, [Constraint::positive(base.as_ref().clone())]);
                }
            }
            collect_pow_guards(base, out);
            collect_pow_guards(exp, out);
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) | Expr::Func(_, items) => {
            for item in items {
                collect_pow_guards(item, out);
            }
        }
        Expr::Rel(_, left, right) => {
            collect_pow_guards(left, out);
            collect_pow_guards(right, out);
        }
        _ => {}
    }
}

fn symbolic_exponent_needs_positive(exponent: &Expr, base: &Expr) -> bool {
    match exponent {
        Expr::Symbol(_) => base == exponent || !base.free_symbols().is_empty(),
        _ => true,
    }
}

/// Rejects bare symbolic expressions whose real domain/simplification depends on
/// unconstrained exponent/root-index parity or sign (`root(m+n, ...)`, `ln(u^m)`).
fn reject_ambiguous_symbolic_parity(expr: &Expr) -> Result<(), Unsupported> {
    reject_ambiguous_symbolic_parity_depth(expr, 0)
}

fn reject_unsimplifiable_nested(expr: &Expr) -> Result<(), Unsupported> {
    if has_nested_symbolic_log(expr, false) || has_symbolic_higher_root_cluster(expr) {
        return Err(Unsupported::OutOfScope("nested_symbolic_radical_or_log"));
    }
    if expr.free_symbols().is_empty()
        && has_incompatible_nested_const_root(expr)
        && crate::verify::prime_power_rat(expr).is_none()
    {
        return Err(Unsupported::OutOfScope("incompatible_nested_const_radical"));
    }
    Ok(())
}

fn has_nested_symbolic_log(expr: &Expr, in_log: bool) -> bool {
    match expr {
        Expr::Func(
            crate::ast::FuncKind::Ln | crate::ast::FuncKind::Log10 | crate::ast::FuncKind::Log,
            args,
        ) => {
            if in_log && !expr.free_symbols().is_empty() {
                return true;
            }
            args.iter().any(|a| has_nested_symbolic_log(a, true))
        }
        other => other.any_child(|c| has_nested_symbolic_log(c, in_log)),
    }
}

fn has_symbolic_higher_root_cluster(expr: &Expr) -> bool {
    use crate::ast::FuncKind;
    fn has_sym_root_ge3(e: &Expr) -> bool {
        match e {
            Expr::Func(FuncKind::Root, a) if a.len() == 2 && !a[1].free_symbols().is_empty() => {
                true
            }
            other => other.any_child(has_sym_root_ge3),
        }
    }
    fn has_sym_sqrt(e: &Expr) -> bool {
        match e {
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && !a[0].free_symbols().is_empty() => {
                true
            }
            other => other.any_child(has_sym_sqrt),
        }
    }
    fn has_nested_mixed(e: &Expr) -> bool {
        match e {
            Expr::Func(FuncKind::Root, a) if a.len() == 2 && has_sym_sqrt(&a[1]) => true,
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && has_sym_root_ge3(&a[0]) => true,
            other => other.any_child(has_nested_mixed),
        }
    }
    fn has_multivar_sqrt(e: &Expr) -> bool {
        match e {
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0].free_symbols().len() >= 2 => true,
            other => other.any_child(has_multivar_sqrt),
        }
    }
    has_nested_mixed(expr) || (has_sym_root_ge3(expr) && has_multivar_sqrt(expr))
}

fn has_incompatible_nested_const_root(expr: &Expr) -> bool {
    use crate::ast::FuncKind;
    fn has_any_rad(e: &Expr) -> bool {
        matches!(e, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _))
            || matches!(e, Expr::Pow(_, p) if super::steps_m1_arith::numeric(p).is_some_and(|r| !r.is_integer()))
            || e.any_child(has_any_rad)
    }
    match expr {
        Expr::Pow(b, e)
            if super::steps_m1_arith::numeric(e)
                .is_some_and(|r| r.denom().to_i64().is_some_and(|d| d >= 3))
                && has_any_rad(b) =>
        {
            true
        }
        other => other.any_child(has_incompatible_nested_const_root),
    }
}

fn reject_ambiguous_symbolic_parity_depth(expr: &Expr, depth: usize) -> Result<(), Unsupported> {
    use crate::ast::FuncKind;
    if depth > 64 {
        return Ok(());
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            if !args[0].free_symbols().is_empty() {
                return Err(Unsupported::NeedsAssumption {
                    reason: "symbolic_root_degree",
                    symbols: args[0].free_symbols().into_iter().collect(),
                });
            }
            reject_ambiguous_symbolic_parity_depth(&args[1], next)
        }
        Expr::Func(FuncKind::Ln | FuncKind::Log10 | FuncKind::Log, args) => {
            if let Some(Expr::Pow(base, exp)) = args.first()
                && !exp.free_symbols().is_empty()
                && !base.free_symbols().is_empty()
            {
                return Err(Unsupported::NeedsAssumption {
                    reason: "symbolic_exponent_parity",
                    symbols: exp.free_symbols().into_iter().collect(),
                });
            }
            for arg in args {
                reject_ambiguous_symbolic_parity_depth(arg, next)?;
            }
            Ok(())
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) | Expr::Func(_, items) => {
            for item in items {
                reject_ambiguous_symbolic_parity_depth(item, next)?;
            }
            Ok(())
        }
        Expr::Pow(base, exp) => {
            reject_ambiguous_symbolic_parity_depth(base, next)?;
            reject_ambiguous_symbolic_parity_depth(exp, next)
        }
        Expr::Rel(_, left, right) => {
            reject_ambiguous_symbolic_parity_depth(left, next)?;
            reject_ambiguous_symbolic_parity_depth(right, next)
        }
        _ => Ok(()),
    }
}

fn inequality_guards(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Vec<Constraint>, Unsupported> {
    let mut guards = Vec::new();
    if let Expr::Rel(_, left, right) = current {
        let diff = Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]);
        match poly_extract::rational_rewrite(&diff, var) {
            Ok(Some(rewrite)) => guards.extend(rewrite.guards),
            Ok(None) | Err(Unsupported::OutOfScope("polynomial_degree_exceeded")) => {}
            Err(err) => return Err(err),
        }
    }
    extend_guards(&mut guards, radical_eq::expression_guards(current, var));
    extend_guards(&mut guards, radical_eq::expression_guards(problem, var));
    extend_guards(&mut guards, log_eq::log_guards(problem, var));
    collect_pow_guards(problem, &mut guards);
    collect_pow_guards(current, &mut guards);
    Ok(guards)
}

fn exp_guards(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Vec<Constraint>, Unsupported> {
    let mut guards = Vec::new();
    if let Some(residual) = poly_extract::equation_residual(problem)
        && let Some(rewrite) = poly_extract::rational_rewrite(&residual, var)?
    {
        guards.extend(rewrite.guards);
    }
    extend_guards(&mut guards, log_eq::log_guards(problem, var));
    extend_guards(&mut guards, log_eq::log_guards(current, var));
    collect_pow_guards(problem, &mut guards);
    collect_pow_guards(current, &mut guards);
    Ok(guards)
}

fn canon_constraint(c: &Constraint) -> Constraint {
    let norm = |e: &Expr| crate::canon::canon(e).unwrap_or_else(|_| e.clone());
    match c {
        Constraint::NonZero(e) => Constraint::NonZero(norm(e)),
        Constraint::Zero(e) => Constraint::Zero(norm(e)),
        Constraint::Positive(e) => Constraint::Positive(norm(e)),
        Constraint::NonNegative(e) => Constraint::NonNegative(norm(e)),
        Constraint::Negative(e) => Constraint::Negative(norm(e)),
    }
}

fn extend_guards(guards: &mut Vec<Constraint>, extra: impl IntoIterator<Item = Constraint>) {
    for guard in extra {
        let key = canon_constraint(&guard);
        if !guards
            .iter()
            .any(|existing| existing == &guard || canon_constraint(existing) == key)
        {
            guards.push(guard);
        }
    }
}

fn simplify_guard(constraint: &Constraint, target: Option<&SymbolId>) -> Vec<Expr> {
    let (expr, base_op, flip_op) = match constraint {
        Constraint::NonZero(e) => (e, RelOp::Neq, RelOp::Neq),
        Constraint::Zero(e) => (e, RelOp::Eq, RelOp::Eq),
        Constraint::Positive(e) => (e, RelOp::Gt, RelOp::Lt),
        Constraint::NonNegative(e) => (e, RelOp::Ge, RelOp::Le),
        Constraint::Negative(e) => (e, RelOp::Lt, RelOp::Gt),
    };
    let Some(var) = guard_var(expr, target) else {
        return Vec::new();
    };
    let Ok(Some(coeffs)) = poly_extract::expression_coefficients(expr, &var) else {
        return Vec::new();
    };
    match coeffs.keys().next_back().copied().unwrap_or(0) {
        1 => simplify_linear_guard(&coeffs, &var, base_op, flip_op),
        2 if matches!(constraint, Constraint::NonZero(_)) => simplify_quad_nonzero(&coeffs, &var),
        _ => Vec::new(),
    }
}

fn guard_var(expr: &Expr, target: Option<&SymbolId>) -> Option<SymbolId> {
    if let Some(v) = target {
        return Some(v.clone());
    }
    let syms = expr.free_symbols();
    (syms.len() == 1).then(|| syms.into_iter().next()).flatten()
}

fn simplify_linear_guard(
    coeffs: &std::collections::BTreeMap<u32, crate::num::Rat>,
    var: &SymbolId,
    base_op: RelOp,
    flip_op: RelOp,
) -> Vec<Expr> {
    let a = coeffs
        .get(&1)
        .cloned()
        .unwrap_or_else(crate::num::Rat::zero);
    let b = coeffs
        .get(&0)
        .cloned()
        .unwrap_or_else(crate::num::Rat::zero);
    if a.is_zero() || (a.is_one() && b.is_zero()) {
        return Vec::new();
    }
    let Ok(bound) = b.neg_val().checked_div(&a) else {
        return Vec::new();
    };
    let op = if a.is_negative() { flip_op } else { base_op };
    vec![Expr::rel(
        op,
        Expr::Symbol(var.clone()),
        poly_extract::rat_expr(&bound),
    )]
}

fn simplify_quad_nonzero(
    coeffs: &std::collections::BTreeMap<u32, crate::num::Rat>,
    var: &SymbolId,
) -> Vec<Expr> {
    let Ok(poly) = super::alg_eq::unipoly_from_map(coeffs) else {
        return Vec::new();
    };
    let Ok(extraction) = super::alg_eq::real_roots(&poly) else {
        return Vec::new();
    };
    if extraction.unresolved_real
        || !(extraction.roots.len() == 2
            || (extraction.roots.len() == 1 && extraction.roots[0].1 == 2))
    {
        return Vec::new();
    }
    extraction
        .roots
        .into_iter()
        .map(|(root, _)| Expr::rel(RelOp::Neq, Expr::Symbol(var.clone()), root))
        .collect()
}
