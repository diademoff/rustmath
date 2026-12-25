//! Arithmetic expressions containing embedded definite integrals
//! (e.g., `1/(b-a) * ∫_a^b f(x) dx` or `c1 * ∫_a^b f(x) dx + c2 * ∫_c^d g(x) dx`).
//!
//! Each inner definite integral is solved independently via `engine::solve` and
//! attached as a verified `SubProof`, followed by exact scalar simplification.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Expr, MethodId, Obligation, Opts, StepDetail, StepKind, SubProof, SubProofRole,
    SymbolId, Unsupported,
};
use crate::canon::{canon, canon_expand};

use super::kernels::{KernelOutcome, KernelStep};

const MAX_EMBEDDED_INTEGRALS: usize = 8;
const MAX_EMBED_DEPTH: usize = 24;

/// True when `expr` is an arithmetic combination containing at least one definite
/// integral (`Expr::Integral { bounds: Some(_), .. }`) and no other calculus/relation nodes.
pub(crate) fn is_embedded_definite(expr: &Expr) -> bool {
    if matches!(expr, Expr::Integral { .. }) {
        return false;
    }
    let mut count = 0usize;
    scan_embedded(expr, &mut count, 0) && count > 0 && count <= MAX_EMBEDDED_INTEGRALS
}

/// Returns the integration variable of the first embedded definite integral.
pub(crate) fn first_embedded_var(expr: &Expr) -> Option<SymbolId> {
    let mut integrals = Vec::new();
    collect_definite_integrals(expr, &mut integrals, 0);
    for item in integrals {
        if let Expr::Integral { var: Some(v), .. } = item {
            return Some(v);
        }
    }
    None
}

/// Evaluates each embedded definite integral with an independent verified `SubProof`,
/// substitutes its proved value, and simplifies the resulting scalar expression.
pub(crate) fn solve_embedded(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if !is_embedded_definite(problem) {
        return Ok(None);
    }
    let mut integrals = Vec::new();
    collect_definite_integrals(problem, &mut integrals, 0);
    if integrals.is_empty() || integrals.len() > MAX_EMBEDDED_INTEGRALS {
        return Ok(None);
    }
    let mut current = problem.clone();
    let mut steps = Vec::with_capacity(integrals.len() + 1);
    let mut guards = Vec::new();
    for inner in integrals {
        let (next, step, inner_guards) = eval_one_embedded(&current, inner)?;
        guards.extend(inner_guards);
        steps.push(step);
        current = next;
    }
    super::m3_trig_fallback::collect_eval_guards(&current, &mut guards);
    let simplified = canon_expand(&current).or_else(|_| canon(&current))?;
    let is_noop = current == simplified || crate::verify::is_no_op(&current, &simplified);
    let display_noop = crate::display_ast::expr_to_display(&current)
        == crate::display_ast::expr_to_display(&simplified);
    if !is_noop && display_noop {
        if current.free_symbols().is_empty() {
            current = simplified;
            if let Some(last) = steps.last_mut() {
                last.after = current.clone();
            }
        }
    } else if !is_noop || !matches!(problem, Expr::Mul(_)) {
        if !is_noop {
            current = simplified;
        }
        steps.push(KernelStep {
            after: current.clone(),
            obligation: Obligation::ExprIdentity,
            args: Vec::new(),
            kind: if is_noop {
                StepKind::Conclusion
            } else {
                StepKind::Transform
            },
            rule: Some("kernel_eval_exact_arith"),
            detail: None,
            substeps: Vec::new(),
        });
    }
    let first = steps.remove(0);
    Ok(Some(KernelOutcome {
        step: first,
        answer: Some(Answer::Expr(current)),
        guards,
        extra_steps: steps.into_iter().map(|s| (None, s)).collect(),
    }))
}

fn eval_one_embedded(
    current: &Expr,
    inner: Expr,
) -> Result<(Expr, KernelStep, Vec<crate::ast::Constraint>), Unsupported> {
    let bound_var = match &inner {
        Expr::Integral { var, .. } => var.clone(),
        _ => None,
    };
    let sol = super::api::solve(&inner, &Opts::new())?;
    let Answer::Expr(val) = sol.answer.clone() else {
        return Err(Unsupported::OutOfScope("embedded_integral_non_finite"));
    };
    let free_guards: Vec<_> = sol
        .domain
        .constraints
        .iter()
        .filter(|c| {
            bound_var
                .as_ref()
                .is_none_or(|bv| !constraint_expr(c).free_symbols().contains(bv))
        })
        .cloned()
        .collect();
    let subproof = SubProof {
        role: SubProofRole::DefinitePrimitive,
        problem: inner.clone(),
        target_vars: Vec::new(),
        method: MethodId::IntegralDefinite,
        domain: sol.domain,
        steps: sol.steps,
        answer: sol.answer,
        confidence: sol.confidence,
    };
    let next = replace_first(current, &inner, &val);
    let step = KernelStep {
        after: next.clone(),
        obligation: Obligation::IntegralStep { subst: None },
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some("integrate_definite"),
        detail: Some(StepDetail::SubProof(Box::new(subproof))),
        substeps: Vec::new(),
    };
    Ok((next, step, free_guards))
}

fn constraint_expr(c: &crate::ast::Constraint) -> &Expr {
    use crate::ast::Constraint;
    match c {
        Constraint::NonZero(e)
        | Constraint::Positive(e)
        | Constraint::Negative(e)
        | Constraint::NonNegative(e)
        | Constraint::Zero(e) => e,
    }
}

fn scan_embedded(expr: &Expr, count: &mut usize, depth: usize) -> bool {
    if depth > MAX_EMBED_DEPTH {
        return false;
    }
    match expr {
        Expr::Integral {
            body,
            bounds: Some((lower, upper)),
            ..
        } => {
            if has_any_calculus(body) || has_any_calculus(lower) || has_any_calculus(upper) {
                return false;
            }
            *count += 1;
            true
        }
        Expr::Integral { bounds: None, .. }
        | Expr::Deriv { .. }
        | Expr::Limit { .. }
        | Expr::EvalBar { .. }
        | Expr::Rel(_, _, _)
        | Expr::System(_) => false,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| scan_embedded(i, count, depth + 1))
        }
        Expr::Pow(b, e) => scan_embedded(b, count, depth + 1) && scan_embedded(e, count, depth + 1),
        Expr::Func(_, args) => args.iter().all(|a| !has_any_calculus(a)),
        _ => true,
    }
}

fn has_any_calculus(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Integral { .. } | Expr::Deriv { .. } | Expr::Limit { .. } | Expr::EvalBar { .. }
    ) || expr.any_child(has_any_calculus)
}

fn collect_definite_integrals(expr: &Expr, out: &mut Vec<Expr>, depth: usize) {
    if depth > MAX_EMBED_DEPTH || out.len() >= MAX_EMBEDDED_INTEGRALS {
        return;
    }
    match expr {
        Expr::Integral {
            bounds: Some(_), ..
        } => out.push(expr.clone()),
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_definite_integrals(item, out, depth + 1);
            }
        }
        Expr::Pow(b, e) => {
            collect_definite_integrals(b, out, depth + 1);
            collect_definite_integrals(e, out, depth + 1);
        }
        _ => {}
    }
}

fn replace_first(expr: &Expr, target: &Expr, replacement: &Expr) -> Expr {
    let mut done = false;
    replace_once(expr, target, replacement, &mut done, 0)
}

fn replace_once(
    expr: &Expr,
    target: &Expr,
    replacement: &Expr,
    done: &mut bool,
    depth: usize,
) -> Expr {
    if *done || depth > MAX_EMBED_DEPTH {
        return expr.clone();
    }
    if expr == target {
        *done = true;
        return replacement.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| replace_once(i, target, replacement, done, next))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| replace_once(i, target, replacement, done, next))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            replace_once(b, target, replacement, done, next),
            replace_once(e, target, replacement, done, next),
        ),
        other => other.clone(),
    }
}
