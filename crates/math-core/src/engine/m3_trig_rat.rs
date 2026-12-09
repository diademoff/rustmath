//! Single-angle rational trigonometric simplification over `Q(sin u, cos u)`
//! modulo `sin(u)^2 + cos(u)^2 = 1`, with textbook intermediate steps.

use crate::ast::{Answer, Constraint, Expr, FuncKind, Obligation, Step, SymbolId, Unsupported};
use crate::canon::canon;

use super::kernels::{KernelOutcome, KernelStep};
use super::m3_trig_rat_poly::{reduce_in_quotient, to_rational};

/// Simplifies a symbolic single-angle rational trigonometric expression.
pub(crate) fn simplify(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(angle) = single_trig_angle(current) else {
        return Ok(None);
    };
    let s_sym = SymbolId::new("\u{1}s");
    let c_sym = SymbolId::new("\u{1}c");
    let has_other = contains_non_sincos(current);
    let sin_cos_expr = if has_other {
        to_sin_cos(current)
    } else {
        current.clone()
    };
    let Some((num, den)) = to_rational(&sin_cos_expr, &angle, &s_sym, &c_sym)? else {
        return Ok(None);
    };
    if den.is_zero() {
        return Ok(None);
    }
    let cand_s = reduce_in_quotient(&num, &den, &s_sym, &c_sym, &angle, true)?;
    let cand_c = reduce_in_quotient(&num, &den, &s_sym, &c_sym, &angle, false)?;
    let Some((reduced_raw, compact_opt)) = pick_best(cand_s, cand_c) else {
        return Ok(None);
    };
    let reduced = canon(&reduced_raw)?;
    let final_expr = match compact_opt {
        Some(compact) => canon(&compact)?,
        None => reduced.clone(),
    };
    if !strictly_simpler(&final_expr, current) {
        return Ok(None);
    }
    build_outcome(current, has_other, &sin_cos_expr, reduced, final_expr)
}

fn build_outcome(
    current: &Expr,
    has_other: bool,
    sin_cos_expr: &Expr,
    reduced: Expr,
    final_expr: Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut steps = Vec::new();
    if has_other {
        let rewritten = canon(sin_cos_expr)?;
        if display_differs(current, &rewritten) && display_differs(&rewritten, &reduced) {
            steps.push(trig_step(
                rewritten,
                "kernel_trig_to_sin_cos",
                vec![current.clone()],
            ));
        }
    }
    let pythag_args = if steps.is_empty() {
        vec![current.clone()]
    } else {
        Vec::new()
    };
    steps.push(trig_step(
        reduced.clone(),
        "kernel_trig_pythag_simplify",
        pythag_args,
    ));
    if display_differs(&reduced, &final_expr) {
        steps.push(trig_step(
            final_expr.clone(),
            "kernel_trig_evaluate",
            Vec::new(),
        ));
    }
    let mut guards = Vec::new();
    collect_all_guards(current, &mut guards);
    for s in &steps {
        collect_all_guards(&s.after, &mut guards);
    }
    let step = steps.remove(0);
    let extra_steps = steps.into_iter().map(|s| (s.rule, s)).collect();
    Ok(Some(KernelOutcome {
        step,
        answer: Some(Answer::Expr(final_expr)),
        guards,
        extra_steps,
    }))
}

fn collect_all_guards(expr: &Expr, guards: &mut Vec<Constraint>) {
    super::deriv::collect_pole_guards(expr, guards);
    super::deriv::structural_guards(expr, guards);
}

fn trig_step(after: Expr, rule: &'static str, args: Vec<Expr>) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::TrigIdentity,
        args,
        kind: Step::default_kind_for(&Obligation::TrigIdentity),
        rule: Some(rule),
        detail: None,
        substeps: Vec::new(),
    }
}

fn display_differs(a: &Expr, b: &Expr) -> bool {
    a != b && crate::display_ast::expr_to_display(a) != crate::display_ast::expr_to_display(b)
}

fn single_trig_angle(expr: &Expr) -> Option<Expr> {
    let mut angle: Option<Expr> = None;
    if !scan_angles(expr, &mut angle) {
        return None;
    }
    angle.filter(|u| !u.free_symbols().is_empty())
}

fn scan_angles(expr: &Expr, angle: &mut Option<Expr>) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Add(items) | Expr::Mul(items) => items.iter().all(|i| scan_angles(i, angle)),
        Expr::Pow(base, exp) => {
            matches!(exp.as_ref(), Expr::Int(v) if v.to_i64().is_some_and(|n| n.abs() <= 6))
                && scan_angles(base, angle)
        }
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc,
            args,
        ) if args.len() == 1 => {
            let arg = &args[0];
            match angle {
                Some(existing) => existing == arg,
                None => {
                    *angle = Some(arg.clone());
                    true
                }
            }
        }
        _ => false,
    }
}

fn contains_non_sincos(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Tan | FuncKind::Cot | FuncKind::Sec | FuncKind::Csc, _) => true,
        other => other.any_child(contains_non_sincos),
    }
}

fn to_sin_cos(expr: &Expr) -> Expr {
    match expr {
        Expr::Add(items) => Expr::add(items.iter().map(to_sin_cos).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(to_sin_cos).collect()),
        Expr::Pow(base, exp) => Expr::pow(to_sin_cos(base), exp.as_ref().clone()),
        Expr::Func(kind, args) if args.len() == 1 => {
            let u = args[0].clone();
            let s = Expr::func(FuncKind::Sin, vec![u.clone()]);
            let c = Expr::func(FuncKind::Cos, vec![u]);
            match kind {
                FuncKind::Tan => Expr::mul(vec![s, Expr::pow(c, Expr::int(-1))]),
                FuncKind::Cot => Expr::mul(vec![c, Expr::pow(s, Expr::int(-1))]),
                FuncKind::Sec => Expr::pow(c, Expr::int(-1)),
                FuncKind::Csc => Expr::pow(s, Expr::int(-1)),
                _ => expr.clone(),
            }
        }
        other => other.clone(),
    }
}

fn pick_best(
    a: Option<(Expr, Option<Expr>)>,
    b: Option<(Expr, Option<Expr>)>,
) -> Option<(Expr, Option<Expr>)> {
    match (a, b) {
        (Some(x), Some(y)) => {
            let sx = expr_score(x.1.as_ref().unwrap_or(&x.0));
            let sy = expr_score(y.1.as_ref().unwrap_or(&y.0));
            Some(if sx <= sy { x } else { y })
        }
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

fn strictly_simpler(candidate: &Expr, original: &Expr) -> bool {
    display_differs(candidate, original) && expr_score(candidate) < expr_score(original)
}

fn expr_score(expr: &Expr) -> (usize, usize) {
    (trig_call_count(expr), expr.node_count())
}

fn trig_call_count(expr: &Expr) -> usize {
    match expr {
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc,
            args,
        ) => 1 + args.iter().map(trig_call_count).sum::<usize>(),
        Expr::Add(items) | Expr::Mul(items) => items.iter().map(trig_call_count).sum(),
        Expr::Pow(b, e) => trig_call_count(b) + trig_call_count(e),
        Expr::Func(_, args) => args.iter().map(trig_call_count).sum(),
        _ => 0,
    }
}
