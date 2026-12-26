//! Assumption-carrying `Expr::System` solver wrapper.
//!
//! Handles textbook problems whose domain/parameter assumptions are expressed
//! via `{ sys` (`system(main, a >= 0, b <= 0, ...)` or `system(eq1, eq2, a != 0)`):
//! - Form A: Expression + sign/domain assumptions (`root(4, 162*a^6), a >= 0`).
//! - Form B: Equation/inequality + parameter assumptions (`eq(x, a), a != 0`).
//! - Form C: Equation system + trailing parameter assumptions (`{eq1, eq2, a != 0}`).
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Condition, Confidence, Constraint, Domain, Expr, Guard, MethodId, Obligation, Opts,
    RelOp, Report, RuleId, Solution, Step, SymbolId, Unsupported,
};
use crate::canon::{canon, canon_expand};
use crate::verify::system_assumptions_verify::{
    extract_sign_facts, rel_to_constraint, resolve_under_domain,
};
use crate::verify::verify;

/// True when `input` is an `Expr::System` carrying domain/parameter assumption rows.
pub(crate) fn is_assumption_system(input: &Expr) -> bool {
    let Expr::System(items) = input else {
        return false;
    };
    if items.len() < 2 {
        return false;
    }
    if !matches!(items[0], Expr::Rel(..)) && items[1..].iter().all(is_domain_rel) {
        return true;
    }
    let (main_rels, trailing) = split_main_and_trailing(items);
    if main_rels.is_empty() || trailing.is_empty() {
        return false;
    }
    let main_syms: std::collections::BTreeSet<SymbolId> =
        main_rels.iter().flat_map(|e| e.free_symbols()).collect();
    let trail_syms: std::collections::BTreeSet<SymbolId> =
        trailing.iter().flat_map(|e| e.free_symbols()).collect();
    !trail_syms.is_empty() && trail_syms.len() < main_syms.len() && trail_syms.is_subset(&main_syms)
}

fn is_domain_rel(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Rel(
            RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge | RelOp::Neq,
            _,
            _
        )
    )
}

fn split_main_and_trailing(items: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    let mut split_at = items.len();
    while split_at > 1 && is_domain_rel(&items[split_at - 1]) {
        split_at -= 1;
    }
    if split_at == items.len() {
        return (items.to_vec(), Vec::new());
    }
    (items[..split_at].to_vec(), items[split_at..].to_vec())
}

/// Solves an assumption-carrying system and verifies the result independently.
pub(crate) fn solve_assumption_system(
    input: &Expr,
    opts: &Opts,
) -> Result<(Solution, Report), Unsupported> {
    let Expr::System(items) = input else {
        return Err(Unsupported::OutOfScope("invalid_assumption_system"));
    };
    if !matches!(items[0], Expr::Rel(..)) && items[1..].iter().all(is_domain_rel) {
        return solve_expr_with_assumptions(input, &items[0], &items[1..], opts);
    }
    let (main_rels, trailing) = split_main_and_trailing(items);
    solve_rel_with_param_assumptions(&main_rels, &trailing, opts)
}

fn build_domain_from_rels(rels: &[Expr]) -> Option<Domain> {
    let mut domain = Domain::real();
    for rel in rels {
        let c = rel_to_constraint(rel)?;
        domain.insert(c);
    }
    Some(domain)
}

fn solve_expr_with_assumptions(
    original: &Expr,
    expr: &Expr,
    conds: &[Expr],
    _opts: &Opts,
) -> Result<(Solution, Report), Unsupported> {
    let domain = build_domain_from_rels(conds)
        .ok_or(Unsupported::OutOfScope("invalid_assumption_constraint"))?;
    let facts = extract_sign_facts(&domain.constraints);

    let step0 = Step::transform(
        RuleId::new("kernel_eval_exact_arith"),
        original.clone(),
        expr.clone(),
        Obligation::ExprIdentity,
        Confidence::Proved,
        Vec::new(),
    );
    let extracted = resolve_under_domain(expr, &domain, &facts);
    let mid1 = canon_expand(&extracted)?;
    let mid2 = resolve_under_domain(&mid1, &domain, &facts);
    let mid3 = canon_expand(&mid2)?;
    let resolved = canon(&canon_expand(&resolve_under_domain(
        &mid3, &domain, &facts,
    ))?)?;

    let mut steps = vec![step0];
    let mut cur = expr.clone();
    if extracted != mid1 {
        cur = push_distinct_step(&mut steps, "arith_simplify_radicals", cur, extracted);
    }
    if mid1 != resolved {
        cur = push_distinct_step(&mut steps, "powers_logs_simplify", cur, mid1);
    }
    if mid2 != resolved && mid2 != cur {
        cur = push_distinct_step(&mut steps, "arith_simplify_radicals", cur, mid2);
    }
    push_distinct_step(&mut steps, "powers_logs_simplify", cur, resolved.clone());

    let solution = Solution {
        problem: original.clone(),
        method: MethodId::PowersLogsStandard,
        target_vars: expr.free_symbols().into_iter().collect(),
        steps,
        answer: Answer::Expr(resolved),
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    if !report.passed() {
        return Err(Unsupported::OutOfScope(
            "assumption_expr_verification_failed",
        ));
    }
    Ok((solution, report))
}

fn push_distinct_step(steps: &mut Vec<Step>, rule: &str, before: Expr, after: Expr) -> Expr {
    if before != after
        && !crate::verify::is_no_op(&before, &after)
        && crate::display_ast::expr_to_display(&before)
            != crate::display_ast::expr_to_display(&after)
    {
        steps.push(Step::transform(
            RuleId::new(rule),
            before,
            after.clone(),
            Obligation::ExprIdentity,
            Confidence::Proved,
            Vec::new(),
        ));
        return after;
    }
    before
}

fn solve_rel_with_param_assumptions(
    main_rels: &[Expr],
    trailing: &[Expr],
    opts: &Opts,
) -> Result<(Solution, Report), Unsupported> {
    let extra_domain = build_domain_from_rels(trailing)
        .ok_or(Unsupported::OutOfScope("invalid_assumption_constraint"))?;
    let main_problem = if main_rels.len() == 1 {
        main_rels[0].clone()
    } else {
        Expr::system(main_rels.to_vec())
    };
    let inner_opts = infer_unknowns(main_rels.len(), &main_problem, trailing, opts)?;
    let (mut sol, _rep) = super::api::solve_with_report(&main_problem, &inner_opts)?;
    for c in &extra_domain.constraints {
        sol.domain.insert(c.clone());
    }
    let mut sol_filtered = sol.clone();
    if let Answer::Conditional { branches } = &mut sol_filtered.answer {
        let kept: Vec<_> = branches
            .iter()
            .filter(|b| !branch_contradicts(&b.condition, &extra_domain.constraints))
            .cloned()
            .collect();
        if !kept.is_empty() && kept.len() < branches.len() {
            *branches = kept;
            let rep_filtered = verify(&sol_filtered);
            if rep_filtered.passed() {
                return Ok((sol_filtered, rep_filtered));
            }
        }
    }
    let rep = verify(&sol);
    if !rep.passed() {
        return Err(Unsupported::OutOfScope(
            "assumption_rel_verification_failed",
        ));
    }
    Ok((sol, rep))
}

fn branch_contradicts(
    cond: &Condition,
    assumptions: &std::collections::BTreeSet<Constraint>,
) -> bool {
    for g in cond.guards() {
        for ac in assumptions {
            if guard_contradicts_constraint(g, ac) {
                return true;
            }
        }
    }
    false
}

fn guard_contradicts_constraint(g: &Guard, c: &Constraint) -> bool {
    match (g.op(), c) {
        (RelOp::Eq, Constraint::NonZero(y) | Constraint::Positive(y) | Constraint::Negative(y)) => {
            g.lhs() == y
        }
        (RelOp::Gt, Constraint::Negative(y) | Constraint::Zero(y))
        | (RelOp::Lt, Constraint::Positive(y) | Constraint::Zero(y)) => g.lhs() == y,
        _ => false,
    }
}

fn infer_unknowns(
    arity: usize,
    main_problem: &Expr,
    trailing: &[Expr],
    opts: &Opts,
) -> Result<Opts, Unsupported> {
    let mut inner_opts = opts.clone();
    let trail_syms: std::collections::BTreeSet<SymbolId> =
        trailing.iter().flat_map(|e| e.free_symbols()).collect();
    // A bound on an unknown filters its solutions. Passing it to a solver
    // for the main relation alone would lose the filter in the answer.
    if opts
        .target_var()
        .into_iter()
        .chain(opts.system_vars().unwrap_or_default())
        .any(|v| trail_syms.contains(v))
    {
        return Err(Unsupported::OutOfScope("target_constraint"));
    }
    if arity == 1 && inner_opts.target_var().is_none() {
        let non_param: Vec<SymbolId> = main_problem
            .free_symbols()
            .into_iter()
            .filter(|s| !trail_syms.contains(s))
            .collect();
        if non_param.len() == 1 {
            inner_opts = inner_opts.with_target_var(non_param[0].clone());
        }
    }
    if arity >= 2 && inner_opts.system_vars().is_none() {
        let non_param: Vec<SymbolId> = main_problem
            .free_symbols()
            .into_iter()
            .filter(|s| !trail_syms.contains(s))
            .collect();
        if !non_param.is_empty() && non_param.len() <= arity {
            inner_opts = inner_opts.with_system_vars(non_param);
        }
    }
    Ok(inner_opts)
}
