//! Fallback solver for power-log equations (`x^{P(log_B(x))} = c*x^r`) and
//! variable-base / polynomial logarithmic equations in `t = log_B(x)`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Domain, Expr, FuncKind, InjectiveKind,
    MethodId, Obligation, Opts, Report, Root, RuleId, Solution, Step, StepKind, SymbolId,
    Unsupported,
};
use crate::verify::verify;

use super::exp_subst_common::eval_const_rat;
use super::log_power_parse::reduce_log_power;

fn make_step(
    rule: &str,
    before: Expr,
    after: Expr,
    obligation: Obligation,
    args: Vec<Expr>,
    kind: StepKind,
) -> Step {
    Step {
        rule: RuleId::new(rule),
        before,
        after,
        obligation,
        confidence: Confidence::Proved,
        args,
        kind,
        detail: None,
        substeps: Vec::new(),
    }
}

fn has_log_or_var_pow(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Log | FuncKind::Log10, args) => {
            args.iter().any(|a| a.free_symbols().contains(var))
        }
        Expr::Pow(b, e) => {
            (b.free_symbols().contains(var) && e.free_symbols().contains(var))
                || has_log_or_var_pow(b, var)
                || has_log_or_var_pow(e, var)
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().any(|x| has_log_or_var_pow(x, var))
        }
        Expr::Rel(_, a, b) => has_log_or_var_pow(a, var) || has_log_or_var_pow(b, var),
        _ => false,
    }
}

fn collect_domain_guards(expr: &Expr, var: &SymbolId, out: &mut Vec<Constraint>) {
    let mut push = |c: Constraint| {
        if !out.contains(&c) {
            out.push(c);
        }
    };
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            if args[0].free_symbols().contains(var) {
                push(Constraint::positive(args[0].clone()));
            }
            if args[1].free_symbols().contains(var) {
                push(Constraint::positive(args[1].clone()));
                push(Constraint::non_zero(Expr::add(vec![
                    args[1].clone(),
                    Expr::int(-1),
                ])));
            }
            args.iter().for_each(|a| collect_domain_guards(a, var, out));
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            if args[0].free_symbols().contains(var) {
                push(Constraint::positive(args[0].clone()));
            }
            collect_domain_guards(&args[0], var, out);
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if args[0].free_symbols().contains(var) {
                push(Constraint::non_negative(args[0].clone()));
            }
            collect_domain_guards(&args[0], var, out);
        }
        Expr::Pow(b, e) => {
            if b.free_symbols().contains(var) {
                if e.free_symbols().contains(var) {
                    push(Constraint::positive(b.as_ref().clone()));
                } else if eval_const_rat(e).is_some_and(|r| r.is_negative() || r.is_zero()) {
                    push(Constraint::non_zero(b.as_ref().clone()));
                }
            }
            collect_domain_guards(b, var, out);
            collect_domain_guards(e, var, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_domain_guards(x, var, out));
        }
        Expr::Rel(_, a, b) => {
            collect_domain_guards(a, var, out);
            collect_domain_guards(b, var, out);
        }
        _ => {}
    }
}

fn build_verified_solution(
    input: &Expr,
    var: SymbolId,
    reduced: Expr,
    domain: Domain,
    kept: Vec<Root>,
    discarded: Vec<Expr>,
) -> Option<(Solution, Report)> {
    let (answer, final_ob) = if kept.is_empty() {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        (
            Answer::RootSet {
                roots: kept,
                completeness: Completeness::Complete,
            },
            Obligation::DomainFilter {
                discarded: discarded.clone(),
            },
        )
    };
    let steps = vec![
        make_step(
            "log_eq_exponentiate",
            input.clone(),
            reduced.clone(),
            Obligation::ApplyInjective {
                kind: InjectiveKind::LogSameBase,
            },
            Vec::new(),
            StepKind::Transform,
        ),
        make_step(
            "kernel_filter_domain_roots",
            reduced.clone(),
            reduced,
            final_ob,
            discarded,
            StepKind::Conclusion,
        ),
    ];
    let sol = Solution {
        problem: input.clone(),
        method: MethodId::LogarithmicEqStandard,
        steps,
        answer,
        domain,
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 0,
        target_vars: vec![var],
    };
    let rep = verify(&sol);
    rep.passed().then_some((sol, rep))
}

/// Fallback solver for power-log and variable-base/polynomial log substitutions.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex() {
        return Ok(None);
    }
    let syms = input.free_symbols();
    if syms.len() != 1 {
        return Ok(None);
    }
    let Some(var) = syms.into_iter().next() else {
        return Ok(None);
    };
    if let Some(t) = opts.target_var()
        && *t != var
    {
        return Ok(None);
    }
    if !has_log_or_var_pow(input, &var) {
        return Ok(None);
    }
    let Some(red) = reduce_log_power(input, &var) else {
        return Ok(None);
    };
    let mut guards = Vec::new();
    collect_domain_guards(input, &var, &mut guards);
    let mut domain = Domain::real();
    domain.constraints.extend(guards);
    let (mut kept, mut discarded) = (Vec::new(), Vec::new());
    for expr in red.roots {
        let valid = match crate::verify::constant_expr_surd(&expr) {
            Some(pt) => crate::verify::violated_constraint(&domain, input, &var, &pt).is_none(),
            None => true,
        };
        if valid {
            if !kept.iter().any(|r: &Root| r.expr == expr) {
                kept.push(Root {
                    expr,
                    multiplicity: 1,
                });
            }
        } else if !discarded.contains(&expr) {
            discarded.push(expr);
        }
    }
    Ok(build_verified_solution(
        input,
        var,
        red.reduced,
        domain,
        kept,
        discarded,
    ))
}
