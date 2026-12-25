//! Triangular formula-evaluation systems (e.g. `{C = 2*pi*r, r = 5}`,
//! `{A = (l^2/4)*sqrt(3), l = 4}`, `{S = 180°*(N - 2), N = 6}`,
//! `{e = v*t, t = 15, v = 9}`, `{A = pi*r^2, r = 5, pi = 22/7}`).
//!
//! When `n - 1` equations assign explicit constants (or override a formula letter
//! like `e` or `\pi`) and the remaining equation is linear in the one remaining
//! unknown, substitutes the bindings and solves exactly, verified independently
//! by `verify::formula_sys_verify`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, CalcKind, CalcLine, Completeness, Confidence, Domain, Expr, MathConst, MethodId,
    Obligation, Opts, RelOp, Report, RuleId, Solution, Step, StepDetail, StepKind, SymbolId,
    Unsupported, VerifyFailure,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::verify::verify;

use super::eval_point::{eval_closed_real, substitute_many};
use super::poly_extract::rat_expr;

/// True when `input` is a triangular formula-evaluation `Expr::System` that
/// contains transcendental/surd constants or formula-assigned `e`/`pi`.
pub(crate) fn is_formula_system(input: &Expr, opts: &Opts) -> bool {
    if opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
        || opts.system_vars().is_some()
    {
        return false;
    }
    let Expr::System(eqs) = input else {
        return false;
    };
    if !(2..=5).contains(&eqs.len()) || !eqs.iter().all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return false;
    }
    let has_special_const = has_formula_const(input);
    if !has_special_const {
        return false;
    }
    extract_plan(eqs).is_some()
}

/// Solves a triangular formula-evaluation system and verifies via independent TCB.
pub(crate) fn solve_formula_system(
    input: &Expr,
    _opts: &Opts,
) -> Result<(Solution, Report), Unsupported> {
    let Expr::System(eqs) = input else {
        return Err(Unsupported::OutOfScope("invalid_formula_system"));
    };
    let Some(plan) = extract_plan(eqs) else {
        return Err(Unsupported::OutOfScope("not_formula_system"));
    };
    let substituted = substitute_many(&plan.main_eq, &plan.known);
    let raw_target = isolate_linear_const(&substituted, &plan.target)
        .ok_or(Unsupported::OutOfScope("formula_not_linear_in_target"))?;
    let evaluated = eval_closed_real(&raw_target, 0)?;
    let target_val = canon(&evaluated)?;
    let mut tuple = plan.known.clone();
    tuple.insert(plan.target.clone(), target_val.clone());
    let vars: Vec<SymbolId> = tuple.keys().cloned().collect();
    let step = build_formula_step(input, &plan.target, raw_target, target_val);
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::SystemNonlinear,
        target_vars: vars.clone(),
        steps: vec![step],
        answer: Answer::SolutionTuples {
            vars,
            tuples: vec![tuple],
            completeness: Completeness::Complete,
        },
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 1,
    };
    let report = verify(&solution);
    if !report.passed() {
        let failure = report
            .step_reports
            .iter()
            .find_map(|sr| sr.failure.clone())
            .or_else(|| report.cross_step_failures.first().cloned())
            .unwrap_or(VerifyFailure::NonlinearTupleMismatch);
        return Err(Unsupported::VerificationFailed {
            rule: RuleId::new("sys_nonlinear_subst"),
            failure,
        });
    }
    Ok((solution, report))
}

fn build_formula_step(input: &Expr, target: &SymbolId, raw_target: Expr, target_val: Expr) -> Step {
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(target.clone()), target_val.clone());
    let chain = if raw_target == target_val
        || crate::display_ast::expr_to_display(&raw_target)
            == crate::display_ast::expr_to_display(&target_val)
    {
        vec![target_val]
    } else {
        vec![raw_target, target_val]
    };
    Step {
        rule: RuleId::new("sys_nonlinear_subst"),
        before: input.clone(),
        after,
        kind: StepKind::Conclusion,
        obligation: Obligation::NonlinearSystemProof,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail: Some(StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::Symbol(target.clone())),
            var: None,
            formula: None,
            chain,
            confidence: Confidence::Proved,
        }])),
        substeps: Vec::new(),
    }
}

struct FormulaPlan {
    known: BTreeMap<SymbolId, Expr>,
    main_eq: Expr,
    target: SymbolId,
}

fn extract_plan(eqs: &[Expr]) -> Option<FormulaPlan> {
    let rebind_e = eqs
        .iter()
        .any(|e| is_const_as_lhs_or_assigned(e, MathConst::E));
    let rebind_pi = eqs
        .iter()
        .any(|e| is_const_assigned_value(e, MathConst::Pi));
    let norm_eqs: Vec<Expr> = eqs
        .iter()
        .map(|e| rewrite_formula_consts(e, rebind_e, rebind_pi))
        .collect();
    let mut known = BTreeMap::new();
    let mut main_indices = Vec::new();
    for (idx, eq) in norm_eqs.iter().enumerate() {
        if let Some((sym, val)) = parse_const_assignment(eq) {
            if known.insert(sym, val).is_some() {
                return None;
            }
        } else {
            main_indices.push(idx);
        }
    }
    if main_indices.len() != 1 || known.is_empty() {
        return None;
    }
    let main_eq = norm_eqs[main_indices[0]].clone();
    let all_syms: BTreeSet<SymbolId> = norm_eqs.iter().flat_map(Expr::free_symbols).collect();
    let remaining: Vec<SymbolId> = all_syms
        .into_iter()
        .filter(|s| !known.contains_key(s))
        .collect();
    if remaining.len() != 1 {
        return None;
    }
    let target = remaining.into_iter().next()?;
    let substituted = substitute_many(&main_eq, &known);
    isolate_linear_const(&substituted, &target)?;
    Some(FormulaPlan {
        known,
        main_eq,
        target,
    })
}

fn has_formula_const(expr: &Expr) -> bool {
    match expr {
        Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Func(crate::ast::FuncKind::Sqrt | crate::ast::FuncKind::Root, _) => true,
        _ => expr.any_child(has_formula_const),
    }
}

fn is_const_as_lhs_or_assigned(eq: &Expr, c: MathConst) -> bool {
    matches!(eq, Expr::Rel(RelOp::Eq, l, r) if **l == Expr::Const(c) || **r == Expr::Const(c))
}

fn is_const_assigned_value(eq: &Expr, c: MathConst) -> bool {
    matches!(
        eq,
        Expr::Rel(RelOp::Eq, l, r)
            if (**l == Expr::Const(c) && r.free_symbols().is_empty())
                || (**r == Expr::Const(c) && l.free_symbols().is_empty())
    )
}

fn rewrite_formula_consts(expr: &Expr, rebind_e: bool, rebind_pi: bool) -> Expr {
    match expr {
        Expr::Const(MathConst::E) if rebind_e => Expr::sym("e"),
        Expr::Const(MathConst::Pi) if rebind_pi => Expr::sym("pi"),
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| rewrite_formula_consts(x, rebind_e, rebind_pi))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| rewrite_formula_consts(x, rebind_e, rebind_pi))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            rewrite_formula_consts(b, rebind_e, rebind_pi),
            rewrite_formula_consts(e, rebind_e, rebind_pi),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter()
                .map(|a| rewrite_formula_consts(a, rebind_e, rebind_pi))
                .collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            rewrite_formula_consts(l, rebind_e, rebind_pi),
            rewrite_formula_consts(r, rebind_e, rebind_pi),
        ),
        other => other.clone(),
    }
}

fn parse_const_assignment(eq: &Expr) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Expr::Symbol(s) = l.as_ref()
        && r.free_symbols().is_empty()
    {
        return Some((s.clone(), r.as_ref().clone()));
    }
    if let Expr::Symbol(s) = r.as_ref()
        && l.free_symbols().is_empty()
    {
        return Some((s.clone(), l.as_ref().clone()));
    }
    None
}

/// Solves `c * var + rest = 0` for `var = -rest / c` where `c` is a nonzero rational
/// (or closed real constant) and `rest` is free of `var`.
pub(crate) fn isolate_linear_const(eq: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let mut coeff_terms = Vec::new();
    let mut const_terms = Vec::new();
    collect_linear(l, var, 1, &mut coeff_terms, &mut const_terms)?;
    collect_linear(r, var, -1, &mut coeff_terms, &mut const_terms)?;
    if coeff_terms.is_empty() {
        return None;
    }
    let coeff = canon(&if coeff_terms.len() == 1 {
        coeff_terms.remove(0)
    } else {
        Expr::add(coeff_terms)
    })
    .ok()?;
    if coeff == Expr::int(0) {
        return None;
    }
    let rest = if const_terms.is_empty() {
        Expr::int(0)
    } else if const_terms.len() == 1 {
        const_terms.remove(0)
    } else {
        Expr::add(const_terms)
    };
    let num = Expr::mul(vec![Expr::int(-1), rest]);
    if let Some(cr) = crate::canon::eval::as_rat(&coeff) {
        if cr.is_zero() {
            return None;
        }
        let inv = Rat::one().checked_div(&cr).ok()?;
        return Some(Expr::mul(vec![rat_expr(&inv), num]));
    }
    Some(Expr::mul(vec![num, Expr::pow(coeff, Expr::int(-1))]))
}

fn collect_linear(
    expr: &Expr,
    var: &SymbolId,
    sign: i64,
    coeff_terms: &mut Vec<Expr>,
    const_terms: &mut Vec<Expr>,
) -> Option<()> {
    let signed = |e: Expr| {
        if sign == 1 {
            e
        } else {
            Expr::mul(vec![Expr::int(-1), e])
        }
    };
    if !expr.free_symbols().contains(var) {
        const_terms.push(signed(expr.clone()));
        return Some(());
    }
    match expr {
        Expr::Symbol(s) if s == var => {
            coeff_terms.push(Expr::int(sign));
            Some(())
        }
        Expr::Add(xs) => {
            for x in xs {
                collect_linear(x, var, sign, coeff_terms, const_terms)?;
            }
            Some(())
        }
        Expr::Mul(xs) => {
            let mut has_var = false;
            let mut others = Vec::new();
            for x in xs {
                if matches!(x, Expr::Symbol(s) if s == var) {
                    if has_var {
                        return None;
                    }
                    has_var = true;
                } else if !x.free_symbols().contains(var) {
                    others.push(x.clone());
                } else {
                    return None;
                }
            }
            if !has_var {
                return None;
            }
            let c = match others.len() {
                0 => Expr::int(1),
                1 => others.remove(0),
                _ => Expr::mul(others),
            };
            coeff_terms.push(signed(c));
            Some(())
        }
        _ => None,
    }
}
