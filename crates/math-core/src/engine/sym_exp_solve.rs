//! Symbolic-exponent and fractional-exponent algebraic expression solver.
//!
//! Handles like-term collection (`4a^x + 5a^x`), monomial/polynomial products
//! and quotients (`(a^m b^n)(-a b)`, `(x^{2n} - y^{2n})/(x^n + y^n)`),
//! monomial powers (`(a^2 b^5 c)^m`), fractional-exponent monomials, and
//! difference-of-squares factoring (`a^{2n} - b^{2n}`).

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Constraint, Domain, Expr, MathConst, MethodId,
    Obligation, Opts, Report, RuleId, Solution, Step, StepDetail, StepKind, Unsupported,
};
use crate::num::Int;
use crate::poly::sym_exp::{SymExpPoly, const_rat_eval};
use crate::verify::verify;

/// True when `input` is a non-relation symbolic-exponent / fractional-exponent
/// (or `e`-monomial) expression eligible for `SymExpPoly` simplification/factoring.
pub(crate) fn is_sym_exp_expr(input: &Expr, opts: &Opts) -> bool {
    if opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.allow_complex()
        || matches!(
            input,
            Expr::Rel(..)
                | Expr::System(_)
                | Expr::Deriv { .. }
                | Expr::Limit { .. }
                | Expr::Integral { .. }
                | Expr::Sum { .. }
                | Expr::Matrix(_)
                | Expr::Det(_)
                | Expr::Func(..)
                | Expr::FuncCall { .. }
        )
        || input.free_symbols().is_empty()
    {
        return false;
    }
    if let Some(m) = opts.method()
        && !matches!(
            m,
            MethodId::PolyStandard | MethodId::PolyFactoring | MethodId::PowersLogsStandard
        )
    {
        return false;
    }
    has_symbolic_or_neg_frac_exp(input) || (has_const_e(input) && !contains_func_or_calc(input))
}

/// Simplifies or factors a symbolic-exponent algebraic expression with full domain guards.
pub(crate) fn solve_sym_exp(input: &Expr, opts: &Opts) -> Result<(Solution, Report), Unsupported> {
    let Some(poly) = SymExpPoly::from_expr(input)? else {
        return Err(Unsupported::OutOfScope("sym_exp_not_applicable"));
    };
    let (answer_expr, rule, method) = choose_sym_exp_target(&poly, opts)?;
    let domain = build_sym_exp_domain(input, &answer_expr, &poly);
    let step = build_sym_exp_step(input, &answer_expr, rule);
    let solution = Solution {
        problem: input.clone(),
        method,
        target_vars: input.free_symbols().into_iter().collect(),
        steps: vec![step],
        answer: Answer::Expr(answer_expr),
        domain,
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
            .unwrap_or(crate::ast::VerifyFailure::NonZeroResidual);
        return Err(Unsupported::VerificationFailed {
            rule: RuleId::new(rule),
            failure,
        });
    }
    Ok((solution, report))
}

fn choose_sym_exp_target(
    poly: &SymExpPoly,
    opts: &Opts,
) -> Result<(Expr, &'static str, MethodId), Unsupported> {
    if opts.method() == Some(MethodId::PolyFactoring) {
        if let Some((f1, f2)) = poly.factor_diff_squares()? {
            return Ok((
                Expr::mul(vec![f1.to_expr(), f2.to_expr()]),
                "poly_factor_diff_squares",
                MethodId::PolyFactoring,
            ));
        }
        return Ok((
            poly.to_expr(),
            "powers_logs_simplify",
            MethodId::PolyFactoring,
        ));
    }
    Ok((
        poly.to_expr(),
        "powers_logs_simplify",
        MethodId::PowersLogsStandard,
    ))
}

fn build_sym_exp_domain(input: &Expr, answer: &Expr, poly: &SymExpPoly) -> Domain {
    let mut domain = Domain::real();
    collect_expr_guards(input, &mut domain);
    collect_expr_guards(answer, &mut domain);
    for atom in poly.symbolic_exp_bases() {
        let base_expr = atom.to_expr();
        if !base_expr.free_symbols().is_empty() {
            domain.insert(Constraint::Positive(base_expr));
        }
    }
    domain
}

fn build_sym_exp_step(input: &Expr, answer: &Expr, rule: &str) -> Step {
    let calc = (input != answer).then(|| {
        StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: None,
            var: None,
            formula: None,
            chain: vec![input.clone(), answer.clone()],
            confidence: Confidence::Proved,
        }])
    });
    Step {
        rule: RuleId::new(rule),
        before: input.clone(),
        after: answer.clone(),
        kind: StepKind::Conclusion,
        obligation: Obligation::ExprIdentity,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail: calc,
        substeps: Vec::new(),
    }
}

fn collect_expr_guards(expr: &Expr, domain: &mut Domain) {
    match expr {
        Expr::Pow(base, exp) => {
            if !base.free_symbols().is_empty() {
                if let Some(r) = const_rat_eval(exp, 0) {
                    if r.is_negative() || r.is_zero() {
                        domain.insert(Constraint::NonZero(base.as_ref().clone()));
                    }
                    if r.denom()
                        .checked_rem_euclid(&Int::from_i64(2))
                        .is_ok_and(|rem| rem.is_zero())
                    {
                        domain.insert(Constraint::NonNegative(base.as_ref().clone()));
                    }
                } else {
                    domain.insert(Constraint::Positive(base.as_ref().clone()));
                }
            }
            collect_expr_guards(base, domain);
            collect_expr_guards(exp, domain);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for x in xs {
                collect_expr_guards(x, domain);
            }
        }
        _ => {}
    }
}

fn has_symbolic_or_neg_frac_exp(expr: &Expr) -> bool {
    match expr {
        Expr::Pow(b, e) => {
            !e.free_symbols().is_empty()
                || const_rat_eval(e, 0).is_some_and(|r| !r.is_integer() && r.is_negative())
                || has_symbolic_or_neg_frac_exp(b)
                || has_symbolic_or_neg_frac_exp(e)
        }
        Expr::Func(..) | Expr::FuncCall { .. } => false,
        _ => expr.any_child(has_symbolic_or_neg_frac_exp),
    }
}

fn has_const_e(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::E)) || expr.any_child(has_const_e)
}

fn contains_func_or_calc(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Func(..)
            | Expr::FuncCall { .. }
            | Expr::Deriv { .. }
            | Expr::Limit { .. }
            | Expr::Integral { .. }
            | Expr::Sum { .. }
            | Expr::Matrix(_)
            | Expr::Det(_)
    ) || expr.any_child(contains_func_or_calc)
}
