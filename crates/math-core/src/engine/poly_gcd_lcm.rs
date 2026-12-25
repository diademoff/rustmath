//! Multivariate polynomial and monomial GCD / LCM solver over `Z[x_1, ..., x_n]`.
//!
//! Computes exact polynomial GCD/LCM via [`crate::poly::mgcd`], builds verified
//! cofactor/factorization `StepDetail::Calculations`, and certifies the result
//! via [`crate::verify::verify`] (`Obligation::NumberTheoryCheck`).

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Domain, Expr, FuncKind, MethodId, Obligation, Opts,
    Report, RuleId, Solution, Step, StepDetail, StepKind, Unsupported,
};
use crate::canon::canon;
use crate::poly::{MultiPoly, mfactor, mgcd};
use crate::verify::verify;

/// True when `input` is a symbolic `gcd(...)` or `lcm(...)` call eligible for
/// polynomial GCD/LCM evaluation.
pub(crate) fn is_poly_gcd_lcm(input: &Expr, opts: &Opts) -> bool {
    if opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts
            .method()
            .is_some_and(|m| m != MethodId::PolyStandard && m != MethodId::ArithmeticStandard)
    {
        return false;
    }
    matches!(input, Expr::Func(FuncKind::Gcd | FuncKind::Lcm, args) if args.len() >= 2)
        && !input.free_symbols().is_empty()
}

/// Solves a symbolic polynomial or monomial `gcd(...)` / `lcm(...)` expression.
pub(crate) fn solve_poly_gcd_lcm(
    input: &Expr,
    _opts: &Opts,
) -> Result<(Solution, Report), Unsupported> {
    let (is_gcd, args) = match input {
        Expr::Func(FuncKind::Gcd, args) if args.len() >= 2 => (true, args.as_slice()),
        Expr::Func(FuncKind::Lcm, args) if args.len() >= 2 => (false, args.as_slice()),
        _ => return Err(Unsupported::OutOfScope("number_theory_requires_integers")),
    };
    let polys = parse_int_polys(args)?;
    let result_poly = if is_gcd {
        mgcd::poly_gcd_many(&polys)?
    } else {
        mgcd::poly_lcm_many(&polys)?
    };
    let answer_expr = format_poly_result(&result_poly)?;
    let calcs = build_calculations(is_gcd, args, &polys, &result_poly, &answer_expr);
    let rule = if is_gcd {
        "poly_gcd_eval"
    } else {
        "poly_lcm_eval"
    };
    let step = Step {
        rule: RuleId::new(rule),
        before: input.clone(),
        after: answer_expr.clone(),
        kind: StepKind::Conclusion,
        obligation: Obligation::NumberTheoryCheck,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail: (!calcs.is_empty()).then_some(StepDetail::Calculations(calcs)),
        substeps: Vec::new(),
    };
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::PolyStandard,
        target_vars: input.free_symbols().into_iter().collect(),
        steps: vec![step],
        answer: Answer::Expr(answer_expr),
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
            .unwrap_or(crate::ast::VerifyFailure::NumberTheoryMismatch);
        return Err(Unsupported::VerificationFailed {
            rule: RuleId::new(rule),
            failure,
        });
    }
    Ok((solution, report))
}

fn parse_int_polys(args: &[Expr]) -> Result<Vec<MultiPoly>, Unsupported> {
    let mut polys = Vec::with_capacity(args.len());
    for arg in args {
        let Some(poly) = MultiPoly::from_expr(arg)? else {
            return Err(Unsupported::OutOfScope("poly_gcd_requires_polynomials"));
        };
        if poly.is_zero() || !mgcd::is_integral_poly(&poly) {
            return Err(Unsupported::OutOfScope("poly_gcd_requires_integers"));
        }
        polys.push(poly);
    }
    Ok(polys)
}

fn format_poly_result(poly: &MultiPoly) -> Result<Expr, Unsupported> {
    if poly.terms().len() > 1
        && let Ok(Some(factored)) = mfactor::factor_multipoly(poly)
    {
        let candidate = factored.to_expr();
        if let Ok(Some(roundtrip)) = MultiPoly::from_expr(&candidate)
            && roundtrip == *poly
        {
            return Ok(candidate);
        }
    }
    canon(&poly.to_expr())
}

fn build_calculations(
    is_gcd: bool,
    args: &[Expr],
    polys: &[MultiPoly],
    result_poly: &MultiPoly,
    answer_expr: &Expr,
) -> Vec<CalcLine> {
    let mut lines = Vec::new();
    for (arg, poly) in args.iter().zip(polys.iter()) {
        if is_gcd {
            if let Ok(Some(q)) = poly.exact_div_by(result_poly) {
                let q_expr = format_poly_result(&q).unwrap_or_else(|_| q.to_expr());
                let prod = if q == MultiPoly::one() {
                    answer_expr.clone()
                } else if *result_poly == MultiPoly::one() {
                    q_expr
                } else {
                    Expr::mul(vec![answer_expr.clone(), q_expr])
                };
                if arg != &prod && !same_display(arg, &prod) {
                    lines.push(expr_line(vec![arg.clone(), prod]));
                }
            }
        } else if let Ok(Some(c)) = result_poly.exact_div_by(poly) {
            let c_expr = format_poly_result(&c).unwrap_or_else(|_| c.to_expr());
            let prod = if c == MultiPoly::one() {
                arg.clone()
            } else {
                Expr::mul(vec![arg.clone(), c_expr])
            };
            if answer_expr != &prod && !same_display(answer_expr, &prod) {
                lines.push(expr_line(vec![answer_expr.clone(), prod]));
            }
        }
    }
    lines
}

fn same_display(left: &Expr, right: &Expr) -> bool {
    crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}

fn expr_line(chain: Vec<Expr>) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}
