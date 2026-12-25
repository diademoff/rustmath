//! Exact real number comparison solver for `compare(lhs, rhs)`.
//!
//! Produces textbook-grade comparison steps (evaluating exact values or lifting
//! roots to a common integer power) and verifies every step independently via
//! `verify::compare_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, Confidence, Domain, Expr, MethodId, Obligation, Opts, RelOp, Report, RuleId, Solution,
    Step, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::verify::verify;

/// True when `input` is a two-argument `compare(lhs, rhs)` call.
pub(crate) fn is_compare(input: &Expr) -> bool {
    matches!(
        input,
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if matches!(name.as_str(), "compare" | "compare_real") && args.len() == 2
    )
}

/// Solves `compare(lhs, rhs)` and independently verifies the ordering proof.
pub(crate) fn solve_compare(input: &Expr, _opts: &Opts) -> Result<(Solution, Report), Unsupported> {
    let Expr::FuncCall { args, .. } = input else {
        return Err(Unsupported::OutOfScope("invalid_compare"));
    };
    let [lhs, rhs] = args.as_slice() else {
        return Err(Unsupported::OutOfScope("invalid_compare"));
    };
    if !lhs.free_symbols().is_empty() || !rhs.free_symbols().is_empty() {
        return Err(Unsupported::OutOfScope("symbolic_compare_not_supported"));
    }
    let lhs_c = canon(lhs)?;
    let rhs_c = canon(rhs)?;
    let ord = crate::verify::compare_verify::prove_real_ordering(lhs, rhs, 0)
        .or_else(|| crate::verify::compare_verify::prove_real_ordering(&lhs_c, &rhs_c, 0))
        .ok_or(Unsupported::OutOfScope("compare_ordering_undecided"))?;
    let op = match ord {
        Ordering::Less => RelOp::Lt,
        Ordering::Equal => RelOp::Eq,
        Ordering::Greater => RelOp::Gt,
    };
    let final_rel = Expr::rel(op, lhs.clone(), rhs.clone());
    let steps = build_compare_steps(input, &lhs_c, &rhs_c, &final_rel);
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::ArithmeticStandard,
        target_vars: Vec::new(),
        steps,
        answer: Answer::Expr(final_rel),
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    if !report.passed() {
        return Err(Unsupported::OutOfScope("compare_verification_failed"));
    }
    Ok((solution, report))
}

fn build_compare_steps(input: &Expr, lhs_c: &Expr, rhs_c: &Expr, final_rel: &Expr) -> Vec<Step> {
    let mut steps = Vec::new();
    let mut cur = input.clone();
    let reduced_call = Expr::func_call(
        SymbolId::new("compare_real"),
        0,
        vec![lhs_c.clone(), rhs_c.clone()],
    );
    if reduced_call != cur
        && !crate::verify::is_no_op(&cur, &reduced_call)
        && crate::display_ast::expr_to_display(&cur)
            != crate::display_ast::expr_to_display(&reduced_call)
    {
        steps.push(Step::transform(
            RuleId::new("arith_simplify_radicals"),
            cur,
            reduced_call.clone(),
            Obligation::ExprIdentity,
            Confidence::Proved,
            Vec::new(),
        ));
        cur = reduced_call;
    }
    steps.push(Step::transform(
        RuleId::new("kernel_eval_exact_arith"),
        cur,
        final_rel.clone(),
        Obligation::ExprIdentity,
        Confidence::Proved,
        Vec::new(),
    ));
    steps
}
