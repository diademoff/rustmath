//! Wave T5-A4 Parametric Systems, Derivatives, Set-Logic & Parametric
//! Optimization solver (`v4.3.0`).
#![forbid(unsafe_code)]

#[path = "param_v43_sys_deriv_cad.rs"]
mod cad;
#[path = "param_v43_sys_deriv_deriv.rs"]
mod deriv;
#[path = "param_v43_sys_deriv_deriv_ext.rs"]
mod deriv_ext;
#[path = "param_v43_sys_deriv_deriv_tan.rs"]
mod deriv_tan;
#[path = "param_v43_sys_deriv_iff.rs"]
mod iff;
#[path = "param_v43_sys_deriv_iff2d.rs"]
mod iff2d;
#[path = "param_v43_sys_deriv_lattice.rs"]
mod lattice;
#[path = "param_v43_sys_deriv_num.rs"]
mod num;
#[path = "param_v43_sys_deriv_opt.rs"]
mod opt;
#[path = "param_v43_sys_deriv_opt_ext.rs"]
mod opt_ext;
#[path = "param_v43_sys_deriv_opt_schur.rs"]
mod opt_schur;
#[path = "param_v43_sys_deriv_parse.rs"]
mod parse;
#[path = "param_v43_sys_deriv_pred.rs"]
mod pred;
#[cfg(test)]
#[path = "real_set_tests.rs"]
mod real_set_tests;
#[path = "param_v43_sys_deriv_roots.rs"]
mod roots;
#[path = "param_v43_sys_deriv_set.rs"]
mod set;
#[path = "param_v43_sys_deriv_set_range.rs"]
mod set_range;
#[path = "param_v43_sys_deriv_setop.rs"]
mod setop;
#[path = "param_v43_sys_deriv_subst.rs"]
mod subst;
#[path = "param_v43_sys_deriv_sys2d.rs"]
mod sys2d;
#[path = "param_v43_sys_deriv_sys2d_elim.rs"]
mod sys2d_elim;
#[path = "param_v43_sys_deriv_sys2d_ext.rs"]
mod sys2d_ext;
#[path = "param_v43_sys_deriv_sys2d_lp.rs"]
mod sys2d_lp;
#[path = "param_v43_sys_deriv_sys2d_sym.rs"]
mod sys2d_sym;

use crate::ast::{
    Answer, Confidence, Domain, Expr, Interval, MethodId, Obligation, Opts, Report, RuleId,
    Solution, Step, SymbolId, Unsupported,
};
use crate::verify::verify;

/// Attempts to solve a parametric derivative, set-logic, `iff_rel`, 2D/3D
/// parametric system, or parametric optimization query.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.method().is_some()
        || opts.analysis_mode().is_some()
        || opts.allow_complex()
    {
        return Ok(None);
    }
    let opt_target = opts.target_var();
    if let Some(res) = deriv::try_solve(input, opt_target)? {
        return Ok(Some(res));
    }
    if let Some(res) = iff::try_solve(input, opt_target)? {
        return Ok(Some(res));
    }
    if let Some(res) = opt::try_solve(input, opt_target)? {
        return Ok(Some(res));
    }
    if let Some(res) = sys2d::try_solve(input, opt_target)? {
        return Ok(Some(res));
    }
    set::try_solve(input, opt_target)
}

/// Builds and independently verifies a parameter-set `Solution` for `param`.
pub(super) fn finalize_param_set(
    input: &Expr,
    param: &SymbolId,
    intervals: Vec<Interval>,
) -> Option<(Solution, Report)> {
    super::param_cells::finish(input, param, intervals, "param_v43_sys_deriv_solve")
}

/// Builds and independently verifies an `Answer::Expr` solution.
pub(super) fn finalize_expr_ans(
    input: &Expr,
    claimed: Expr,
    args: Vec<Expr>,
) -> Option<(Solution, Report)> {
    let mut domain = Domain::real();
    super::eval_where_v43::collect_intrinsic_domain(input, &mut domain);
    super::eval_where_v43::collect_intrinsic_domain(&claimed, &mut domain);
    let step = Step::transform(
        RuleId::new("param_v43_sys_deriv_expr"),
        input.clone(),
        claimed.clone(),
        Obligation::ExprIdentity,
        Confidence::Proved,
        args,
    );
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::InequalityParametric,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(claimed),
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}
