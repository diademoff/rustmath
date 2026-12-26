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
    Answer, BaseSet, Completeness, Confidence, Domain, Endpoint, Expr, Interval, MethodId,
    Obligation, Opts, Report, Root, RuleId, Solution, Step, SymbolId, Unsupported,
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
    let (answer, obligation) = build_param_answer(param, intervals);
    let target_vars = if input.free_symbols().contains(param) {
        vec![param.clone()]
    } else {
        Vec::new()
    };
    let step = Step::conclusion(
        RuleId::new("param_v43_sys_deriv_solve"),
        input.clone(),
        input.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::InequalityParametric,
        target_vars,
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn build_param_answer(param: &SymbolId, intervals: Vec<Interval>) -> (Answer, Obligation) {
    if intervals.is_empty() {
        return (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        );
    }
    if intervals.iter().all(is_point_interval) {
        let roots = intervals
            .into_iter()
            .filter_map(|iv| match iv.lower().endpoint() {
                Endpoint::Finite(e) => Some(Root {
                    expr: e.clone(),
                    multiplicity: 1,
                }),
                _ => None,
            })
            .collect();
        return (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::DomainFilter {
                discarded: Vec::new(),
            },
        );
    }
    (
        Answer::IntervalSet {
            var: param.clone(),
            intervals,
        },
        Obligation::IntervalSignProof,
    )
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

fn is_point_interval(iv: &Interval) -> bool {
    iv.lower().is_inclusive()
        && iv.upper().is_inclusive()
        && matches!(
            (iv.lower().endpoint(), iv.upper().endpoint()),
            (Endpoint::Finite(l), Endpoint::Finite(r)) if l == r
        )
}
