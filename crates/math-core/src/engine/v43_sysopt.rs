//! Track T6-C (`v43_sysopt`) solver entrypoint:
//! - Family C0: polynomial divisibility remainder (`divides`)
//! - Family C1: non-parametric optimization (`opt_*`, `min2`/`max2`, `eval_where(max*(...))`)
//! - Family C2: non-parametric Vieta, log/exp, radical/abs, algebraic, and derivative systems
//! - Family C3: `angle_vec`, `sum_cond`, `prod_cond`, trig `set_builder`, and `eval_where`
#![forbid(unsafe_code)]

#[path = "v43_sysopt_algsys.rs"]
mod algsys;
#[path = "v43_sysopt_algsys_ext.rs"]
mod algsys_ext;
#[path = "v43_sysopt_algsys_seq.rs"]
mod algsys_seq;
#[path = "v43_sysopt_algsys_vieta.rs"]
mod algsys_vieta;
#[path = "v43_sysopt_build.rs"]
mod build;
#[path = "v43_sysopt_common.rs"]
mod common;
#[path = "v43_sysopt_common_iv.rs"]
mod common_iv;
#[path = "v43_sysopt_deriv.rs"]
mod deriv;
#[path = "v43_sysopt_deriv_ext.rs"]
mod deriv_ext;
#[path = "v43_sysopt_divides.rs"]
mod divides;
#[path = "v43_sysopt_logexp.rs"]
mod logexp;
#[path = "v43_sysopt_logexp_comp.rs"]
mod logexp_comp;
#[path = "v43_sysopt_logexp_comp2.rs"]
mod logexp_comp2;
#[path = "v43_sysopt_logexp_exp.rs"]
mod logexp_exp;
#[path = "v43_sysopt_logexp_ext.rs"]
mod logexp_ext;
#[path = "v43_sysopt_logexp_misc.rs"]
mod logexp_misc;
#[path = "v43_sysopt_logexp_poly.rs"]
mod logexp_poly;
#[path = "v43_sysopt_logexp_seq.rs"]
mod logexp_seq;
#[path = "v43_sysopt_logexp_sqb.rs"]
mod logexp_sqb;
#[path = "v43_sysopt_logexp_sqz.rs"]
mod logexp_sqz;
#[path = "v43_sysopt_logexp_vbase.rs"]
mod logexp_vbase;
#[path = "v43_sysopt_opt.rs"]
mod opt;
#[path = "v43_sysopt_opt_bound.rs"]
mod opt_bound;
#[path = "v43_sysopt_opt_cs.rs"]
mod opt_cs;
#[path = "v43_sysopt_opt_ext.rs"]
mod opt_ext;
#[path = "v43_sysopt_opt_poly.rs"]
mod opt_poly;
#[path = "v43_sysopt_opt_univar.rs"]
mod opt_univar;
#[path = "v43_sysopt_opt_vieta.rs"]
mod opt_vieta;
#[path = "v43_sysopt_radabs.rs"]
mod radabs;
#[path = "v43_sysopt_radabs_3sqrt.rs"]
mod radabs_3sqrt;
#[path = "v43_sysopt_radabs_abs.rs"]
mod radabs_abs;
#[path = "v43_sysopt_radabs_abs2.rs"]
mod radabs_abs2;
#[path = "v43_sysopt_radabs_dom.rs"]
mod radabs_dom;
#[path = "v43_sysopt_radabs_geom.rs"]
mod radabs_geom;
#[path = "v43_sysopt_setops.rs"]
mod setops;
#[path = "v43_sysopt_setops_ew.rs"]
mod setops_ew;
#[path = "v43_sysopt_setops_trig.rs"]
mod setops_trig;
#[path = "v43_sysopt_vieta.rs"]
mod vieta;
#[path = "v43_sysopt_vieta_cond.rs"]
mod vieta_cond;

use core::cell::Cell;

use crate::ast::{Expr, MethodId, Opts, Report, Solution, Unsupported};

use build::{
    build_expr_sol, build_interval_sol, build_root_sol, build_tuple_sol,
    build_untargeted_interval_sol, build_untargeted_root_sol,
};
use setops::SetOpAns;

thread_local! {
    static IN_SYSOPT: Cell<bool> = const { Cell::new(false) };
}

struct DepthGuard;

impl DepthGuard {
    fn enter() -> Option<Self> {
        IN_SYSOPT.with(|flag| {
            if flag.get() {
                None
            } else {
                flag.set(true);
                Some(Self)
            }
        })
    }
}

impl Drop for DepthGuard {
    fn drop(&mut self) {
        IN_SYSOPT.with(|flag| flag.set(false));
    }
}

fn opts_rejected(opts: &Opts) -> bool {
    opts.allow_complex()
        || opts.area_mode()
        || opts.deriv_order().is_some()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
}

/// Pre-dispatch entrypoint: `divides`, `opt_*`, `set_ops`/`eval_where`, and embedded-deriv systems.
pub(crate) fn try_solve_pre(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts_rejected(opts) {
        return Ok(None);
    }
    let Some(_guard) = DepthGuard::enter() else {
        return Ok(None);
    };
    if let Some(res) = divides::try_solve(input, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = opt::try_solve(input, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = try_setops_dispatch(input, opts) {
        return Ok(Some(res));
    }
    if deriv::has_any_deriv(input)
        && let Some(res) = deriv::try_solve(input, opts)?
    {
        return Ok(Some(res));
    }
    Ok(None)
}

/// Fallback entrypoint: non-parametric Vieta, log/exp, radical/abs, and algebraic systems.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts_rejected(opts) {
        return Ok(None);
    }
    let Some(_guard) = DepthGuard::enter() else {
        return Ok(None);
    };
    if let Some(res) = vieta::try_solve(input, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = logexp::try_solve(input, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = try_radabs_dispatch(input, opts) {
        return Ok(Some(res));
    }
    if let Some(res) = try_algsys_dispatch(input, opts) {
        return Ok(Some(res));
    }
    Ok(None)
}

fn try_setops_dispatch(input: &Expr, opts: &Opts) -> Option<(Solution, Report)> {
    if opts.target_var().is_some() {
        return None;
    }
    let ans =
        setops::try_solve_setops(input).or_else(|| setops_trig::try_solve_setops_trig(input))?;
    match ans {
        SetOpAns::ExprVal { val, rule } => build_expr_sol(
            input,
            val,
            Vec::new(),
            rule.as_str(),
            MethodId::ArithmeticStandard,
        ),
        SetOpAns::Roots {
            roots,
            degree,
            rule,
        } => build_untargeted_root_sol(input, roots, degree, rule.as_str(), MethodId::TrigStandard),
        SetOpAns::RangeIv { iv, rule } => {
            let var = input.free_symbols().into_iter().next()?;
            build_untargeted_interval_sol(input, var, vec![iv], rule.as_str())
        }
    }
}

fn try_radabs_dispatch(input: &Expr, opts: &Opts) -> Option<(Solution, Report)> {
    if opts.target_var().is_some() {
        return None;
    }
    if let Some(iv_ans) = radabs_abs::try_solve_abs_1var_iv(input) {
        return build_interval_sol(input, iv_ans.var, iv_ans.intervals, "ineq_system_intersect");
    }
    if let Some(sys_ans) =
        radabs::try_solve_rad(input).or_else(|| radabs_abs2::try_solve_abs_2var(input))
    {
        return build_tuple_sol(
            input,
            sys_ans.vars,
            sys_ans.tuples,
            sys_ans.rule.as_str(),
            Vec::new(),
        );
    }
    None
}

fn try_algsys_dispatch(input: &Expr, opts: &Opts) -> Option<(Solution, Report)> {
    if let Some(tv) = opts.target_var() {
        if let Some(r_ans) = algsys_seq::try_solve_gp_target(input, tv) {
            return build_root_sol(
                input,
                r_ans.var,
                r_ans.roots,
                r_ans.rule.as_str(),
                MethodId::SystemNonlinear,
            );
        }
        if let Some(r_ans) = algsys::try_solve_alg_roots(input)
            && &r_ans.var == tv
        {
            return build_root_sol(
                input,
                r_ans.var,
                r_ans.roots,
                r_ans.rule.as_str(),
                MethodId::PolyStandard,
            );
        }
        return None;
    }
    if let Some(r_ans) = algsys::try_solve_alg_roots(input) {
        return build_root_sol(
            input,
            r_ans.var,
            r_ans.roots,
            r_ans.rule.as_str(),
            MethodId::PolyStandard,
        );
    }
    if let Some(s_ans) =
        algsys::try_solve_alg_sys(input).or_else(|| algsys_seq::try_solve_seq_sys(input))
    {
        return build_tuple_sol(
            input,
            s_ans.vars,
            s_ans.tuples,
            s_ans.rule.as_str(),
            Vec::new(),
        );
    }
    None
}
