//! Extended v4.3.0 parametric solver (`v43_param_ext`).
//!
//! Covers four independently verified parametric families:
//! - D1 (`v43_param_ext_sys`, `v43_param_ext_sys_quad`): parametric 2x2 linear systems
//!   and linear+quadratic / two-circle systems (`Answer::Conditional` / uniform).
//! - D2 (`v43_param_ext_opt*`): compact-interval & coercive `abs`-sum optimization
//!   thresholds, bare parametric `opt_min`/`opt_max`/`tuple_expr` case splits,
//!   Chebyshev minimax, and extended Vieta.
//! - D3 (`v43_param_ext_quant*`): `R^2` tuple quantifiers, nested 2-var elimination,
//!   `implies_rel`/`set_subset`/`set_inter`, bounded double-angle and trig-poly `forall`,
//!   variable-base log `forall`, exponential range/quantifier queries, Weierstrass/sin
//!   trig `iff_rel`, and `[0, 2*pi]` `card_set = 3`.
//! - D4 (`v43_param_ext_parta*`): sum of nonnegative terms = 0, irrational-discriminant
//!   exponential quadratics, power-base & rational-base logs, reducible parametric trig
//!   equations, and factored radical / cubic-linear relations.
//!
//! Independently verified by `verify::v43_param_ext_verify`.
#![forbid(unsafe_code)]

#[path = "v43_param_ext_build.rs"]
mod v43_param_ext_build;
#[path = "v43_param_ext_dom.rs"]
mod v43_param_ext_dom;
#[path = "v43_param_ext_opt.rs"]
mod v43_param_ext_opt;
#[path = "v43_param_ext_opt_abs.rs"]
mod v43_param_ext_opt_abs;
#[path = "v43_param_ext_opt_expr.rs"]
mod v43_param_ext_opt_expr;
#[path = "v43_param_ext_opt_vieta.rs"]
mod v43_param_ext_opt_vieta;
#[path = "v43_param_ext_parta.rs"]
mod v43_param_ext_parta;
#[path = "v43_param_ext_parta_exp.rs"]
mod v43_param_ext_parta_exp;
#[path = "v43_param_ext_parta_log.rs"]
mod v43_param_ext_parta_log;
#[path = "v43_param_ext_parta_misc.rs"]
mod v43_param_ext_parta_misc;
#[path = "v43_param_ext_parta_trig.rs"]
mod v43_param_ext_parta_trig;
#[path = "v43_param_ext_quant.rs"]
mod v43_param_ext_quant;
#[path = "v43_param_ext_quant_exp.rs"]
mod v43_param_ext_quant_exp;
#[path = "v43_param_ext_quant_exp_sym.rs"]
mod v43_param_ext_quant_exp_sym;
#[path = "v43_param_ext_quant_ext.rs"]
mod v43_param_ext_quant_ext;
#[path = "v43_param_ext_quant_inter.rs"]
mod v43_param_ext_quant_inter;
#[path = "v43_param_ext_quant_range.rs"]
mod v43_param_ext_quant_range;
#[path = "v43_param_ext_quant_ray.rs"]
mod v43_param_ext_quant_ray;
#[path = "v43_param_ext_quant_set.rs"]
mod v43_param_ext_quant_set;
#[path = "v43_param_ext_quant_trig.rs"]
mod v43_param_ext_quant_trig;
#[path = "v43_param_ext_quant_trig_bnd.rs"]
mod v43_param_ext_quant_trig_bnd;
#[path = "v43_param_ext_quant_trig_card.rs"]
mod v43_param_ext_quant_trig_card;
#[path = "v43_param_ext_quant_trig_lin.rs"]
mod v43_param_ext_quant_trig_lin;
#[path = "v43_param_ext_sys.rs"]
mod v43_param_ext_sys;
#[path = "v43_param_ext_sys_quad.rs"]
mod v43_param_ext_sys_quad;
#[path = "v43_param_ext_util.rs"]
mod v43_param_ext_util;
#[path = "v43_param_ext_util_roots.rs"]
mod v43_param_ext_util_roots;

use crate::ast::{Expr, Opts, Report, Solution, Unsupported};

fn opts_blocked(opts: &Opts) -> bool {
    opts.allow_complex()
        || opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
}

/// Pre-solve entrypoint for parametric optimization (D2) and quantifier/logic queries (D3).
pub(crate) fn try_solve_pre(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts_blocked(opts) {
        return Ok(None);
    }
    if let Some(res) = v43_param_ext_opt::try_solve_opt(input, opts)? {
        return Ok(Some(res));
    }
    v43_param_ext_quant::try_solve_quant(input, opts)
}

/// Fallback parametric entrypoint for 2x2 parametric systems (D1) and Part A splits (D4).
pub(crate) fn try_solve_parametric(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts_blocked(opts) {
        return Ok(None);
    }
    if let Some(res) = v43_param_ext_sys::try_solve_sys(input, opts)? {
        return Ok(Some(res));
    }
    v43_param_ext_parta::try_solve_parta(input, opts)
}
