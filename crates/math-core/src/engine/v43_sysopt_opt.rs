//! Family C1 (part 1): 1-var trig+linear closed-interval extrema, convex
//! quadratic-radical extrema, weighted AM-GM power extrema, 2D piecewise-linear
//! `abs` LP-dual minimization, `min2`/`max2` inequalities, and `set_list` argopt.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MethodId, Opts, RelOp, Report, Solution, Unsupported};

use crate::num::Rat;

use crate::poly::unipoly::UniPoly;

use super::common::{
    const_rat, diff_expr, exact_cmp, func_args, intersect_intervals, solve_poly_ineq,
    union_intervals,
};
use super::opt_ext;
use super::{build_expr_sol, build_interval_sol};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum OptKind {
    Min,
    Max,
    ArgMin,
    ArgMax,
}

impl OptKind {
    pub(super) fn from_name(s: &str) -> Option<Self> {
        match s {
            "opt_min" => Some(Self::Min),
            "opt_max" => Some(Self::Max),
            "opt_argmin" => Some(Self::ArgMin),
            "opt_argmax" => Some(Self::ArgMax),
            _ => None,
        }
    }
    pub(super) fn is_min(self) -> bool {
        matches!(self, Self::Min | Self::ArgMin)
    }
    pub(super) fn is_arg(self) -> bool {
        matches!(self, Self::ArgMin | Self::ArgMax)
    }
}

/// Entrypoint for Family C1 extended optimization & `min2`/`max2` inequalities.
pub(super) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(res) = try_solve_minmax2_ineq(input, opts)? {
        return Ok(Some(res));
    }
    if let Some(res) = try_solve_set_list_argopt(input) {
        return Ok(Some(res));
    }
    if let Some(res) = super::opt_univar::try_solve_trig_linear_opt(input) {
        return Ok(Some(res));
    }
    if let Some(res) = super::opt_univar::try_solve_convex_sqrt_opt(input) {
        return Ok(Some(res));
    }
    if let Some(res) = super::opt_bound::try_solve_amgm_pow_opt(input) {
        return Ok(Some(res));
    }
    if let Some(res) = super::opt_bound::try_solve_abs_2d_opt(input) {
        return Ok(Some(res));
    }
    opt_ext::try_solve_ext(input, opts)
}

/// O9: `min2(A, B) op min2(C, D)` and `max2(A, B) op max2(C, D)`.
fn try_solve_minmax2_ineq(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::Rel(op, l, r) = input else {
        return Ok(None);
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return Ok(None);
    }
    let (is_min, [a, b], [c, d]) =
        if let (Some(la), Some(ra)) = (func_args(l, "min2", 2), func_args(r, "min2", 2)) {
            (true, [&la[0], &la[1]], [&ra[0], &ra[1]])
        } else if let (Some(la), Some(ra)) = (func_args(l, "max2", 2), func_args(r, "max2", 2)) {
            (false, [&la[0], &la[1]], [&ra[0], &ra[1]])
        } else {
            return Ok(None);
        };
    let syms = input.free_symbols();
    let (1, Some(var)) = (syms.len(), syms.into_iter().next()) else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|tv| tv != &var) {
        return Ok(None);
    }
    let Some(ivs) = solve_minmax2_branches(is_min, *op, &var, (a, b), (c, d)) else {
        return Ok(None);
    };
    Ok(build_interval_sol(input, var, ivs, "ineq_system_intersect"))
}

fn solve_minmax2_branches(
    is_min: bool,
    op: RelOp,
    var: &crate::ast::SymbolId,
    lhs: (&Expr, &Expr),
    rhs: (&Expr, &Expr),
) -> Option<Vec<crate::ast::Interval>> {
    let (a, b) = lhs;
    let (c, d) = rhs;
    let pair = |x: &Expr, y: &Expr| -> Option<Vec<crate::ast::Interval>> {
        solve_poly_ineq(&UniPoly::from_expr(&diff_expr(x, y), var).ok()??, op)
    };
    let left_or = (is_min && matches!(op, RelOp::Lt | RelOp::Le))
        || (!is_min && matches!(op, RelOp::Gt | RelOp::Ge));
    let (b1, b2) = if left_or {
        (
            intersect_intervals(&pair(a, c)?, &pair(a, d)?)?,
            intersect_intervals(&pair(b, c)?, &pair(b, d)?)?,
        )
    } else {
        (
            intersect_intervals(&pair(a, c)?, &pair(b, c)?)?,
            intersect_intervals(&pair(a, d)?, &pair(b, d)?)?,
        )
    };
    let mut combined = b1;
    combined.extend(b2);
    union_intervals(combined)
}

/// O10: `opt_argmax` / `opt_argmin` on `set_list(c1, c2, ...)`.
fn try_solve_set_list_argopt(input: &Expr) -> Option<(Solution, Report)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    let [inner] = args.as_slice() else {
        return None;
    };
    let Expr::FuncCall {
        name: sname,
        order: 0,
        args: items,
    } = inner
    else {
        return None;
    };
    if sname.as_str() != "set_list" || items.len() < 2 {
        return None;
    }
    if items.iter().any(|e| !e.free_symbols().is_empty()) {
        return None;
    }
    let mut best = &items[0];
    for item in &items[1..] {
        let ord = cmp_const_ext(item, best)?;
        if (kind.is_min() && ord == Ordering::Less) || (!kind.is_min() && ord == Ordering::Greater)
        {
            best = item;
        }
    }
    build_expr_sol(
        input,
        best.clone(),
        Vec::new(),
        "param_v43_sys_deriv_expr",
        MethodId::FunctionAnalyze,
    )
}

/// Exact comparison extending `cmp_const_real` with `log_a(a+1) > log_b(b+1)` for `1 < a < b`.
pub(super) fn cmp_const_ext(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    if let Some(ord) = exact_cmp(lhs, rhs) {
        return Some(ord);
    }
    if let (Some(a), Some(b)) = (as_log_n_plus_1(lhs), as_log_n_plus_1(rhs)) {
        return Some(b.cmp(&a));
    }
    None
}

fn as_log_n_plus_1(e: &Expr) -> Option<Rat> {
    let Expr::Func(FuncKind::Log, args) = e else {
        return None;
    };
    let [arg, base] = args.as_slice() else {
        return None;
    };
    let b = const_rat(base)?;
    let a = const_rat(arg)?;
    if b <= Rat::one() {
        return None;
    }
    let b_plus_1 = b.checked_add(&Rat::one()).ok()?;
    (a == b_plus_1).then_some(b)
}
