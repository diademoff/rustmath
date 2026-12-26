//! Multivariable trigonometric system solver (v4.3.0):
//! 1. Linear angle substitution (`{F(trig(x), trig(y)) = 0, a*x + b*y = c}`,
//!    `|a*x + b*y| = c`, extremum-lock + Diophantine congruence, and 3-variable
//!    tangent angle-sum systems).
//! 2. Separable `(u, v) = (atom_1, atom_2)` algebraic systems (in `uv`/`alg`).
//! 3. Product-with-radical / zero-product branching systems (in `branch`).
//! 4. Coupled sum-to-product, product-to-sum, tan/cot ratio, and `(sin, cos)`
//!    Pythagorean systems (in `coupled`/`special`).
//!
//! Independently verified by `verify::trig_v43_systems_verify`.

#![forbid(unsafe_code)]

#[path = "trig_v43_systems_alg.rs"]
mod alg;
#[path = "trig_v43_systems_box.rs"]
mod box_filter;
#[path = "trig_v43_systems_branch.rs"]
mod branch;
#[path = "trig_v43_systems_coupled.rs"]
mod coupled;
#[path = "trig_v43_systems_ext.rs"]
mod ext;
#[path = "trig_v43_systems_special.rs"]
mod special;
#[path = "trig_v43_systems_univar.rs"]
mod univar;
#[path = "trig_v43_systems_uv.rs"]
mod uv;

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::{Int, Rat};

use super::alg_eq::difference;
use super::poly_extract::rat_expr;
use box_filter::{VarBounds, extract_box_bounds, finalize_solution};
use ext::{TrigOutcome, Tuple, UnivarSol, eval_f64, fresh_params, linear_2var, sub_var};

struct SysData {
    vars: Vec<SymbolId>,
    eqs: Vec<Expr>,
    ineqs: Vec<Expr>,
    bounds: BTreeMap<SymbolId, VarBounds>,
    extra_guards: Vec<Expr>,
}

/// Attempts to solve a multivariable trigonometric system over `R`.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex()
        || opts.deriv_order().is_some()
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.method().is_some()
    {
        return Ok(None);
    }
    let Some(sys) = parse_system(input, opts) else {
        return Ok(None);
    };
    let outcome = special::try_3var_tan_sum(&sys.eqs, &sys.vars, input)
        .or_else(|| try_linear_angle_subst(&sys.eqs, &sys.vars, input))
        .or_else(|| branch::try_zero_product_branch(&sys.eqs, &sys.vars, input))
        .or_else(|| coupled::solve_coupled(&sys.eqs, &sys.vars, input))
        .or_else(|| {
            (sys.eqs.len() == 2 && sys.vars.len() == 2)
                .then(|| special::try_sin_cos_same_var(&sys.eqs, &sys.vars[0], &sys.vars[1], input))
                .flatten()
        })
        .or_else(|| {
            (sys.eqs.len() == 2 && sys.vars.len() == 2)
                .then(|| uv::try_separable_uv(&sys.eqs, &sys.vars[0], &sys.vars[1], input))
                .flatten()
        });
    let Some(outcome) = outcome else {
        return Ok(None);
    };
    finalize_solution(
        input,
        &sys.vars,
        &sys.ineqs,
        &sys.bounds,
        &sys.extra_guards,
        outcome,
    )
}

fn parse_system(input: &Expr, opts: &Opts) -> Option<SysData> {
    let Expr::System(items) = input else {
        return None;
    };
    if !(2..=8).contains(&items.len()) || !items.iter().all(|e| matches!(e, Expr::Rel(..))) {
        return None;
    }
    let syms: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    if !(2..=3).contains(&syms.len()) || !has_var_trig(input, &syms) {
        return None;
    }
    if let Some(sv) = opts.system_vars() {
        let mut sorted = sv.to_vec();
        sorted.sort();
        if sorted != syms {
            return None;
        }
    }
    let (mut eqs, mut ineqs, mut extra_guards) = (Vec::new(), Vec::new(), Vec::new());
    for item in items {
        match item {
            Expr::Rel(RelOp::Eq, _, _) => eqs.push(strip_exp_and_denom(item, &mut extra_guards)),
            Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _) => {
                ineqs.push(item.clone());
            }
            _ => return None,
        }
    }
    if eqs.len() != syms.len() {
        return None;
    }
    let bounds = extract_box_bounds(&ineqs, &syms);
    Some(SysData {
        vars: syms,
        eqs,
        ineqs,
        bounds,
        extra_guards,
    })
}

fn strip_exp_and_denom(eq: &Expr, extra_guards: &mut Vec<Expr>) -> Expr {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return eq.clone();
    };
    if let Some(stripped) = strip_same_base_exp(l, r).or_else(|| strip_same_base_exp(r, l)) {
        return stripped;
    }
    let (lhs, is_zero_rhs) = if *r.as_ref() == Expr::int(0) {
        (l.as_ref(), true)
    } else if *l.as_ref() == Expr::int(0) {
        (r.as_ref(), true)
    } else {
        (l.as_ref(), false)
    };
    if is_zero_rhs && let Expr::Mul(factors) = lhs {
        let mut kept = Vec::new();
        for f in factors {
            if let Some(rad) = recip_sqrt_radicand(f) {
                extra_guards.push(rad);
            } else {
                kept.push(f.clone());
            }
        }
        if !kept.is_empty() && kept.len() < factors.len() {
            let prod = if kept.len() == 1 {
                kept.remove(0)
            } else {
                Expr::mul(kept)
            };
            return Expr::rel(RelOp::Eq, prod, Expr::int(0));
        }
    }
    eq.clone()
}

fn strip_same_base_exp(lhs: &Expr, rhs: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exp) = lhs else {
        return None;
    };
    let b = crate::canon::eval::as_rat(&canon(base).ok()?)?;
    if !b.is_positive() || b.is_one() {
        return None;
    }
    if let Expr::Pow(b2, exp2) = rhs
        && crate::canon::eval::as_rat(&canon(b2).ok()?) == Some(b.clone())
    {
        return Some(Expr::rel(
            RelOp::Eq,
            exp.as_ref().clone(),
            exp2.as_ref().clone(),
        ));
    }
    let rv = crate::canon::eval::as_rat(&canon(rhs).ok()?)?;
    for q in -4i32..=4 {
        if b.checked_pow(q).ok() == Some(rv.clone()) {
            return Some(Expr::rel(
                RelOp::Eq,
                exp.as_ref().clone(),
                Expr::int(i64::from(q)),
            ));
        }
    }
    None
}

fn recip_sqrt_radicand(expr: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exp) = expr else {
        return None;
    };
    let e = crate::canon::eval::as_rat(&canon(exp).ok()?)?;
    if e == Rat::from_i64(-1)
        && let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
        && args.len() == 1
    {
        return Some(args[0].clone());
    }
    let neg_half = Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()?;
    (e == neg_half).then(|| base.as_ref().clone())
}

// ---- Route 1B: 2-var linear angle substitution -------------------------

fn try_linear_angle_subst(eqs: &[Expr], vars: &[SymbolId], prob: &Expr) -> Option<TrigOutcome> {
    if eqs.len() != 2 || vars.len() != 2 {
        return None;
    }
    let (x, y) = (&vars[0], &vars[1]);
    for (lin_i, trig_i) in [(1, 0), (0, 1)] {
        let Some(branches) = parse_linear_or_abs_angle(&eqs[lin_i], x, y) else {
            continue;
        };
        if branches.is_empty() {
            return Some(TrigOutcome::NoSolution("trig_sys_no_solution"));
        }
        let params = fresh_params(prob, 1);
        let pk = params.first()?.clone();
        let mut all = Vec::new();
        for (a, b, c) in branches {
            let res = solve_one_linear_branch(&eqs[trig_i], x, y, &a, &b, &c, &pk)?;
            for t in res {
                if !all.contains(&t) {
                    all.push(t);
                }
            }
        }
        return Some(if all.is_empty() {
            TrigOutcome::NoSolution("trig_sys_no_solution")
        } else {
            TrigOutcome::Tuples(all, "trig_sys_linear_subst")
        });
    }
    None
}

fn parse_linear_or_abs_angle(
    eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<(Rat, Rat, Expr)>> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Some((a, b, sh)) = linear_2var(&difference(l, r), x, y)
        && !a.is_zero()
        && !b.is_zero()
    {
        let c = canon(&Expr::mul(vec![Expr::int(-1), sh])).ok()?;
        return Some(vec![(a, b, c)]);
    }
    for (abs_side, val_side) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        if let Expr::Func(FuncKind::Abs, args) = abs_side
            && let [inner] = args.as_slice()
            && val_side.free_symbols().is_empty()
            && let Some((a, b, sh)) = linear_2var(inner, x, y)
            && !a.is_zero()
            && !b.is_zero()
        {
            let rv = eval_f64(val_side)?;
            if rv < -1e-12 {
                return Some(Vec::new());
            }
            let neg_sh = Expr::mul(vec![Expr::int(-1), sh]);
            let c1 = canon(&Expr::add(vec![val_side.clone(), neg_sh.clone()])).ok()?;
            if rv.abs() < 1e-12 {
                return Some(vec![(a, b, c1)]);
            }
            let c2 = canon(&Expr::add(vec![
                Expr::mul(vec![Expr::int(-1), val_side.clone()]),
                neg_sh,
            ]))
            .ok()?;
            return Some(vec![(a.clone(), b.clone(), c1), (a, b, c2)]);
        }
    }
    None
}

fn solve_one_linear_branch(
    trig_eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Expr,
    pk: &SymbolId,
) -> Option<Vec<Tuple>> {
    if let Some(locked) = branch::try_extremum_lock_linear(trig_eq, x, y, a, b, c, pk) {
        return Some(locked);
    }
    let inv_b = Rat::one().checked_div(b).ok()?;
    let y_of_x = canon(&Expr::mul(vec![
        rat_expr(&inv_b),
        Expr::add(vec![
            c.clone(),
            Expr::mul(vec![rat_expr(&a.neg_val()), Expr::Symbol(x.clone())]),
        ]),
    ]))
    .ok()?;
    let x_sols = univar::solve_univar_trig_eq(&sub_var(trig_eq, y, &y_of_x), x)?;
    let mut out = Vec::new();
    for sol in x_sols {
        let xv = match sol {
            UnivarSol::Finite(e) => canon(&e).ok()?,
            UnivarSol::Periodic { base, period } => canon(&Expr::add(vec![
                base,
                Expr::mul(vec![period, Expr::Symbol(pk.clone())]),
            ]))
            .ok()?,
        };
        let yv = canon(&sub_var(&y_of_x, x, &xv)).ok()?;
        let mut t = BTreeMap::new();
        t.insert(x.clone(), xv);
        t.insert(y.clone(), yv);
        out.push(t);
    }
    Some(out)
}

fn has_var_trig(expr: &Expr, vars: &[SymbolId]) -> bool {
    let own = matches!(
        expr,
        Expr::Func(
            FuncKind::Sin
                | FuncKind::Cos
                | FuncKind::Tan
                | FuncKind::Cot
                | FuncKind::Sec
                | FuncKind::Csc
                | FuncKind::Asin
                | FuncKind::Acos
                | FuncKind::Atan
                | FuncKind::Acot,
            args
        ) if args.iter().any(|a| a.free_symbols().iter().any(|s| vars.contains(s)))
    );
    own || expr.any_child(|c| has_var_trig(c, vars))
}
