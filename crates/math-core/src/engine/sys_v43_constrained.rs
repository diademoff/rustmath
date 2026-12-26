//! Exact v4.3.0 constrained system entry point and 1-variable integer-domain
//! routes (`set_in(x, set_Z | set_N | set_Z0 | set_list)`).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Domain, Endpoint, Expr, Interval, Opts, Solution, StepDetail,
    SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::eval::{expr_from_rat, rat_from_expr, tuple_satisfies_all};
use super::guards::{collect_intrinsic_guards, real_vars_of};
use super::helpers::{build_root_solution, solve_sub_var, subproof_from};
use super::side_ineq::{
    ceil_expr, floor_expr, intrinsic_1var_int_box, solve_eqs_with_side_ineqs, solve_tight_sos_ineq,
};

pub(super) const MAX_INT_ENUM: i64 = 512;

#[derive(Clone, Debug)]
pub(super) enum IntSetKind {
    IntZ,
    NatN,
    NonNegZ0,
    List(Vec<Expr>),
}

#[derive(Clone, Debug)]
pub(super) struct IntSpec {
    pub(super) var: SymbolId,
    pub(super) scale: Rat,
    pub(super) shift: Rat,
    pub(super) kind: IntSetKind,
}

/// Attempts constrained, integer-domain, side-inequality, and SOS-inequality routes.
pub(super) fn try_solve_constrained(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    let (mut rels, mut specs) = (Vec::new(), Vec::new());
    for item in items {
        if let Some(parsed) = parse_set_in(item) {
            specs.extend(parsed);
        } else if matches!(item, Expr::Rel(_, _, _)) {
            rels.push(item.clone());
        } else {
            return Ok(None);
        }
    }
    if rels.is_empty() {
        return Ok(None);
    }
    if !specs.is_empty() {
        if let Some(sol) = solve_1var_integer(input, &rels, &specs, opts)? {
            return Ok(Some(sol));
        }
        return super::int_box::solve_multivar_bounded_int(input, &rels, &specs);
    }
    if let Some(sol) = solve_eqs_with_side_ineqs(input, &rels, opts)? {
        return Ok(Some(sol));
    }
    solve_tight_sos_ineq(input, &rels)
}

fn parse_set_in(item: &Expr) -> Option<Vec<IntSpec>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = item
    else {
        return None;
    };
    if name.as_str() != "set_in" || args.len() != 2 {
        return None;
    }
    let Expr::FuncCall {
        name: set_name,
        order: 0,
        args: set_args,
    } = &args[1]
    else {
        return None;
    };
    if set_name.as_str() == "set_Z2" {
        return parse_z2_tuple(&args[0]);
    }
    let kind = match set_name.as_str() {
        "set_Z" => IntSetKind::IntZ,
        "set_N" => IntSetKind::NatN,
        "set_Z0" => IntSetKind::NonNegZ0,
        "set_list" if !set_args.is_empty() && set_args.len() <= 64 => {
            IntSetKind::List(set_args.clone())
        }
        _ => return None,
    };
    let (var, scale, shift) = parse_affine_var(&args[0])?;
    Some(vec![IntSpec {
        var,
        scale,
        shift,
        kind,
    }])
}

fn parse_z2_tuple(target: &Expr) -> Option<Vec<IntSpec>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = target
    else {
        return None;
    };
    if name.as_str() != "tuple_expr" || args.len() != 2 {
        return None;
    }
    let (Expr::Symbol(x), Expr::Symbol(y)) = (&args[0], &args[1]) else {
        return None;
    };
    let mk = |var: SymbolId| IntSpec {
        var,
        scale: Rat::one(),
        shift: Rat::zero(),
        kind: IntSetKind::IntZ,
    };
    Some(vec![mk(x.clone()), mk(y.clone())])
}

fn parse_affine_var(e: &Expr) -> Option<(SymbolId, Rat, Rat)> {
    if let Expr::Symbol(s) = e {
        return Some((s.clone(), Rat::one(), Rat::zero()));
    }
    let poly = MultiPoly::from_expr(e).ok()??;
    let syms: Vec<SymbolId> = e.free_symbols().into_iter().collect();
    let v = (syms.len() == 1).then(|| &syms[0])?;
    let coeffs = poly.coeffs_in(v);
    if coeffs.keys().any(|&d| d > 1) {
        return None;
    }
    let a = coeffs.get(&1)?.as_constant()?.clone();
    let b = coeffs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    (!a.is_zero()).then_some((v.clone(), a, b))
}

/// Route C1: 1-variable inequality/equation + `set_in(x, Z|N|Z0|list)`.
fn solve_1var_integer(
    input: &Expr,
    rels: &[Expr],
    specs: &[IntSpec],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if specs.len() != 1 {
        return Ok(None);
    }
    let spec = &specs[0];
    let vars = real_vars_of(rels);
    if vars.len() != 1 || vars[0] != spec.var {
        return Ok(None);
    }
    let mut domain = Domain::real();
    rels.iter()
        .for_each(|r| collect_intrinsic_guards(r, &mut domain));
    if let IntSetKind::List(vals) = &spec.kind {
        if !spec.scale.is_one() || !spec.shift.is_zero() {
            return Ok(None);
        }
        return Ok(Some(solve_1var_list(input, rels, spec, vals, domain)));
    }
    let real_prob = if rels.len() == 1 {
        rels[0].clone()
    } else {
        Expr::system(rels.to_vec())
    };
    if let Some(sub_sol) = solve_sub_var(&real_prob, &spec.var, opts)
        && let Some(roots) = enumerate_from_real_answer(&sub_sol.answer, spec, rels, &domain)
    {
        let detail = Some(StepDetail::SubProof(Box::new(subproof_from(sub_sol))));
        return Ok(Some(build_root_solution(
            input,
            spec.var.clone(),
            roots,
            domain,
            "sys_v43_int_interval",
            Vec::new(),
            detail,
        )));
    }
    Ok(solve_1var_intrinsic_box(input, rels, spec, domain))
}

fn solve_1var_list(
    input: &Expr,
    rels: &[Expr],
    spec: &IntSpec,
    vals: &[Expr],
    domain: Domain,
) -> Solution {
    let kept: Vec<Expr> = vals
        .iter()
        .filter(|v| {
            let t = BTreeMap::from([(spec.var.clone(), (*v).clone())]);
            tuple_satisfies_all(rels, &t, &domain)
        })
        .cloned()
        .collect();
    build_root_solution(
        input,
        spec.var.clone(),
        kept,
        domain,
        "sys_v43_int_box",
        Vec::new(),
        None,
    )
}

fn solve_1var_intrinsic_box(
    input: &Expr,
    rels: &[Expr],
    spec: &IntSpec,
    domain: Domain,
) -> Option<Solution> {
    let (lo, hi) = intrinsic_1var_int_box(rels, spec, &domain)?;
    if hi < lo || hi - lo > MAX_INT_ENUM {
        return None;
    }
    let mut kept = Vec::new();
    for k in lo..=hi {
        let Some(xv) = affine_inv(spec, k) else {
            continue;
        };
        let t = BTreeMap::from([(spec.var.clone(), xv.clone())]);
        if tuple_satisfies_all(rels, &t, &domain) {
            kept.push(xv);
        }
    }
    Some(build_root_solution(
        input,
        spec.var.clone(),
        kept,
        domain,
        "sys_v43_int_box",
        vec![Expr::int(lo), Expr::int(hi)],
        None,
    ))
}

fn enumerate_from_real_answer(
    ans: &Answer,
    spec: &IntSpec,
    rels: &[Expr],
    domain: &Domain,
) -> Option<Vec<Expr>> {
    match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => Some(
            roots
                .iter()
                .filter(|r| satisfies_int_spec(&r.expr, spec))
                .map(|r| r.expr.clone())
                .collect(),
        ),
        Answer::IntervalSet { intervals, .. } => {
            let (mut out, mut total) = (Vec::new(), 0i64);
            for iv in intervals {
                let (lo, hi) = interval_int_bounds(iv, spec)?;
                if hi < lo {
                    continue;
                }
                total = total.checked_add(hi - lo + 1)?;
                if total > MAX_INT_ENUM {
                    return None;
                }
                for k in lo..=hi {
                    let xv = affine_inv(spec, k)?;
                    let t = BTreeMap::from([(spec.var.clone(), xv.clone())]);
                    if tuple_satisfies_all(rels, &t, domain) {
                        out.push(xv);
                    }
                }
            }
            Some(out)
        }
        _ => None,
    }
}

pub(super) fn satisfies_int_spec(val: &Expr, spec: &IntSpec) -> bool {
    let Some(r) = rat_from_expr(val) else {
        return false;
    };
    let Ok(mapped) = r
        .checked_mul(&spec.scale)
        .and_then(|p| p.checked_add(&spec.shift))
    else {
        return false;
    };
    if !mapped.is_integer() {
        return false;
    }
    match spec.kind {
        IntSetKind::IntZ => true,
        IntSetKind::NatN => mapped.is_positive(),
        IntSetKind::NonNegZ0 => !mapped.is_negative(),
        IntSetKind::List(_) => false,
    }
}

fn affine_inv(spec: &IntSpec, k: i64) -> Option<Expr> {
    let val = Rat::from_i64(k)
        .checked_sub(&spec.shift)
        .ok()?
        .checked_div(&spec.scale)
        .ok()?;
    Some(expr_from_rat(&val))
}

fn interval_int_bounds(iv: &Interval, spec: &IntSpec) -> Option<(i64, i64)> {
    let min_allowed = match spec.kind {
        IntSetKind::NatN => Some(1i64),
        IntSetKind::NonNegZ0 => Some(0i64),
        IntSetKind::IntZ => None,
        IntSetKind::List(_) => return None,
    };
    let (e_lo, inc_lo, e_hi, inc_hi) = if spec.scale.is_positive() {
        (
            iv.lower().endpoint(),
            iv.lower().is_inclusive(),
            iv.upper().endpoint(),
            iv.upper().is_inclusive(),
        )
    } else {
        (
            iv.upper().endpoint(),
            iv.upper().is_inclusive(),
            iv.lower().endpoint(),
            iv.lower().is_inclusive(),
        )
    };
    let lo = match e_lo {
        Endpoint::Finite(expr) => {
            let k = ceil_expr(&affine_forward(expr, spec), inc_lo)?;
            min_allowed.map_or(k, |m| k.max(m))
        }
        Endpoint::NegInf | Endpoint::PosInf => min_allowed?,
    };
    let Endpoint::Finite(hi_expr) = e_hi else {
        return None;
    };
    Some((lo, floor_expr(&affine_forward(hi_expr, spec), inc_hi)?))
}

fn affine_forward(e: &Expr, spec: &IntSpec) -> Expr {
    let scaled = if spec.scale.is_one() {
        e.clone()
    } else {
        Expr::mul(vec![expr_from_rat(&spec.scale), e.clone()])
    };
    if spec.shift.is_zero() {
        scaled
    } else {
        Expr::add(vec![scaled, expr_from_rat(&spec.shift)])
    }
}
