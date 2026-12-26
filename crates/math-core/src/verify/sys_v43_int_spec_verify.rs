//! Integer-membership specification parsing, 1-variable linear domain box
//! extraction, and exact floor/ceil bracket helpers for `sys_v43_trans_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::domain_check::collect_required;
use super::super::exact_eval;
use super::eval_v::{cmp_real_exact, diff_expr, rat_expr};

#[derive(Clone, Debug)]
pub(super) enum IntSetKindTcb {
    IntZ,
    NatN,
    NonNegZ0,
    List(Vec<Expr>),
}

#[derive(Clone, Debug)]
pub(super) struct IntSpecTcb {
    pub(super) var: SymbolId,
    pub(super) scale: Rat,
    pub(super) shift: Rat,
    pub(super) kind: IntSetKindTcb,
}

pub(super) fn split_rels_and_specs(items: &[Expr]) -> Option<(Vec<Expr>, Vec<IntSpecTcb>)> {
    let (mut rels, mut specs) = (Vec::new(), Vec::new());
    for item in items {
        if let Some(parsed) = parse_set_in_tcb(item) {
            specs.extend(parsed);
        } else if matches!(item, Expr::Rel(_, _, _)) {
            rels.push(item.clone());
        } else {
            return None;
        }
    }
    Some((rels, specs))
}

fn parse_set_in_tcb(item: &Expr) -> Option<Vec<IntSpecTcb>> {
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
        return parse_z2_tuple_tcb(&args[0]);
    }
    let kind = match set_name.as_str() {
        "set_Z" => IntSetKindTcb::IntZ,
        "set_N" => IntSetKindTcb::NatN,
        "set_Z0" => IntSetKindTcb::NonNegZ0,
        "set_list" if !set_args.is_empty() && set_args.len() <= 64 => {
            IntSetKindTcb::List(set_args.clone())
        }
        _ => return None,
    };
    let (var, scale, shift) = parse_affine_var_tcb(&args[0])?;
    Some(vec![IntSpecTcb {
        var,
        scale,
        shift,
        kind,
    }])
}

fn parse_z2_tuple_tcb(target: &Expr) -> Option<Vec<IntSpecTcb>> {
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
    let mk = |var: SymbolId| IntSpecTcb {
        var,
        scale: Rat::one(),
        shift: Rat::zero(),
        kind: IntSetKindTcb::IntZ,
    };
    Some(vec![mk(x.clone()), mk(y.clone())])
}

fn parse_affine_var_tcb(e: &Expr) -> Option<(SymbolId, Rat, Rat)> {
    if let Expr::Symbol(s) = e {
        return Some((s.clone(), Rat::one(), Rat::zero()));
    }
    let poly = MultiPoly::from_expr(e).ok()??;
    let syms: Vec<SymbolId> = e.free_symbols().into_iter().collect();
    let v = (syms.len() == 1).then(|| &syms[0])?;
    let cs = poly.coeffs_in(v);
    if cs.keys().any(|&d| d > 1) {
        return None;
    }
    let a = cs.get(&1)?.as_constant()?.clone();
    let b = cs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    (!a.is_zero()).then_some((v.clone(), a, b))
}

pub(super) fn intrinsic_1var_int_box_tcb(
    problem: &Expr,
    rels: &[Expr],
    spec: &IntSpecTcb,
) -> Option<(i64, i64)> {
    if !spec.scale.is_one() || !spec.shift.is_zero() {
        return None;
    }
    let mut lo: Option<i64> = match spec.kind {
        IntSetKindTcb::NatN => Some(1),
        IntSetKindTcb::NonNegZ0 => Some(0),
        _ => None,
    };
    let mut hi: Option<i64> = None;
    let mut guards = BTreeSet::new();
    collect_required(problem, BaseSet::Real, &mut guards);
    for c in &guards {
        match c {
            Constraint::Positive(e) => tighten_lin_tcb(e, &spec.var, false, &mut lo, &mut hi),
            Constraint::NonNegative(e) => tighten_lin_tcb(e, &spec.var, true, &mut lo, &mut hi),
            _ => {}
        }
    }
    for rel in rels {
        if let Expr::Rel(op, l, r) = rel {
            let d = diff_expr(l, r);
            let neg_d = Expr::mul(vec![Expr::int(-1), d.clone()]);
            match op {
                RelOp::Gt => tighten_lin_tcb(&d, &spec.var, false, &mut lo, &mut hi),
                RelOp::Ge => tighten_lin_tcb(&d, &spec.var, true, &mut lo, &mut hi),
                RelOp::Lt => tighten_lin_tcb(&neg_d, &spec.var, false, &mut lo, &mut hi),
                RelOp::Le => tighten_lin_tcb(&neg_d, &spec.var, true, &mut lo, &mut hi),
                _ => {}
            }
        }
    }
    Some((lo?, hi?))
}

fn tighten_lin_tcb(
    ge_zero: &Expr,
    var: &SymbolId,
    inc: bool,
    lo: &mut Option<i64>,
    hi: &mut Option<i64>,
) {
    let Ok(Some(poly)) = MultiPoly::from_expr(ge_zero) else {
        return;
    };
    if ge_zero.free_symbols().iter().any(|s| s != var) {
        return;
    }
    let cs = poly.coeffs_in(var);
    if cs.keys().any(|&d| d > 1) {
        return;
    }
    let Some(a) = cs.get(&1).and_then(MultiPoly::as_constant) else {
        return;
    };
    if a.is_zero() {
        return;
    }
    let b = cs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let Ok(bound) = b.neg_val().checked_div(a) else {
        return;
    };
    if a.is_positive() {
        if let Some(k) = ceil_expr_tcb(&rat_expr(&bound), inc) {
            *lo = Some(lo.map_or(k, |p| p.max(k)));
        }
    } else if let Some(k) = floor_expr_tcb(&rat_expr(&bound), inc) {
        *hi = Some(hi.map_or(k, |p| p.min(k)));
    }
}

pub(super) fn satisfies_int_spec_tcb(val: &Expr, spec: &IntSpecTcb) -> bool {
    let Some(r) = exact_eval::constant_rational(val) else {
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
        IntSetKindTcb::IntZ => true,
        IntSetKindTcb::NatN => mapped.is_positive(),
        IntSetKindTcb::NonNegZ0 => !mapped.is_negative(),
        IntSetKindTcb::List(_) => false,
    }
}

pub(super) fn ceil_expr_tcb(expr: &Expr, inclusive: bool) -> Option<i64> {
    if let Some(r) = exact_eval::constant_rational(expr) {
        let q = r.numer().checked_div_euclid(&r.denom()).ok()?.to_i64()?;
        let rem = r.numer().checked_rem_euclid(&r.denom()).ok()?;
        return Some(if !rem.is_zero() || !inclusive {
            q + 1
        } else {
            q
        });
    }
    bracket_int_tcb(expr, true, inclusive)
}

pub(super) fn floor_expr_tcb(expr: &Expr, inclusive: bool) -> Option<i64> {
    if let Some(r) = exact_eval::constant_rational(expr) {
        let q = r.numer().checked_div_euclid(&r.denom()).ok()?.to_i64()?;
        let rem = r.numer().checked_rem_euclid(&r.denom()).ok()?;
        return Some(if rem.is_zero() && !inclusive {
            q - 1
        } else {
            q
        });
    }
    bracket_int_tcb(expr, false, inclusive)
}

fn bracket_int_tcb(expr: &Expr, is_ceil: bool, inclusive: bool) -> Option<i64> {
    let (mut lo, mut hi) = (-256i64, 256i64);
    if cmp_real_exact(expr, &Expr::int(lo)) == Some(Ordering::Less)
        || cmp_real_exact(expr, &Expr::int(hi)) == Some(Ordering::Greater)
    {
        return None;
    }
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        match cmp_real_exact(&Expr::int(mid), expr)? {
            Ordering::Less => lo = mid,
            Ordering::Greater => hi = mid,
            Ordering::Equal => {
                return Some(if inclusive {
                    mid
                } else if is_ceil {
                    mid + 1
                } else {
                    mid - 1
                });
            }
        }
    }
    Some(if is_ceil { hi } else { lo })
}

pub(super) fn affine_fwd_tcb(e: &Expr, spec: &IntSpecTcb) -> Expr {
    let scaled = if spec.scale.is_one() {
        e.clone()
    } else {
        Expr::mul(vec![rat_expr(&spec.scale), e.clone()])
    };
    if spec.shift.is_zero() {
        scaled
    } else {
        Expr::add(vec![scaled, rat_expr(&spec.shift)])
    }
}

pub(super) fn affine_inv_tcb(spec: &IntSpecTcb, k: i64) -> Option<Expr> {
    let val = Rat::from_i64(k)
        .checked_sub(&spec.shift)
        .ok()?
        .checked_div(&spec.scale)
        .ok()?;
    Some(rat_expr(&val))
}
