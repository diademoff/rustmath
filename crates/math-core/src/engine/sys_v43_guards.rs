//! Intrinsic real-domain guard collection, trig filter, and real-variable
//! symbol extraction for v4.3.0 system routes.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Constraint, Domain, Expr, FuncKind, MathConst, SymbolId};
use crate::num::Int;

use super::eval::{exact_cmp_real, exact_eq_holds, rat_from_expr};

/// True when `expr` contains any trigonometric or hyperbolic function.
pub(super) fn contains_trig(expr: &Expr) -> bool {
    match expr {
        Expr::Func(kind, args) => {
            matches!(
                kind,
                FuncKind::Sin
                    | FuncKind::Cos
                    | FuncKind::Tan
                    | FuncKind::Cot
                    | FuncKind::Sec
                    | FuncKind::Csc
                    | FuncKind::Asin
                    | FuncKind::Acos
                    | FuncKind::Atan
                    | FuncKind::Acot
                    | FuncKind::Asec
                    | FuncKind::Acsc
                    | FuncKind::Sinh
                    | FuncKind::Cosh
                    | FuncKind::Tanh
                    | FuncKind::Coth
                    | FuncKind::Sech
                    | FuncKind::Csch
                    | FuncKind::Asinh
                    | FuncKind::Acosh
                    | FuncKind::Atanh
                    | FuncKind::Acoth
                    | FuncKind::Asech
                    | FuncKind::Acsch
            ) || args.iter().any(contains_trig)
        }
        _ => expr.any_child(contains_trig),
    }
}

/// Collects intrinsic real-domain guards matching `verify::domain_check`.
pub(super) fn collect_intrinsic_guards(expr: &Expr, domain: &mut Domain) {
    match expr {
        Expr::Pow(b, e) => {
            collect_pow_guards(b, e, domain);
            collect_intrinsic_guards(b, domain);
            collect_intrinsic_guards(e, domain);
        }
        Expr::Func(kind, args) => {
            collect_func_guards(*kind, args, domain);
            args.iter()
                .for_each(|a| collect_intrinsic_guards(a, domain));
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) => {
            xs.iter().for_each(|x| collect_intrinsic_guards(x, domain));
        }
        Expr::Rel(_, l, r) => {
            collect_intrinsic_guards(l, domain);
            collect_intrinsic_guards(r, domain);
        }
        Expr::FuncCall { args, .. } => {
            args.iter()
                .for_each(|a| collect_intrinsic_guards(a, domain));
        }
        _ => {}
    }
}

fn collect_pow_guards(base: &Expr, exp: &Expr, domain: &mut Domain) {
    let symbolic = !base.free_symbols().is_empty();
    let Some(power) = rat_from_expr(exp) else {
        if symbolic || exact_cmp_real(base, &Expr::int(0)) != Some(Ordering::Greater) {
            domain.insert(Constraint::positive(base.clone()));
        }
        return;
    };
    let is_nonzero = matches!(
        exact_cmp_real(base, &Expr::int(0)),
        Some(Ordering::Greater | Ordering::Less)
    );
    if (power.is_negative() || power.is_zero()) && (symbolic || !is_nonzero) {
        domain.insert(Constraint::non_zero(base.clone()));
    }
    let is_nonneg = matches!(
        exact_cmp_real(base, &Expr::int(0)),
        Some(Ordering::Greater | Ordering::Equal)
    );
    if power
        .denom()
        .checked_rem_euclid(&Int::from_i64(2))
        .is_ok_and(|rem| rem.is_zero())
        && (symbolic || !is_nonneg)
    {
        domain.insert(Constraint::non_negative(base.clone()));
    }
}

fn collect_func_guards(kind: FuncKind, args: &[Expr], domain: &mut Domain) {
    let pos_ok = |e: &Expr| {
        e.free_symbols().is_empty() && exact_cmp_real(e, &Expr::int(0)) == Some(Ordering::Greater)
    };
    let nonneg_ok = |e: &Expr| {
        e.free_symbols().is_empty()
            && matches!(
                exact_cmp_real(e, &Expr::int(0)),
                Some(Ordering::Greater | Ordering::Equal)
            )
    };
    match (kind, args) {
        (FuncKind::Sqrt, [arg]) if !nonneg_ok(arg) => {
            domain.insert(Constraint::non_negative(arg.clone()));
        }
        (FuncKind::Root, [deg, rad]) => {
            let even = rat_from_expr(deg)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .is_none_or(|n| n < 2 || n % 2 == 0);
            if even && !nonneg_ok(rad) {
                domain.insert(Constraint::non_negative(rad.clone()));
            }
        }
        (FuncKind::Ln | FuncKind::Log10, [arg]) if !pos_ok(arg) => {
            domain.insert(Constraint::positive(arg.clone()));
        }
        (FuncKind::Log, [arg, base]) => {
            if !pos_ok(arg) {
                domain.insert(Constraint::positive(arg.clone()));
            }
            if !pos_ok(base) {
                domain.insert(Constraint::positive(base.clone()));
            }
            if !base.free_symbols().is_empty() || exact_eq_holds(base, &Expr::int(1)) {
                let m1 = Expr::add(vec![base.clone(), Expr::int(-1)]);
                domain.insert(Constraint::non_zero(m1));
            }
        }
        _ => {}
    }
}

/// Collects real variable symbols appearing in `rels`, excluding `FuncCall` names.
pub(super) fn real_vars_of(rels: &[Expr]) -> Vec<SymbolId> {
    let mut syms = BTreeSet::new();
    for r in rels {
        collect_non_call_symbols(r, &mut syms);
    }
    syms.into_iter().collect()
}

fn collect_non_call_symbols(expr: &Expr, out: &mut BTreeSet<SymbolId>) {
    match expr {
        Expr::Symbol(s) => {
            out.insert(s.clone());
        }
        Expr::FuncCall { args, .. } => {
            args.iter().for_each(|a| collect_non_call_symbols(a, out));
        }
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => {
            let mut inner = BTreeSet::new();
            collect_non_call_symbols(body, &mut inner);
            inner.remove(var);
            out.extend(inner);
            collect_non_call_symbols(lower, out);
            collect_non_call_symbols(upper, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_non_call_symbols(x, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_non_call_symbols(a, out);
            collect_non_call_symbols(b, out);
        }
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E | _) => {}
        _ => {}
    }
}
