//! Intrinsic domain collection and value deduplication helpers for `eval_where_v43`.

#![forbid(unsafe_code)]

use crate::ast::{Constraint, Domain, Expr, FuncKind, MathConst};
use crate::verify::trans_const_eq_holds;

use super::as_exact_rat;

/// True when `expr` contains unsupported optimization, set, or sequence operators.
pub(super) fn has_unsupported_inner(expr: &Expr) -> bool {
    if let Expr::FuncCall { name, .. } = expr
        && matches!(
            name.as_str(),
            "opt_min"
                | "opt_max"
                | "opt_argmin"
                | "opt_argmax"
                | "set_in"
                | "set_builder"
                | "seq_at"
                | "mod_equiv"
                | "exists"
                | "prod_def"
                | "floor"
        )
    {
        return true;
    }
    if let Expr::Symbol(s) = expr
        && matches!(s.as_str(), "max" | "min" | "exists" | "mid")
    {
        return true;
    }
    expr.any_child(has_unsupported_inner)
}

pub(crate) fn push_unique_val(vals: &mut Vec<Expr>, val: Expr) {
    if !vals.iter().any(|prev| vals_equal(prev, &val)) {
        vals.push(val);
    }
}

pub(super) fn vals_equal(a: &Expr, b: &Expr) -> bool {
    if a == b {
        return true;
    }
    if let (
        Expr::FuncCall {
            name: n1,
            order: 0,
            args: a1,
        },
        Expr::FuncCall {
            name: n2,
            order: 0,
            args: a2,
        },
    ) = (a, b)
        && n1 == n2
        && n1.as_str() == "tuple_expr"
        && a1.len() == a2.len()
    {
        return a1.iter().zip(a2).all(|(x, y)| vals_equal(x, y));
    }
    trans_const_eq_holds(a, b)
}

/// Collects intrinsic real-domain constraints required by `expr`.
pub(crate) fn collect_intrinsic_domain(expr: &Expr, domain: &mut Domain) {
    match expr {
        Expr::Pow(base, exp) => {
            collect_pow_domain(base, exp, domain);
            collect_intrinsic_domain(base, domain);
            collect_intrinsic_domain(exp, domain);
        }
        Expr::Func(kind, args) => {
            collect_func_domain(*kind, args, domain);
            for a in args {
                collect_intrinsic_domain(a, domain);
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) => {
            for x in xs {
                collect_intrinsic_domain(x, domain);
            }
        }
        Expr::Rel(_, l, r) => {
            collect_intrinsic_domain(l, domain);
            collect_intrinsic_domain(r, domain);
        }
        Expr::Deriv { body, .. } | Expr::Det(body) => collect_intrinsic_domain(body, domain),
        Expr::FuncCall { args, .. } => {
            for a in args {
                collect_intrinsic_domain(a, domain);
            }
        }
        Expr::Sum { lower, upper, .. } => {
            collect_intrinsic_domain(lower, domain);
            collect_intrinsic_domain(upper, domain);
        }
        _ => {}
    }
}

fn collect_pow_domain(base: &Expr, exp: &Expr, domain: &mut Domain) {
    if let Some(r) = as_exact_rat(exp) {
        if (r.is_negative() || r.is_zero()) && !base.free_symbols().is_empty() {
            domain.insert(Constraint::non_zero(base.clone()));
        }
        if r.denom().to_i64().is_some_and(|d| d % 2 == 0) && !base.free_symbols().is_empty() {
            domain.insert(Constraint::non_negative(base.clone()));
        }
    } else if !base.free_symbols().is_empty() {
        domain.insert(Constraint::positive(base.clone()));
    }
}

fn collect_func_domain(kind: FuncKind, args: &[Expr], domain: &mut Domain) {
    match (kind, args) {
        (FuncKind::Sqrt, [a]) if !a.free_symbols().is_empty() => {
            domain.insert(Constraint::non_negative(a.clone()));
        }
        (FuncKind::Root, [d, a]) if !a.free_symbols().is_empty() => {
            if as_exact_rat(d)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .is_none_or(|n| n < 2 || n % 2 == 0)
            {
                domain.insert(Constraint::non_negative(a.clone()));
            }
        }
        (FuncKind::Ln | FuncKind::Log10, [a]) if !a.free_symbols().is_empty() => {
            domain.insert(Constraint::positive(a.clone()));
        }
        (FuncKind::Log, [a, b]) => {
            if !a.free_symbols().is_empty() {
                domain.insert(Constraint::positive(a.clone()));
            }
            if !b.free_symbols().is_empty()
                && !matches!(b, Expr::Const(MathConst::E | MathConst::Pi))
            {
                domain.insert(Constraint::positive(b.clone()));
                domain.insert(Constraint::non_zero(Expr::add(vec![
                    b.clone(),
                    Expr::int(-1),
                ])));
            }
        }
        (FuncKind::Tan | FuncKind::Sec, [a]) if !a.free_symbols().is_empty() => {
            domain.insert(Constraint::non_zero(Expr::func(
                FuncKind::Cos,
                vec![a.clone()],
            )));
        }
        (FuncKind::Cot | FuncKind::Csc, [a]) if !a.free_symbols().is_empty() => {
            domain.insert(Constraint::non_zero(Expr::func(
                FuncKind::Sin,
                vec![a.clone()],
            )));
        }
        _ => {}
    }
}
