//! Independent TCB envelope derivations for logarithmic and exponential
//! guarded trigonometric equations.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};

use super::{contains_log, flatten_mul_refs, has_var_exp, is_zero_const};

/// Derives a pure trig superset branch from a logarithmic trig equation.
pub(super) fn derive_log_env(l: &Expr, r: &Expr) -> Option<Vec<Expr>> {
    if !contains_log(l) && !contains_log(r) {
        return None;
    }
    if let Some((el, er)) = super::super::log_eq_reduce_verify::exponentiate_same_base_tcb(l, r) {
        let (cl, cr) = cancel_common_add(&el, &er);
        return Some(vec![Expr::rel(RelOp::Eq, cl, cr)]);
    }
    let arg = |e: &Expr| match e {
        Expr::Func(FuncKind::Sqrt, sa) => match sa.first()? {
            Expr::Func(FuncKind::Ln | FuncKind::Log10, a) if a.len() == 1 => Some(a[0].clone()),
            Expr::Func(FuncKind::Log, a) if a.len() == 2 => Some(a[0].clone()),
            _ => None,
        },
        _ => None,
    };
    if let Some(Expr::Add(xs)) = is_zero_const(r)
        .then_some(l)
        .or_else(|| is_zero_const(l).then_some(r))
        && let [a, b] = xs.as_slice()
        && let (Some(aa), Some(_)) = (arg(a), arg(b))
    {
        return Some(vec![Expr::rel(RelOp::Eq, aa, Expr::int(1))]);
    }
    let strip = |e: &Expr| -> (Expr, bool) {
        fn w(e: &Expr, ch: &mut bool) -> Expr {
            match e {
                Expr::Func(FuncKind::Log, a)
                    if a.len() == 2
                        && super::super::trig_equiv::equivalent(&a[0], &Expr::int(1)) =>
                {
                    *ch = true;
                    Expr::int(0)
                }
                Expr::Func(FuncKind::Ln | FuncKind::Log10, a)
                    if a.len() == 1
                        && super::super::trig_equiv::equivalent(&a[0], &Expr::int(1)) =>
                {
                    *ch = true;
                    Expr::int(0)
                }
                Expr::Add(xs) => Expr::add(xs.iter().map(|x| w(x, ch)).collect()),
                o => o.clone(),
            }
        }
        let mut ch = false;
        (w(e, &mut ch), ch)
    };
    let ((nl, c1), (nr, c2)) = (strip(l), strip(r));
    ((c1 || c2) && !contains_log(&nl) && !contains_log(&nr))
        .then(|| vec![Expr::rel(RelOp::Eq, nl, nr)])
}

/// Derives a pure trig superset branch from an exponential trig equation.
pub(super) fn derive_exp_env(
    l: &Expr,
    r: &Expr,
    wit: Option<&Expr>,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    if !has_var_exp(l, var) && !has_var_exp(r, var) {
        return None;
    }
    let Some(Expr::Rel(RelOp::Eq, wl, wr)) = wit else {
        return exp_same_sign_empty(l, r)
            .then(|| vec![Expr::rel(RelOp::Eq, Expr::int(1), Expr::int(0))]);
    };
    for mode in [0u8, 1, 2] {
        let (rl, rr) = if mode == 0 {
            (l.clone(), r.clone())
        } else {
            (rw_exp(l, mode == 1)?, rw_exp(r, mode == 1)?)
        };
        if super::super::exp_subst_verify::check_exp_subst_step(&rl, &rr, wl, wr, var).is_none() {
            return Some(vec![Expr::rel(
                RelOp::Eq,
                wl.as_ref().clone(),
                wr.as_ref().clone(),
            )]);
        }
    }
    None
}

fn exp_same_sign_empty(l: &Expr, r: &Expr) -> bool {
    fn flat(e: &Expr, s: i8, out: &mut Vec<(i8, Expr)>) {
        match e {
            Expr::Add(xs) => xs.iter().for_each(|x| flat(x, s, out)),
            o => out.push((s, o.clone())),
        }
    }
    let mut terms = Vec::new();
    flat(l, 1, &mut terms);
    flat(r, -1, &mut terms);
    let mut sign: Option<Ordering> = None;
    for (s, term) in terms {
        let mut fs = Vec::new();
        flatten_mul_refs(&term, &mut fs);
        let mut cur = if s > 0 {
            Ordering::Greater
        } else {
            Ordering::Less
        };
        for f in fs {
            if let Some(v) = super::super::exact_eval::constant_expr_value(f)
                && let Ok(o) = v.sign_real()
            {
                match o {
                    Ordering::Equal => return false,
                    Ordering::Less => cur = cur.reverse(),
                    Ordering::Greater => {}
                }
            } else if let Expr::Pow(b, _) = f
                && b.free_symbols().is_empty()
                && super::super::exact_eval::constant_expr_value(b).and_then(|v| v.sign_real().ok())
                    == Some(Ordering::Greater)
            {
            } else {
                return false;
            }
        }
        if sign.is_some_and(|prev| prev != cur) {
            return false;
        }
        sign = Some(cur);
    }
    sign.is_some()
}

fn rw_trig_exp(e: &Expr, ts: bool) -> Expr {
    let sq = |k: FuncKind, u: Expr| Expr::pow(Expr::func(k, vec![u]), Expr::int(2));
    match e {
        Expr::Pow(b, p) if matches!(p.as_ref(), Expr::Int(v) if v.to_i64() == Some(2)) => {
            match b.as_ref() {
                Expr::Func(FuncKind::Cos, a) if a.len() == 1 && ts => Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-1), sq(FuncKind::Sin, a[0].clone())]),
                ]),
                Expr::Func(FuncKind::Sin, a) if a.len() == 1 && !ts => Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-1), sq(FuncKind::Cos, a[0].clone())]),
                ]),
                _ => e.clone(),
            }
        }
        Expr::Func(FuncKind::Cos, a) if a.len() == 1 => match &a[0] {
            Expr::Mul(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
                (Expr::Int(v), h) | (h, Expr::Int(v)) if v.to_i64() == Some(2) => {
                    if ts {
                        Expr::add(vec![
                            Expr::int(1),
                            Expr::mul(vec![Expr::int(-2), sq(FuncKind::Sin, h.clone())]),
                        ])
                    } else {
                        Expr::add(vec![
                            Expr::mul(vec![Expr::int(2), sq(FuncKind::Cos, h.clone())]),
                            Expr::int(-1),
                        ])
                    }
                }
                _ => e.clone(),
            },
            _ => e.clone(),
        },
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| rw_trig_exp(x, ts)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| rw_trig_exp(x, ts)).collect()),
        o => o.clone(),
    }
}

fn rw_exp(e: &Expr, ts: bool) -> Option<Expr> {
    match e {
        Expr::Pow(b, p) if b.free_symbols().is_empty() => {
            let np = rw_trig_exp(p, ts);
            super::super::trig_equiv::equivalent(p, &np).then(|| Expr::pow(b.as_ref().clone(), np))
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| rw_exp(x, ts))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| rw_exp(x, ts))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        o => Some(o.clone()),
    }
}

fn cancel_common_add(l: &Expr, r: &Expr) -> (Expr, Expr) {
    fn flat<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
        match e {
            Expr::Add(xs) => xs.iter().for_each(|x| flat(x, out)),
            o => out.push(o),
        }
    }
    let (mut ls, mut rs) = (Vec::new(), Vec::new());
    flat(l, &mut ls);
    flat(r, &mut rs);
    let (mut lo, mut ro): (Vec<Expr>, Vec<Expr>) = (
        ls.into_iter().cloned().collect(),
        rs.into_iter().cloned().collect(),
    );
    let mut i = 0;
    while i < lo.len() {
        let k = super::super::trig_equiv_angles::normalize_key_expr(&lo[i]);
        if let Some(j) = ro
            .iter()
            .position(|e| super::super::trig_equiv_angles::normalize_key_expr(e) == k)
        {
            lo.remove(i);
            ro.remove(j);
        } else {
            i += 1;
        }
    }
    let sum = |mut xs: Vec<Expr>| match xs.len() {
        0 => Expr::int(0),
        1 => xs.remove(0),
        _ => Expr::add(xs),
    };
    (sum(lo), sum(ro))
}
