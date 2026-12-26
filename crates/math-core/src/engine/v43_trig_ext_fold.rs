//! Constant trigonometric, inverse-trigonometric, nested-radical, and
//! power-log expression folding helpers.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::super::m3_trig_steps::substitute_table_leaves;
use super::common::{neg_expr, pi_multiple};
use super::ms::{ms_from_expr, ms_sqrt_quad, ms_to_quad};

/// Folds symbol-free trig (mod `2*pi`, `pi/12` grid), inverse-trig,
/// trig-of-inv-trig, nested-surd, and `b^(log(a, c))` nodes.
pub(super) fn fold_trig_consts(expr: &Expr) -> Expr {
    fold_depth(expr, 0)
}

fn fold_depth(expr: &Expr, depth: usize) -> Expr {
    if depth > 48 {
        return expr.clone();
    }
    let next = depth + 1;
    let built = match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| fold_depth(x, next)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| fold_depth(x, next)).collect()),
        Expr::Pow(b, e) => Expr::pow(fold_depth(b, next), fold_depth(e, next)),
        Expr::Func(k, a) => Expr::func(*k, a.iter().map(|x| fold_depth(x, next)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, fold_depth(l, next), fold_depth(r, next)),
        Expr::System(xs) => Expr::system(xs.iter().map(|x| fold_depth(x, next)).collect()),
        other => other.clone(),
    };
    if !built.free_symbols().is_empty() {
        return built;
    }
    if let Some(ev) = fold_const_special(&built) {
        return canon(&ev).unwrap_or(ev);
    }
    let sub = substitute_table_leaves(&built)
        .ok()
        .flatten()
        .unwrap_or(built);
    canon(&sub).unwrap_or(sub)
}

fn fold_const_special(e: &Expr) -> Option<Expr> {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let q = ms_from_expr(&a[0], 0).and_then(|m| ms_to_quad(&m))?;
            (!q.b().is_zero())
                .then(|| ms_sqrt_quad(&q))?
                .map(|s| s.to_expr())
        }
        Expr::Pow(b, ex) => fold_pow_log(b, ex),
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot), a)
            if a.len() == 1 =>
        {
            if let Expr::Func(inner, ia) = &a[0]
                && ia.len() == 1
                && let Some(val) = fold_trig_of_inv(*k, *inner, &ia[0])
            {
                return Some(val);
            }
            fold_exact_pi_trig(*k, &a[0])
        }
        _ => None,
    }
}

/// Folds `b^(log(a, c))` when `b` and `c` are rational powers of the same base (e.g. `2^(log(3, sqrt(2))) = 9`).
fn fold_pow_log(b: &Expr, ex: &Expr) -> Option<Expr> {
    let Expr::Func(FuncKind::Log, a) = ex else {
        return None;
    };
    if a.len() != 2 {
        return None;
    }
    let (arg, base) = (&a[0], &a[1]);
    if base == b {
        return Some(arg.clone());
    }
    if let Expr::Func(FuncKind::Sqrt, sa) = base
        && sa.len() == 1
        && sa[0] == *b
    {
        return Some(Expr::pow(arg.clone(), Expr::int(2)));
    }
    if let Expr::Func(FuncKind::Sqrt, sb) = b
        && sb.len() == 1
        && sb[0] == *base
    {
        return Some(Expr::func(FuncKind::Sqrt, vec![arg.clone()]));
    }
    None
}

/// Folds `sin/cos/tan/cot(r * pi)` on the full `pi/12` grid after reducing `r mod 2`.
fn fold_exact_pi_trig(k: FuncKind, arg: &Expr) -> Option<Expr> {
    let r = pi_multiple(arg)?;
    let twelve = Rat::from_i64(12);
    let m_rat = r.checked_mul(&twelve).ok()?;
    if !m_rat.is_integer() {
        return None;
    }
    let n = m_rat.numer().to_i64()?.rem_euclid(24);
    let (s, c) = unit_circle_pi12(n)?;
    match k {
        FuncKind::Sin => Some(s),
        FuncKind::Cos => Some(c),
        FuncKind::Tan => {
            (c != Expr::int(0)).then(|| Expr::mul(vec![s, Expr::pow(c, Expr::int(-1))]))
        }
        FuncKind::Cot => {
            (s != Expr::int(0)).then(|| Expr::mul(vec![c, Expr::pow(s, Expr::int(-1))]))
        }
        _ => None,
    }
}

fn unit_circle_pi12(n: i64) -> Option<(Expr, Expr)> {
    let (q_s, q_c, idx) = match n {
        0..=6 => (1, 1, n),
        7..=12 => (1, -1, 12 - n),
        13..=18 => (-1, -1, n - 12),
        19..=23 => (-1, 1, 24 - n),
        _ => return None,
    };
    let sq = |d: i64| Expr::func(FuncKind::Sqrt, vec![Expr::int(d)]);
    let (s_mag, c_mag) = match idx {
        0 => (Expr::int(0), Expr::int(1)),
        1 => (
            Expr::mul(vec![
                Expr::rat(1, 4),
                Expr::add(vec![sq(6), neg_expr(sq(2))]),
            ]),
            Expr::mul(vec![Expr::rat(1, 4), Expr::add(vec![sq(6), sq(2)])]),
        ),
        2 => (Expr::rat(1, 2), Expr::mul(vec![Expr::rat(1, 2), sq(3)])),
        3 => (
            Expr::mul(vec![Expr::rat(1, 2), sq(2)]),
            Expr::mul(vec![Expr::rat(1, 2), sq(2)]),
        ),
        4 => (Expr::mul(vec![Expr::rat(1, 2), sq(3)]), Expr::rat(1, 2)),
        5 => (
            Expr::mul(vec![Expr::rat(1, 4), Expr::add(vec![sq(6), sq(2)])]),
            Expr::mul(vec![
                Expr::rat(1, 4),
                Expr::add(vec![sq(6), neg_expr(sq(2))]),
            ]),
        ),
        6 => (Expr::int(1), Expr::int(0)),
        _ => return None,
    };
    let sign = |sg: i64, e: Expr| {
        if sg < 0 && e != Expr::int(0) {
            neg_expr(e)
        } else {
            e
        }
    };
    Some((sign(q_s, s_mag), sign(q_c, c_mag)))
}

fn fold_trig_of_inv(outer: FuncKind, inner: FuncKind, arg: &Expr) -> Option<Expr> {
    let q = QuadSurd::try_from_expr(&canon(arg).ok()?).ok()??;
    let one = QuadSurd::from_rat(&Rat::one());
    let q2 = q.checked_mul(&q).ok()?;
    match (outer, inner) {
        (FuncKind::Cos, FuncKind::Atan) => {
            let den = ms_sqrt_quad(&one.checked_add(&q2).ok()?)?;
            Some(one.checked_div(&den).ok()?.to_expr())
        }
        (FuncKind::Sin, FuncKind::Atan) => {
            let den = ms_sqrt_quad(&one.checked_add(&q2).ok()?)?;
            Some(q.checked_div(&den).ok()?.to_expr())
        }
        (FuncKind::Cos, FuncKind::Asin) | (FuncKind::Sin, FuncKind::Acos) => {
            Some(ms_sqrt_quad(&one.checked_sub(&q2).ok()?)?.to_expr())
        }
        _ => None,
    }
}

/// Simplifies `sin(asin(u)) -> u`, `cos(acos(u)) -> u`, `cos(u) + 2*sin^2(u/2) -> 1`.
pub(super) fn simplify_trig_identities(expr: &Expr) -> Expr {
    let mut cur = super::common::map_expr(expr, &mut |e| match e {
        Expr::Func(FuncKind::Sin, a) if a.len() == 1 => match &a[0] {
            Expr::Func(FuncKind::Asin, ia) if ia.len() == 1 => Some(ia[0].clone()),
            _ => None,
        },
        Expr::Func(FuncKind::Cos, a) if a.len() == 1 => match &a[0] {
            Expr::Func(FuncKind::Acos, ia) if ia.len() == 1 => Some(ia[0].clone()),
            _ => None,
        },
        _ => None,
    });
    cur = super::common::map_expr(&cur, &mut rewrite_cos_plus_two_sin_sq);
    cur
}

fn rewrite_cos_plus_two_sin_sq(e: &Expr) -> Option<Expr> {
    let Expr::Add(xs) = e else { return None };
    if xs.len() < 2 {
        return None;
    }
    for i in 0..xs.len() {
        let Expr::Func(FuncKind::Cos, ca) = &xs[i] else {
            continue;
        };
        if ca.len() != 1 {
            continue;
        }
        let half_u = canon(&Expr::mul(vec![Expr::rat(1, 2), ca[0].clone()])).ok()?;
        let target = canon(&Expr::mul(vec![
            Expr::int(2),
            Expr::pow(Expr::func(FuncKind::Sin, vec![half_u]), Expr::int(2)),
        ]))
        .ok()?;
        if let Some(j) = xs
            .iter()
            .position(|x| canon(x).ok() == Some(target.clone()))
            && j != i
        {
            let mut rest: Vec<Expr> = xs
                .iter()
                .enumerate()
                .filter(|&(idx, _)| idx != i && idx != j)
                .map(|(_, x)| x.clone())
                .collect();
            rest.push(Expr::int(1));
            return Some(super::common::sum_expr(rest));
        }
    }
    None
}
