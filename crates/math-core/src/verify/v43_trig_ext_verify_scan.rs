//! Independent TCB function evaluation, guard checking, domain-boundary
//! bisection, golden-section extrema search, and dense 2048-cell scanner.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId};

use super::util::{EQ_TOL, POLE_TOL, tcb_eval_env, tcb_eval_var};

const NONNEG_TOL: f64 = 1e-9;

pub(super) fn tcb_eval_fn(
    k: FuncKind,
    args: &[Expr],
    env: &BTreeMap<SymbolId, f64>,
    depth: usize,
) -> Option<f64> {
    let vals: Vec<f64> = args
        .iter()
        .map(|a| tcb_eval_env(a, env, depth))
        .collect::<Option<_>>()?;
    let u = *vals.first()?;
    eval_trig_u(k, u).or_else(|| eval_other_u(k, &vals, u))
}

fn eval_trig_u(k: FuncKind, u: f64) -> Option<f64> {
    match k {
        FuncKind::Sin => Some(u.sin()),
        FuncKind::Cos => Some(u.cos()),
        FuncKind::Tan => (u.cos().abs() > POLE_TOL).then(|| u.sin() / u.cos()),
        FuncKind::Cot => (u.sin().abs() > POLE_TOL).then(|| u.cos() / u.sin()),
        FuncKind::Sec => (u.cos().abs() > POLE_TOL).then(|| 1.0 / u.cos()),
        FuncKind::Csc => (u.sin().abs() > POLE_TOL).then(|| 1.0 / u.sin()),
        FuncKind::Asin => (-1.0 - POLE_TOL..=1.0 + POLE_TOL)
            .contains(&u)
            .then(|| u.clamp(-1.0, 1.0).asin()),
        FuncKind::Acos => (-1.0 - POLE_TOL..=1.0 + POLE_TOL)
            .contains(&u)
            .then(|| u.clamp(-1.0, 1.0).acos()),
        FuncKind::Atan => Some(u.atan()),
        FuncKind::Acot => Some(core::f64::consts::FRAC_PI_2 - u.atan()),
        _ => None,
    }
}

fn eval_other_u(k: FuncKind, vals: &[f64], u: f64) -> Option<f64> {
    match k {
        FuncKind::Sqrt => (u >= -NONNEG_TOL).then(|| if u <= 1e-12 { 0.0 } else { u.sqrt() }),
        FuncKind::Abs => Some(u.abs()),
        FuncKind::Ln => (u > POLE_TOL).then(|| u.ln()),
        FuncKind::Log10 => (u > POLE_TOL).then(|| u.log10()),
        FuncKind::Log => {
            let b = *vals.get(1)?;
            (u > POLE_TOL && b > POLE_TOL && (b - 1.0).abs() > POLE_TOL).then(|| u.ln() / b.ln())
        }
        FuncKind::Root => {
            let rad = *vals.get(1)?;
            let deg = u.round() as i64;
            if deg < 2 || (u - deg as f64).abs() > POLE_TOL {
                return None;
            }
            if deg % 2 == 0 {
                (rad >= -NONNEG_TOL).then(|| rad.max(0.0).powf(1.0 / deg as f64))
            } else if rad < 0.0 {
                Some(-(-rad).powf(1.0 / deg as f64))
            } else {
                Some(rad.powf(1.0 / deg as f64))
            }
        }
        _ => None,
    }
}

pub(super) fn tcb_holds_f64(op: RelOp, l: f64, r: f64, tol: f64) -> bool {
    match op {
        RelOp::Lt => l < r - tol,
        RelOp::Le => l <= r + tol,
        RelOp::Gt => l > r + tol,
        RelOp::Ge => l >= r - tol,
        RelOp::Eq => (l - r).abs() <= tol,
        RelOp::Neq => (l - r).abs() > tol,
    }
}

pub(super) fn tcb_guards_hold(guards: &BTreeSet<Constraint>, var: &SymbolId, x: f64) -> bool {
    let mut env = BTreeMap::new();
    env.insert(var.clone(), x);
    tcb_guards_hold_env(guards, &env)
}

pub(super) fn tcb_guards_hold_env(
    guards: &BTreeSet<Constraint>,
    env: &BTreeMap<SymbolId, f64>,
) -> bool {
    guards.iter().all(|g| match g {
        Constraint::NonZero(e) => tcb_eval_env(e, env, 0).is_some_and(|v| v.abs() > POLE_TOL),
        Constraint::NonNegative(e) => tcb_eval_env(e, env, 0).is_some_and(|v| v >= -NONNEG_TOL),
        Constraint::Positive(e) => tcb_eval_env(e, env, 0).is_some_and(|v| v > POLE_TOL),
        Constraint::Negative(e) => tcb_eval_env(e, env, 0).is_some_and(|v| v < -POLE_TOL),
        Constraint::Zero(e) => tcb_eval_env(e, env, 0).is_some_and(|v| v.abs() <= EQ_TOL),
    })
}

/// Dense 2048-cell scan + sign-change bisection + domain-boundary bisection +
/// golden-section minimum refinement + special-point probe returning all valid
/// real roots of `eqs` + `side_ineqs` in `[lo, hi]`.
pub(super) fn tcb_scan_roots(
    eqs: &[&Expr],
    side_ineqs: &[&Expr],
    guards: &BTreeSet<Constraint>,
    var: &SymbolId,
    lo: f64,
    hi: f64,
) -> Option<Vec<f64>> {
    let Expr::Rel(RelOp::Eq, l0, r0) = *eqs.first()? else {
        return None;
    };
    let n = 2048usize;
    let h = (hi - lo) / n as f64;
    let f = |x: f64| -> Option<f64> { Some(tcb_eval_var(l0, var, x)? - tcb_eval_var(r0, var, x)?) };
    let mut found: Vec<f64> = Vec::new();
    for i in 0..n {
        let (a, b) = (lo + i as f64 * h, lo + (i + 1) as f64 * h);
        let cand = match (f(a), f(b)) {
            (Some(fa), Some(_)) if fa.abs() < 1e-6 => Some(a),
            (Some(fa), Some(fb)) if fa * fb < 0.0 && (fb - fa).abs() < 1e4 => {
                bisect_root(&f, a, b, fa)
            }
            (Some(_), Some(_)) => golden_min_zero(&f, a, b),
            (Some(_), None) => bisect_domain_boundary(&f, a, b, true),
            (None, Some(_)) => bisect_domain_boundary(&f, a, b, false),
            (None, None) => None,
        };
        if let Some(x) = cand {
            push_if_root(x, (lo, hi), eqs, side_ineqs, guards, var, &mut found);
        }
    }
    for x in probe_special_pts(lo, hi) {
        push_if_root(x, (lo, hi), eqs, side_ineqs, guards, var, &mut found);
    }
    Some(found)
}

fn push_if_root(
    x: f64,
    bounds: (f64, f64),
    eqs: &[&Expr],
    side_ineqs: &[&Expr],
    guards: &BTreeSet<Constraint>,
    var: &SymbolId,
    found: &mut Vec<f64>,
) {
    if x >= bounds.0 - 1e-8
        && x <= bounds.1 + 1e-8
        && tcb_point_satisfies(eqs, side_ineqs, guards, var, x)
        && !found.iter().any(|&p| (p - x).abs() < 1e-4)
    {
        found.push(x);
    }
}

fn bisect_domain_boundary(
    f: &impl Fn(f64) -> Option<f64>,
    mut a: f64,
    mut b: f64,
    a_def: bool,
) -> Option<f64> {
    let mut best = if a_def { a } else { b };
    for _ in 0..52 {
        let m = 0.5 * (a + b);
        let m_def = f(m).is_some();
        if m_def {
            best = m;
        }
        if m_def == a_def {
            a = m;
        } else {
            b = m;
        }
    }
    f(best).is_some().then_some(best)
}

fn bisect_root(
    f: &impl Fn(f64) -> Option<f64>,
    mut a: f64,
    mut b: f64,
    mut fa: f64,
) -> Option<f64> {
    for _ in 0..48 {
        let m = 0.5 * (a + b);
        let fm = f(m)?;
        if fm.abs() < 1e-12 {
            return Some(m);
        }
        if fa * fm <= 0.0 {
            b = m;
        } else {
            a = m;
            fa = fm;
        }
    }
    Some(0.5 * (a + b))
}

fn golden_min_zero(f: &impl Fn(f64) -> Option<f64>, mut a: f64, mut b: f64) -> Option<f64> {
    let phi = 0.618_033_988_749_894_9;
    let (mut c, mut d) = (b - phi * (b - a), a + phi * (b - a));
    let (mut fc, mut fd) = (f(c)?.abs(), f(d)?.abs());
    if fc.min(fd) > 0.25 {
        return None;
    }
    for _ in 0..42 {
        if fc < fd {
            b = d;
            d = c;
            fd = fc;
            c = b - phi * (b - a);
            fc = f(c)?.abs();
        } else {
            a = c;
            c = d;
            fc = fd;
            d = a + phi * (b - a);
            fd = f(d)?.abs();
        }
    }
    let m = 0.5 * (a + b);
    (f(m)?.abs() < 1e-6).then_some(m)
}

fn golden_max_pt(g: &impl Fn(f64) -> Option<f64>, mut a: f64, mut b: f64) -> Option<f64> {
    let phi = 0.618_033_988_749_894_9;
    let (mut c, mut d) = (b - phi * (b - a), a + phi * (b - a));
    let (mut gc, mut gd) = (g(c)?, g(d)?);
    for _ in 0..42 {
        if gc > gd {
            b = d;
            d = c;
            gd = gc;
            c = b - phi * (b - a);
            gc = g(c)?;
        } else {
            a = c;
            c = d;
            gc = gd;
            d = a + phi * (b - a);
            gd = g(d)?;
        }
    }
    Some(0.5 * (a + b))
}

fn probe_special_pts(lo: f64, hi: f64) -> Vec<f64> {
    let mut pts = Vec::new();
    if hi - lo > 200.0 || hi < lo {
        return pts;
    }
    let h_lo = (lo * 2.0).ceil() as i64;
    let h_hi = (hi * 2.0).floor() as i64;
    for k in h_lo..=h_hi {
        pts.push(k as f64 * 0.5);
    }
    let step = core::f64::consts::PI / 12.0;
    let p_lo = (lo / step).ceil() as i64;
    let p_hi = (hi / step).floor() as i64;
    for k in p_lo..=p_hi {
        pts.push(k as f64 * step);
    }
    pts
}

/// Returns `true` if ANY guarded real point in `[lo, hi]` outside `excl` satisfies
/// the inequality `l op r`, checking grid cells, golden-section local maxima,
/// domain-boundary transitions, and special rational/pi-grid points.
pub(super) fn tcb_ineq_holds_outside(
    rel: (RelOp, &Expr, &Expr),
    guards: &BTreeSet<Constraint>,
    var: &SymbolId,
    bounds: (f64, f64),
    excl: &[(f64, f64)],
) -> bool {
    let (op, l, r) = rel;
    let (lo, hi) = bounds;
    let strict = matches!(op, RelOp::Lt | RelOp::Gt);
    let g = |x: f64| -> Option<f64> {
        let (lv, rv) = (tcb_eval_var(l, var, x)?, tcb_eval_var(r, var, x)?);
        Some(match op {
            RelOp::Gt | RelOp::Ge => lv - rv,
            RelOp::Lt | RelOp::Le => rv - lv,
            _ => return None,
        })
    };
    let in_excl = |x: f64| excl.iter().any(|&(a, b)| x >= a - 2e-3 && x <= b + 2e-3);
    let sat = |x: f64| -> bool {
        !in_excl(x)
            && tcb_guards_hold(guards, var, x)
            && g(x).is_some_and(|v| if strict { v > 1e-9 } else { v >= -1e-6 })
    };
    let n = 2048usize;
    let h = (hi - lo) / n as f64;
    for i in 0..n {
        let (a, b) = (lo + i as f64 * h, lo + (i + 1) as f64 * h);
        if sat(a) || sat(b) {
            return true;
        }
        match (g(a), g(b)) {
            (Some(ga), Some(gb)) if ga.max(gb) > -0.5 => {
                if golden_max_pt(&g, a, b).is_some_and(sat) {
                    return true;
                }
            }
            (Some(_), None) if bisect_domain_boundary(&g, a, b, true).is_some_and(sat) => {
                return true;
            }
            (None, Some(_)) if bisect_domain_boundary(&g, a, b, false).is_some_and(sat) => {
                return true;
            }
            _ => {}
        }
    }
    probe_special_pts(lo, hi).into_iter().any(sat)
}

pub(super) fn tcb_point_satisfies(
    eqs: &[&Expr],
    ineqs: &[&Expr],
    guards: &BTreeSet<Constraint>,
    var: &SymbolId,
    x: f64,
) -> bool {
    if !tcb_guards_hold(guards, var, x) {
        return false;
    }
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = *eq else {
            return false;
        };
        let (Some(lv), Some(rv)) = (tcb_eval_var(l, var, x), tcb_eval_var(r, var, x)) else {
            return false;
        };
        if (lv - rv).abs() > EQ_TOL * (1.0 + lv.abs().max(rv.abs())) {
            return false;
        }
    }
    for ineq in ineqs {
        let Expr::Rel(op, l, r) = *ineq else {
            return false;
        };
        let (Some(lv), Some(rv)) = (tcb_eval_var(l, var, x), tcb_eval_var(r, var, x)) else {
            return false;
        };
        let tol = if matches!(op, RelOp::Lt | RelOp::Gt | RelOp::Neq) {
            POLE_TOL
        } else {
            EQ_TOL
        };
        if !tcb_holds_f64(*op, lv, rv, tol) {
            return false;
        }
    }
    true
}
