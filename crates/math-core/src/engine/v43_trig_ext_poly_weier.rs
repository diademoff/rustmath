//! Weierstrass `t = tan(u/2)` substitution and domain-checked periodic residue
//! filtering & coalescing.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::{Int, Rat};

use super::common::{
    AngleLin, EVAL_TOL, Family, PeriodUnit, flatten_add, flatten_mul, lcm_period, map_expr,
    neg_expr, period_expr, period_f64, prod_expr, sum_expr,
};
use super::eval::{eval_f64_const, eval_f64_var, guards_hold_f64, intrinsic_domain};
use super::ms_poly::{lift_trig_value, solve_ms_poly};
use super::poly::{build_angle_expr, find_base_angle};
use super::poly_sc::rewrite_trig_to_sc;
use super::poly_sub::expand_pi_shifts;
use super::poly_tan::{clear_neg_pow_in, extract_var_ms_poly};

/// Weierstrass substitution `t = tan(u/2)` with `sin u = 2t/(1+t^2)`, `cos u = (1-t^2)/(1+t^2)`.
pub(super) fn try_weierstrass_eq(diff: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let shifted = expand_pi_shifts(diff, var);
    let base = find_base_angle(&shifted, var)?;
    let u = build_angle_expr(&base, var);
    let (su, cu) = (
        Expr::func(FuncKind::Sin, vec![u.clone()]),
        Expr::func(FuncKind::Cos, vec![u.clone()]),
    );
    let rw = rewrite_trig_to_sc(&shifted, &u, &su, &cu)?;
    let t_sym = SymbolId::new("__w_tan");
    let t = Expr::Symbol(t_sym.clone());
    let den = Expr::add(vec![Expr::int(1), Expr::pow(t.clone(), Expr::int(2))]);
    let s_sub = Expr::mul(vec![
        Expr::int(2),
        t.clone(),
        Expr::pow(den.clone(), Expr::int(-1)),
    ]);
    let c_sub = Expr::mul(vec![
        Expr::add(vec![Expr::int(1), neg_expr(Expr::pow(t, Expr::int(2)))]),
        Expr::pow(den, Expr::int(-1)),
    ]);
    let in_t = map_expr(&rw, &mut |e| {
        if e == &su {
            Some(s_sub.clone())
        } else if e == &cu {
            Some(c_sub.clone())
        } else {
            None
        }
    });
    if in_t.free_symbols().contains(var) {
        return None;
    }
    let cleared = clear_neg_pow_in(&in_t, &t_sym)?;
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let half_ang = AngleLin {
        slope: match &base.slope {
            PeriodUnit::Rat(r) => PeriodUnit::Rat(r.checked_mul(&half).ok()?),
            PeriodUnit::Pi(r) => PeriodUnit::Pi(r.checked_mul(&half).ok()?),
        },
        shift: canon(&Expr::mul(vec![Expr::rat(1, 2), base.shift.clone()])).ok()?,
    };
    let roots = extract_var_ms_poly(&cleared, &t_sym)
        .and_then(|p| solve_ms_poly(&p))
        .or_else(|| solve_pi_linear_quad(&cleared, &t_sym))?;
    let mut fams = Vec::new();
    for r in roots {
        fams.extend(lift_trig_value(FuncKind::Tan, &r, &half_ang)?);
    }
    fams.extend(lift_trig_value(FuncKind::Cos, &Expr::int(0), &half_ang)?);
    Some(fams)
}

/// Handles `a*t^2 + b*t = 0` with `1/pi` coefficients.
fn solve_pi_linear_quad(expr: &Expr, sym: &SymbolId) -> Option<Vec<Expr>> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut c0, mut c1, mut c2) = (Vec::new(), Vec::new(), Vec::new());
    for term in terms {
        let mut facs = Vec::new();
        flatten_mul(&term, &mut facs);
        let (mut deg, mut rest) = (0u32, Vec::new());
        for f in facs {
            if f == Expr::Symbol(sym.clone()) {
                deg += 1;
            } else if let Expr::Pow(b, e) = &f
                && **b == Expr::Symbol(sym.clone())
                && matches!(e.as_ref(), Expr::Int(v) if v.to_i64() == Some(2))
            {
                deg += 2;
            } else if f.free_symbols().contains(sym) {
                return None;
            } else {
                rest.push(f);
            }
        }
        match deg {
            0 => c0.push(prod_expr(rest)),
            1 => c1.push(prod_expr(rest)),
            2 => c2.push(prod_expr(rest)),
            _ => return None,
        }
    }
    let (a, b, c) = (
        canon(&sum_expr(c2)).ok()?,
        canon(&sum_expr(c1)).ok()?,
        canon(&sum_expr(c0)).ok()?,
    );
    (c == Expr::int(0) && a != Expr::int(0)).then(|| {
        canon(&Expr::mul(vec![neg_expr(b), Expr::pow(a, Expr::int(-1))]))
            .ok()
            .map(|r2| vec![Expr::int(0), r2])
    })?
}

/// Filters candidate families against `eq` and all intrinsic guards, and
/// coalesces duplicate/evenly-spaced residues modulo `M = lcm(prob_per, periods)`.
pub(super) fn filter_and_dedup(
    eq: &Expr,
    var: &SymbolId,
    prob_per: &PeriodUnit,
    raw: Vec<Family>,
) -> Option<Vec<Family>> {
    let Expr::Rel(RelOp::Eq, left, right) = eq else {
        return None;
    };
    let dom = intrinsic_domain(eq);
    let mut m_per = prob_per.clone();
    for f in &raw {
        m_per = lcm_period(&m_per, &f.period)?;
    }
    let m_f64 = period_f64(&m_per)?;
    if m_f64 <= 1e-9 || m_f64 > 200.0 {
        return None;
    }
    let mut kept_pts: Vec<(Expr, f64)> = Vec::new();
    for f in raw {
        collect_valid_residues(&f, m_f64, left, right, var, &dom.constraints, &mut kept_pts)?;
    }
    kept_pts.sort_by(|a, b| a.1.total_cmp(&b.1));
    Some(coalesce_residues(kept_pts, &m_per, m_f64))
}

fn collect_valid_residues(
    f: &Family,
    m_f64: f64,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    guards: &BTreeSet<Constraint>,
    kept: &mut Vec<(Expr, f64)>,
) -> Option<()> {
    let pf = period_f64(&f.period)?;
    let reps = (m_f64 / pf).round() as i64;
    if !(1..=48).contains(&reps) {
        return None;
    }
    let bf = eval_f64_const(&f.base)?;
    for r in 0..reps {
        let pt_e = if r == 0 {
            f.base.clone()
        } else {
            canon(&Expr::add(vec![
                f.base.clone(),
                Expr::mul(vec![Expr::int(r), period_expr(&f.period)]),
            ]))
            .ok()?
        };
        let pt_f = (bf + (r as f64) * pf).rem_euclid(m_f64);
        let pt_n = if (m_f64 - pt_f).abs() < 1e-7 {
            0.0
        } else {
            pt_f
        };
        if !guards_hold_f64(guards, var, pt_n) {
            continue;
        }
        let (Some(lv), Some(rv)) = (
            eval_f64_var(left, var, pt_n),
            eval_f64_var(right, var, pt_n),
        ) else {
            continue;
        };
        if (lv - rv).abs() <= EVAL_TOL * (1.0 + lv.abs().max(rv.abs()))
            && !kept.iter().any(|(_, pv)| {
                let d = (pt_n - pv).abs();
                d < 1e-5 || (m_f64 - d).abs() < 1e-5
            })
        {
            kept.push((pt_e, pt_n));
        }
    }
    Some(())
}

fn coalesce_residues(pts: Vec<(Expr, f64)>, m_per: &PeriodUnit, m_f64: f64) -> Vec<Family> {
    let n = pts.len();
    let mut used = vec![false; n];
    let mut out = Vec::new();
    for i in 0..n {
        if used[i] {
            continue;
        }
        let mut best_d = 1usize;
        for d in [6usize, 4, 3, 2] {
            if n < d {
                continue;
            }
            let step = m_f64 / (d as f64);
            let mut idxs = vec![i];
            for k in 1..d {
                let target = (pts[i].1 + (k as f64) * step).rem_euclid(m_f64);
                if let Some(j) = (0..n).find(|&j| {
                    !used[j] && {
                        let df = (pts[j].1 - target).abs();
                        df < 1e-5 || (m_f64 - df).abs() < 1e-5
                    }
                }) {
                    idxs.push(j);
                }
            }
            if idxs.len() == d {
                idxs.into_iter().for_each(|j| used[j] = true);
                best_d = d;
                break;
            }
        }
        used[i] = true;
        let per = div_period(m_per, best_d as i64).unwrap_or_else(|| m_per.clone());
        out.push(Family {
            base: pts[i].0.clone(),
            period: per,
        });
    }
    out
}

fn div_period(p: &PeriodUnit, d: i64) -> Option<PeriodUnit> {
    let dr = Rat::from_i64(d);
    Some(match p {
        PeriodUnit::Pi(r) => PeriodUnit::Pi(r.checked_div(&dr).ok()?),
        PeriodUnit::Rat(r) => PeriodUnit::Rat(r.checked_div(&dr).ok()?),
    })
}
