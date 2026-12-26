//! Route 5B: bounded-domain mixed `sqrt(P(x)) * T(x) op 0` and
//! `T(x) / sqrt(P(x)) op 0` inequalities.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Bound, Expr, FuncKind, Interval, MethodId, Opts, PeriodicInterval, RelOp,
    Report, Solution, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::poly::unipoly::UniPoly;

use super::cell::{PT_TOL, solve_periodic_raw};
use super::eval_num::{const_f64, flatten_mul, has_var_trig};
use super::ext::finalize_direct;
use crate::engine::ineq_extra::{flip_op, roots_of, sorted_roots};

/// Route 5B: bounded-domain mixed `sqrt(P(x)) * T(x) op 0` or `T(x) / sqrt(P(x)) op 0`.
pub(super) fn try_bounded_mixed(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    _opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (prod, eff_op) = if *right == Expr::int(0) {
        (left, op)
    } else if *left == Expr::int(0) {
        (right, flip_op(op))
    } else {
        return Ok(None);
    };
    let Some((rad_p, in_denom, trig_e)) = split_sqrt_poly_and_trig(prod, var)? else {
        return Ok(None);
    };
    let Some((box_lo, box_hi, lo_e, hi_e)) = bounded_positive_box(&rad_p)? else {
        return Ok(None);
    };
    let norm_trig = normalize_sqrt_double_cos(&trig_e);
    let trig_rel = Expr::rel(eff_op, norm_trig.clone(), Expr::int(0));
    let Some(p_ivs) = solve_periodic_raw(&trig_rel, eff_op, &norm_trig, &Expr::int(0), var) else {
        return Ok(None);
    };
    let inc_ends = !in_denom && matches!(eff_op, RelOp::Le | RelOp::Ge);
    let clamped = clamp_periodic_to_box(
        &p_ivs,
        (box_lo, box_hi),
        (&lo_e, &hi_e),
        !in_denom,
        inc_ends,
    )?;
    let ans = if clamped.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::IntervalSet {
            var: var.clone(),
            intervals: clamped,
        }
    };
    Ok(finalize_direct(
        input,
        var,
        ans,
        "trig_v43_bounded_mixed",
        MethodId::InequalityTranscendental,
    ))
}

fn split_sqrt_poly_and_trig(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<(UniPoly, bool, Expr)>, Unsupported> {
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    if fs.len() < 2 {
        return Ok(None);
    }
    let (mut rad_part, mut rest) = (None, Vec::new());
    for f in fs {
        let (inner, denom) = match f {
            Expr::Pow(b, e) if **e == Expr::int(-1) => (b.as_ref(), true),
            other => (other, false),
        };
        if rad_part.is_none()
            && let Expr::Func(FuncKind::Sqrt, a) = inner
            && a.len() == 1
            && !has_var_trig(&a[0], var)
            && let Some(p) = UniPoly::from_expr(&a[0], var)?
            && p.degree() == Some(2)
        {
            rad_part = Some((p, denom));
            continue;
        }
        rest.push(f.clone());
    }
    let Some((p, denom)) = rad_part else {
        return Ok(None);
    };
    let trig = if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::mul(rest)
    };
    Ok(has_var_trig(&trig, var).then_some((p, denom, trig)))
}

fn bounded_positive_box(p: &UniPoly) -> Result<Option<(f64, f64, Expr, Expr)>, Unsupported> {
    if !p.coeff(2).is_negative() {
        return Ok(None);
    }
    let rs = sorted_roots(roots_of(p)?)?;
    if rs.len() != 2 {
        return Ok(None);
    }
    let (le, he) = (rs[0].to_expr(), rs[1].to_expr());
    let (Some(lv), Some(hv)) = (const_f64(&le), const_f64(&he)) else {
        return Ok(None);
    };
    Ok(Some((lv, hv, le, he)))
}

/// Rewrites `sqrt(1 + cos(2u)) -> sqrt(2)*|cos(u)|` and `sqrt(1 - cos(2u)) -> sqrt(2)*|sin(u)|`.
fn normalize_sqrt_double_cos(e: &Expr) -> Expr {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            if let Some((is_plus, u)) = match_one_pm_cos2(&a[0]) {
                let fk = if is_plus {
                    FuncKind::Cos
                } else {
                    FuncKind::Sin
                };
                return Expr::mul(vec![
                    Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]),
                    Expr::func(FuncKind::Abs, vec![Expr::func(fk, vec![u])]),
                ]);
            }
            e.clone()
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(normalize_sqrt_double_cos).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(normalize_sqrt_double_cos).collect()),
        Expr::Pow(b, p) => Expr::pow(normalize_sqrt_double_cos(b), normalize_sqrt_double_cos(p)),
        _ => e.clone(),
    }
}

fn match_one_pm_cos2(e: &Expr) -> Option<(bool, Expr)> {
    let Expr::Add(xs) = e else {
        return None;
    };
    if xs.len() != 2 {
        return None;
    }
    let (mut has_1, mut cos_part) = (false, None);
    for x in xs {
        if *x == Expr::int(1) {
            has_1 = true;
        } else if let Expr::Func(FuncKind::Cos, a) = x
            && a.len() == 1
        {
            cos_part = Some((
                true,
                canon(&Expr::mul(vec![Expr::rat(1, 2), a[0].clone()])).ok()?,
            ));
        } else if let Expr::Mul(ms) = x
            && ms.len() == 2
            && (ms[0] == Expr::int(-1) || ms[1] == Expr::int(-1))
        {
            let other = if ms[0] == Expr::int(-1) {
                &ms[1]
            } else {
                &ms[0]
            };
            if let Expr::Func(FuncKind::Cos, a) = other
                && a.len() == 1
            {
                cos_part = Some((
                    false,
                    canon(&Expr::mul(vec![Expr::rat(1, 2), a[0].clone()])).ok()?,
                ));
            }
        }
    }
    has_1.then_some(cos_part?)
}

type RawClamped = (f64, f64, Expr, Expr, bool, bool);

fn clamp_periodic_to_box(
    p_ivs: &[PeriodicInterval],
    box_f64: (f64, f64),
    box_expr: (&Expr, &Expr),
    box_closed: bool,
    include_zero_ends: bool,
) -> Result<Vec<Interval>, Unsupported> {
    let mut raw: Vec<RawClamped> = Vec::new();
    for iv in p_ivs {
        clamp_one_periodic(iv, box_f64, box_expr, box_closed, &mut raw)?;
    }
    if include_zero_ends {
        raw.push((
            box_f64.0,
            box_f64.0,
            box_expr.0.clone(),
            box_expr.0.clone(),
            true,
            true,
        ));
        raw.push((
            box_f64.1,
            box_f64.1,
            box_expr.1.clone(),
            box_expr.1.clone(),
            true,
            true,
        ));
    }
    merge_clamped(raw)
}

fn clamp_one_periodic(
    iv: &PeriodicInterval,
    box_f64: (f64, f64),
    box_expr: (&Expr, &Expr),
    box_closed: bool,
    raw: &mut Vec<RawClamped>,
) -> Result<(), Unsupported> {
    let (Some(lv), Some(hv), Some(pv)) = (
        const_f64(&iv.lower),
        const_f64(&iv.upper),
        const_f64(&iv.period),
    ) else {
        return Err(Unsupported::OutOfScope("unorderable_periodic_bound"));
    };
    let k0 = ((box_f64.0 - hv) / pv).floor() as i64 - 1;
    let k1 = ((box_f64.1 - lv) / pv).ceil() as i64 + 1;
    for k in k0..=k1 {
        let (sl, sh) = (lv + (k as f64) * pv, hv + (k as f64) * pv);
        if sh < box_f64.0 - PT_TOL || sl > box_f64.1 + PT_TOL {
            continue;
        }
        let (cl_v, cl_e, cl_c) = clamp_lo(
            sl,
            shift_ep(&iv.lower, &iv.period, k),
            iv.lower_closed,
            box_f64.0,
            box_expr.0,
            box_closed,
        );
        let (ch_v, ch_e, ch_c) = clamp_hi(
            sh,
            shift_ep(&iv.upper, &iv.period, k),
            iv.upper_closed,
            box_f64.1,
            box_expr.1,
            box_closed,
        );
        if cl_v < ch_v - PT_TOL || ((cl_v - ch_v).abs() <= PT_TOL && cl_c && ch_c) {
            raw.push((cl_v, ch_v, cl_e, ch_e, cl_c, ch_c));
        }
    }
    Ok(())
}

fn shift_ep(e: &Expr, per: &Expr, k: i64) -> Expr {
    if k == 0 {
        return e.clone();
    }
    let raw = Expr::add(vec![e.clone(), Expr::mul(vec![per.clone(), Expr::int(k)])]);
    canon(&raw).unwrap_or(raw)
}

fn clamp_lo(v: f64, e: Expr, c: bool, b: f64, be: &Expr, bc: bool) -> (f64, Expr, bool) {
    if v < b - PT_TOL {
        (b, be.clone(), bc)
    } else if (v - b).abs() <= PT_TOL {
        (b, be.clone(), bc && c)
    } else {
        (v, e, c)
    }
}

fn clamp_hi(v: f64, e: Expr, c: bool, b: f64, be: &Expr, bc: bool) -> (f64, Expr, bool) {
    if v > b + PT_TOL {
        (b, be.clone(), bc)
    } else if (v - b).abs() <= PT_TOL {
        (b, be.clone(), bc && c)
    } else {
        (v, e, c)
    }
}

fn merge_clamped(mut raw: Vec<RawClamped>) -> Result<Vec<Interval>, Unsupported> {
    raw.sort_by(|a, b| a.0.total_cmp(&b.0).then_with(|| a.1.total_cmp(&b.1)));
    let mut merged: Vec<RawClamped> = Vec::new();
    for cur in raw {
        if let Some(prev) = merged.last_mut()
            && (cur.0 < prev.1 - PT_TOL || ((cur.0 - prev.1).abs() <= PT_TOL && (prev.5 || cur.4)))
        {
            if cur.1 > prev.1 + PT_TOL {
                prev.1 = cur.1;
                prev.3 = cur.3;
                prev.5 = cur.5;
            } else if (cur.1 - prev.1).abs() <= PT_TOL {
                prev.5 |= cur.5;
            }
            continue;
        }
        merged.push(cur);
    }
    merged
        .into_iter()
        .map(|(_, _, le, he, lc, hc)| {
            let lb = if lc {
                Bound::closed(le)
            } else {
                Bound::open(le)
            };
            let hb = if hc {
                Bound::closed(he)
            } else {
                Bound::open(he)
            };
            Interval::new(lb, hb)
        })
        .collect()
}
