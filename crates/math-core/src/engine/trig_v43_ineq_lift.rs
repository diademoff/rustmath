//! Lifts real `t`-intervals of a single trig atom `t = f(u)` to exact
//! `PeriodicInterval`s in `x`.

#![forbid(unsafe_code)]

use crate::ast::{
    Endpoint, Expr, FuncKind, Interval, MathConst, PeriodicInterval, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::atom::AtomKind;
use super::eval_num::const_f64;
use super::ext::{
    AngleLin, diff_expr, neg_expr, period_expr, pi_expr, scale_period_to_x, shift_angle_to_x,
    slope_is_negative,
};
use crate::engine::m3_trig_eq_values::principal_angle;

pub(super) fn lift_to_periodic(
    t_ivs: &[Interval],
    kind: AtomKind,
    lin: &AngleLin,
    q1_only: bool,
    param: &SymbolId,
) -> Result<Option<Vec<PeriodicInterval>>, Unsupported> {
    if t_ivs.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let unit_pi = if q1_only || !matches!(kind, AtomKind::Tan | AtomKind::Cot) {
        2
    } else {
        1
    };
    let Some(x_period) = scale_period_to_x(unit_pi, lin) else {
        return Ok(None);
    };
    let mut u_ivs = Vec::new();
    for iv in t_ivs {
        let Some(mut pieces) = lift_one_t_interval(iv, kind, q1_only)? else {
            return Ok(None);
        };
        u_ivs.append(&mut pieces);
    }
    let merged = merge_u_intervals(u_ivs);
    let neg_slope = slope_is_negative(lin);
    let per_e = period_expr(&x_period);
    let mut out = Vec::with_capacity(merged.len());
    for (lo, hi, lc, hc) in merged {
        let (Some(xl), Some(xh)) = (shift_angle_to_x(&lo, lin), shift_angle_to_x(&hi, lin)) else {
            return Ok(None);
        };
        let (lower, upper, lower_closed, upper_closed) = if neg_slope {
            (xh, xl, hc, lc)
        } else {
            (xl, xh, lc, hc)
        };
        out.push(PeriodicInterval {
            lower,
            upper,
            lower_closed,
            upper_closed,
            period: per_e.clone(),
            param: param.clone(),
        });
    }
    Ok(Some(out))
}

type LiftedSpans = Vec<(Expr, Expr, bool, bool)>;

fn lift_one_t_interval(
    iv: &Interval,
    kind: AtomKind,
    q1_only: bool,
) -> Result<Option<LiftedSpans>, Unsupported> {
    let (lc, hc) = (iv.lower().is_inclusive(), iv.upper().is_inclusive());
    match kind {
        AtomKind::SinMinusCos | AtomKind::SinPlusCos => {
            lift_sin_pm_cos(iv, kind == AtomKind::SinPlusCos, lc, hc)
        }
        AtomKind::Sin | AtomKind::Cos => {
            let (Endpoint::Finite(le), Endpoint::Finite(he)) =
                (iv.lower().endpoint(), iv.upper().endpoint())
            else {
                return Ok(None);
            };
            let (Some(a), Some(b)) = (QuadSurd::try_from_expr(le)?, QuadSurd::try_from_expr(he)?)
            else {
                return Ok(None);
            };
            Ok(if kind == AtomKind::Sin {
                lift_sin_bounds(&a, &b, lc, hc)
            } else {
                lift_cos_bounds(&a, &b, lc, hc)
            })
        }
        AtomKind::Tan => Ok(lift_tan_cot(iv, true, q1_only)),
        AtomKind::Cot => Ok(lift_tan_cot(iv, false, q1_only)),
    }
}

fn lift_sin_pm_cos(
    iv: &Interval,
    plus: bool,
    lc: bool,
    hc: bool,
) -> Result<Option<LiftedSpans>, Unsupported> {
    let scale = QuadSurd::from_sqrt_int(&Int::from_i64(2))?;
    let (Endpoint::Finite(lo_e), Endpoint::Finite(hi_e)) =
        (iv.lower().endpoint(), iv.upper().endpoint())
    else {
        return Ok(None);
    };
    let (Some(a), Some(b)) = (
        QuadSurd::try_from_expr(lo_e)?.and_then(|v| v.checked_div(&scale).ok()),
        QuadSurd::try_from_expr(hi_e)?.and_then(|v| v.checked_div(&scale).ok()),
    ) else {
        return Ok(None);
    };
    let q = Rat::new(Int::one(), Int::from_i64(4)).map_err(|_| Unsupported::OutOfScope("rat"))?;
    let delta = if plus {
        neg_expr(pi_expr(&q))
    } else {
        pi_expr(&q)
    };
    let Some(pieces) = lift_sin_bounds(&a, &b, lc, hc) else {
        return Ok(None);
    };
    let mut out = Vec::with_capacity(pieces.len());
    for (l, h, c1, c2) in pieces {
        let nl = canon(&Expr::add(vec![l, delta.clone()]))?;
        let nh = canon(&Expr::add(vec![h, delta.clone()]))?;
        out.push((nl, nh, c1, c2));
    }
    Ok(Some(out))
}

fn lift_sin_bounds(
    a: &QuadSurd,
    b: &QuadSurd,
    lc: bool,
    hc: bool,
) -> Option<Vec<(Expr, Expr, bool, bool)>> {
    let (pi, two_pi) = (Expr::constant(MathConst::Pi), pi_expr(&Rat::from_i64(2)));
    let (one, neg1) = (
        QuadSurd::from_rat(&Rat::one()),
        QuadSurd::from_rat(&Rat::from_i64(-1)),
    );
    if *a == neg1 && *b == one && lc && hc {
        return Some(vec![(Expr::int(0), two_pi, true, true)]);
    }
    let (aa, ab) = (
        principal_angle(FuncKind::Sin, a),
        principal_angle(FuncKind::Sin, b),
    );
    let (mb, ma) = (
        canon(&diff_expr(&pi, &ab)).ok()?,
        canon(&diff_expr(&pi, &aa)).ok()?,
    );
    if *b == one && hc {
        return Some(vec![(canon(&aa).ok()?, ma, lc, lc)]);
    }
    if *a == neg1 && lc {
        return Some(vec![(
            mb,
            canon(&Expr::add(vec![two_pi, ab])).ok()?,
            hc,
            hc,
        )]);
    }
    let mut out = vec![(canon(&aa).ok()?, canon(&ab).ok()?, lc, hc)];
    if !(*a == *b && (*a == one || *a == neg1)) {
        out.push((mb, ma, hc, lc));
    }
    Some(out)
}

fn lift_cos_bounds(
    a: &QuadSurd,
    b: &QuadSurd,
    lc: bool,
    hc: bool,
) -> Option<Vec<(Expr, Expr, bool, bool)>> {
    let two_pi = pi_expr(&Rat::from_i64(2));
    let (one, neg1) = (
        QuadSurd::from_rat(&Rat::one()),
        QuadSurd::from_rat(&Rat::from_i64(-1)),
    );
    if *a == neg1 && *b == one && lc && hc {
        return Some(vec![(Expr::int(0), two_pi, true, true)]);
    }
    let (ba, bb) = (
        principal_angle(FuncKind::Cos, a),
        principal_angle(FuncKind::Cos, b),
    );
    if *b == one && hc {
        return Some(vec![(
            canon(&neg_expr(ba.clone())).ok()?,
            canon(&ba).ok()?,
            lc,
            lc,
        )]);
    }
    if *a == neg1 && lc {
        return Some(vec![(
            canon(&bb).ok()?,
            canon(&diff_expr(&two_pi, &bb)).ok()?,
            hc,
            hc,
        )]);
    }
    let mut out = vec![(canon(&bb).ok()?, canon(&ba).ok()?, hc, lc)];
    if !(*a == *b && (*a == one || *a == neg1)) {
        out.push((
            canon(&diff_expr(&two_pi, &ba)).ok()?,
            canon(&diff_expr(&two_pi, &bb)).ok()?,
            lc,
            hc,
        ));
    }
    Some(out)
}

fn lift_tan_cot(
    iv: &Interval,
    is_tan: bool,
    q1_only: bool,
) -> Option<Vec<(Expr, Expr, bool, bool)>> {
    let half_pi = Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]);
    let pi = Expr::constant(MathConst::Pi);
    let end_angle = |ep: &Endpoint| -> Option<Expr> {
        match ep {
            Endpoint::NegInf => Some(if is_tan {
                if q1_only {
                    Expr::int(0)
                } else {
                    neg_expr(half_pi.clone())
                }
            } else {
                pi.clone()
            }),
            Endpoint::PosInf => Some(if is_tan {
                half_pi.clone()
            } else {
                Expr::int(0)
            }),
            Endpoint::Finite(e) => {
                let s = QuadSurd::try_from_expr(e).ok()??;
                let fk = if is_tan { FuncKind::Tan } else { FuncKind::Cot };
                canon(&principal_angle(fk, &s)).ok()
            }
        }
    };
    let (lo, hi, lc, hc) = if is_tan {
        (
            end_angle(iv.lower().endpoint())?,
            end_angle(iv.upper().endpoint())?,
            iv.lower().is_inclusive(),
            iv.upper().is_inclusive(),
        )
    } else {
        (
            end_angle(iv.upper().endpoint())?,
            end_angle(iv.lower().endpoint())?,
            iv.upper().is_inclusive(),
            iv.lower().is_inclusive(),
        )
    };
    Some(vec![(lo, hi, lc, hc)])
}

fn merge_u_intervals(mut ivs: Vec<(Expr, Expr, bool, bool)>) -> Vec<(Expr, Expr, bool, bool)> {
    ivs.sort_by(|a, b| {
        const_f64(&a.0)
            .unwrap_or(0.0)
            .total_cmp(&const_f64(&b.0).unwrap_or(0.0))
    });
    let mut out: Vec<(Expr, Expr, bool, bool)> = Vec::new();
    for cur in ivs {
        if let Some(prev) = out.last_mut() {
            let pe = const_f64(&prev.1).unwrap_or(0.0);
            let cs = const_f64(&cur.0).unwrap_or(0.0);
            if (pe - cs).abs() < 1e-9 && (prev.3 || cur.2) {
                prev.1 = cur.1;
                prev.3 = cur.3;
                continue;
            }
        }
        out.push(cur);
    }
    out
}
