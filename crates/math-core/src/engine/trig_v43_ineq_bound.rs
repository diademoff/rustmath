//! Route 5A: boundedness contradictions (`NoSolution`) and unique-vertex
//! extrema locks (`[x0, x0]`).

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Expr, FuncKind, Interval, MethodId, RelOp, Report, Solution, SymbolId,
};
use crate::canon::canon;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::eval_num::{const_f64, flatten_mul};
use super::ext::{finalize_direct, rat_expr};

/// Route 5A: certified boundedness contradiction (`NoSolution`) or unique-vertex lock (`[x0, x0]`).
pub(super) fn try_bounded_ineq(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Solution, Report)> {
    if let (Some((l_lo, l_hi)), Some((r_lo, r_hi))) =
        (expr_f64_range(left, var), expr_f64_range(right, var))
    {
        let empty = match op {
            RelOp::Le => l_lo > r_hi + 1e-6,
            RelOp::Lt => l_lo >= r_hi - 1e-9,
            RelOp::Ge => l_hi < r_lo - 1e-6,
            RelOp::Gt => l_hi <= r_lo + 1e-9,
            _ => false,
        };
        if empty {
            return finalize_direct(
                input,
                var,
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                },
                "trig_bounded_contradiction",
                MethodId::InequalityTranscendental,
            );
        }
    }
    try_unique_vertex_lock(input, op, left, right, var)
}

fn try_unique_vertex_lock(
    input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Solution, Report)> {
    let (prod_e, rhs_e) = match op {
        RelOp::Ge => (left, right),
        RelOp::Le => (right, left),
        _ => return None,
    };
    let rhs_r = crate::canon::eval::as_rat(&canon(rhs_e).ok()?)?;
    let exp = i32::try_from(
        rhs_r
            .is_integer()
            .then(|| rhs_r.numer().to_i64())
            .flatten()?,
    )
    .ok()?;
    let (trig_sq, arg, base_r) = parse_trig_sq_times_log(prod_e)?;
    if base_r <= Rat::one() || !rhs_r.is_positive() {
        return None;
    }
    let p = UniPoly::from_expr(arg, var).ok()??;
    if p.degree() != Some(2) || !p.coeff(2).is_negative() {
        return None;
    }
    let x0 = p
        .coeff(1)
        .neg_val()
        .checked_div(&p.coeff(2).checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?;
    if p.eval_rat(&x0).ok()? != base_r.checked_pow(exp).ok()? {
        return None;
    }
    let x0_e = rat_expr(&x0);
    let t_at = canon(&crate::verify::domain_check_substitute(trig_sq, var, &x0_e)).ok()?;
    if t_at != Expr::int(1) {
        return None;
    }
    finalize_direct(
        input,
        var,
        Answer::IntervalSet {
            var: var.clone(),
            intervals: vec![Interval::point(x0_e)],
        },
        "trig_bounded_extrema_lock",
        MethodId::InequalityTranscendental,
    )
}

fn parse_trig_sq_times_log(prod: &Expr) -> Option<(&Expr, &Expr, Rat)> {
    let mut fs = Vec::new();
    flatten_mul(prod, &mut fs);
    if fs.len() != 2 {
        return None;
    }
    let is_sq = |e: &Expr| {
        matches!(e, Expr::Pow(b, p) if **p == Expr::int(2)
            && matches!(b.as_ref(), Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len() == 1))
    };
    let (trig_sq, log_f) = if is_sq(fs[0]) {
        (fs[0], fs[1])
    } else if is_sq(fs[1]) {
        (fs[1], fs[0])
    } else {
        return None;
    };
    let (arg, base_r) = match log_f {
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => (&a[0], Rat::from_i64(10)),
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            (&a[0], crate::canon::eval::as_rat(&canon(&a[1]).ok()?)?)
        }
        _ => return None,
    };
    Some((trig_sq, arg, base_r))
}

fn expr_f64_range(expr: &Expr, var: &SymbolId) -> Option<(f64, f64)> {
    if !expr.free_symbols().contains(var) {
        let v = const_f64(expr)?;
        return Some((v, v));
    }
    match expr {
        Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len() == 1 => Some((-1.0, 1.0)),
        Expr::Add(xs) => xs.iter().try_fold((0.0, 0.0), |(lo, hi), x| {
            let (a, b) = expr_f64_range(x, var)?;
            Some((lo + a, hi + b))
        }),
        Expr::Mul(xs) => xs.iter().try_fold((1.0, 1.0), |(lo, hi), x| {
            let (a, b) = expr_f64_range(x, var)?;
            if (lo == 0.0 && hi == 0.0) || (a == 0.0 && b == 0.0) {
                return Some((0.0, 0.0));
            }
            let ps = [lo * a, lo * b, hi * a, hi * b];
            let mn = ps.iter().copied().fold(f64::INFINITY, f64::min);
            let mx = ps.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            (!mn.is_nan() && !mx.is_nan()).then_some((mn, mx))
        }),
        Expr::Pow(b, e) => range_pow_f64(b, e, var),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let (lo, hi) = expr_f64_range(&a[0], var)?;
            (hi >= 0.0).then(|| (lo.max(0.0).sqrt(), hi.sqrt()))
        }
        Expr::Func(FuncKind::Root, a)
            if a.len() == 2
                && crate::canon::eval::as_int(&a[0]).and_then(Int::to_i64) == Some(3) =>
        {
            let (lo, hi) = expr_f64_range(&a[1], var)?;
            Some((lo.cbrt(), hi.cbrt()))
        }
        _ => None,
    }
}

fn range_pow_f64(b: &Expr, e: &Expr, var: &SymbolId) -> Option<(f64, f64)> {
    if crate::canon::eval::as_int(e).and_then(Int::to_i64) == Some(2) {
        return Some((0.0, f64::INFINITY));
    }
    let bv = const_f64(b)?;
    let (elo, ehi) = expr_f64_range(e, var)?;
    (bv > 1.0).then(|| {
        let lo = if elo.is_finite() { bv.powf(elo) } else { 0.0 };
        let hi = if ehi.is_finite() {
            bv.powf(ehi)
        } else {
            f64::INFINITY
        };
        (lo, hi)
    })
}
