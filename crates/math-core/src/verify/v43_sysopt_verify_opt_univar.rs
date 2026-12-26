//! Independent TCB verifier for O1 (trig+linear) and O2 (convex radical) optimization.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::{numeric_eval, trig_v43_interval_verify};
use super::common::{v_cmp, v_const_eq, v_const_rat, v_func_args, v_probe_1d_opt, v_sub_one};
use super::opt_v::VOptKind;

pub(super) fn check_trig_linear_opt(problem: &Expr, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = problem
    else {
        return false;
    };
    let Some(kind) = VOptKind::from_name(name.as_str()) else {
        return false;
    };
    let ([spec, obj], [w_arg]) = (args.as_slice(), step_args) else {
        return false;
    };
    let Some((var, lo, hi)) = parse_closed_spec_v(spec) else {
        return false;
    };
    let Some((alpha, s2, c2, freq)) = extract_trig_sq_v(obj, &var) else {
        return false;
    };
    let (val, witness) = if kind.is_arg() {
        (w_arg, claimed)
    } else {
        (claimed, w_arg)
    };
    if v_cmp(witness, &lo).is_none_or(|o| o == Ordering::Less)
        || v_cmp(witness, &hi).is_none_or(|o| o == Ordering::Greater)
        || !v_const_eq(&v_sub_one(obj, &var, witness), val)
    {
        return false;
    }
    let Some((two_f, rhs_sin)) = trig_lin_sin_target_v(&alpha, &s2, &c2, &freq) else {
        return false;
    };
    let Some(mut cands) = v_sin_roots_in_closed(&two_f, &rhs_sin, &lo, &hi) else {
        return false;
    };
    cands.push(lo.clone());
    cands.push(hi.clone());
    verify_trig_cands_v(kind, obj, &var, &cands, &lo, &hi, val)
}

fn trig_lin_sin_target_v(
    alpha: &QuadSurd,
    s2: &QuadSurd,
    c2: &QuadSurd,
    freq: &Rat,
) -> Option<(Rat, QuadSurd)> {
    let a_sin2k = s2
        .checked_sub(c2)
        .ok()?
        .checked_mul(&QuadSurd::from_rat(freq))
        .ok()?;
    if a_sin2k.is_zero() {
        return None;
    }
    let rhs_sin = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(alpha)
        .ok()?
        .checked_div(&a_sin2k)
        .ok()?;
    Some((freq.checked_mul(&Rat::from_i64(2)).ok()?, rhs_sin))
}

fn verify_trig_cands_v(
    kind: VOptKind,
    obj: &Expr,
    var: &SymbolId,
    cands: &[Expr],
    lo: &Expr,
    hi: &Expr,
    val: &Expr,
) -> bool {
    let mut best_count = 0usize;
    for pt in cands {
        let Some(ord) = v_cmp(&v_sub_one(obj, var, pt), val) else {
            return false;
        };
        if (kind.is_min() && ord == Ordering::Less) || (!kind.is_min() && ord == Ordering::Greater)
        {
            return false;
        }
        if ord == Ordering::Equal {
            best_count += 1;
        }
    }
    if kind.is_arg() && best_count != 1 {
        return false;
    }
    let (Some(lo_f), Some(hi_f), Some(val_f)) = (
        numeric_eval::numeric_value(lo),
        numeric_eval::numeric_value(hi),
        numeric_eval::numeric_value(val),
    ) else {
        return false;
    };
    v_probe_1d_opt(obj, var, lo_f, hi_f, kind.is_min(), val_f)
}

fn parse_closed_spec_v(spec: &Expr) -> Option<(SymbolId, Expr, Expr)> {
    if let Some([Expr::Symbol(v), set_e]) = v_func_args(spec, "set_in", 2)
        && let Some([lo, hi]) = v_func_args(set_e, "interval_cc", 2)
    {
        return Some((v.clone(), lo.clone(), hi.clone()));
    }
    if let Expr::Rel(RelOp::Le, l, hi) = spec
        && let Expr::Rel(RelOp::Le, lo, mid) = l.as_ref()
        && let Expr::Symbol(v) = mid.as_ref()
    {
        return Some((v.clone(), lo.as_ref().clone(), hi.as_ref().clone()));
    }
    None
}

fn extract_trig_sq_v(expr: &Expr, var: &SymbolId) -> Option<(QuadSurd, QuadSurd, QuadSurd, Rat)> {
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let z = QuadSurd::from_rat(&Rat::zero());
    let (mut alpha, mut s2, mut c2, mut freq) = (z.clone(), z.clone(), z, None);
    for t in terms {
        if t.free_symbols().is_empty() {
            QuadSurd::try_from_expr(t).ok()??;
            continue;
        }
        if let Some(c) = match_lin_surd_v(t, var) {
            alpha = alpha.checked_add(&c).ok()?;
            continue;
        }
        let (is_sin, f, c) = match_trig_sq_v(t, var)?;
        if let Some(p) = &freq {
            if p != &f {
                return None;
            }
        } else {
            freq = Some(f);
        }
        if is_sin {
            s2 = s2.checked_add(&c).ok()?;
        } else {
            c2 = c2.checked_add(&c).ok()?;
        }
    }
    Some((alpha, s2, c2, freq?))
}

fn match_lin_surd_v(t: &Expr, var: &SymbolId) -> Option<QuadSurd> {
    if t == &Expr::Symbol(var.clone()) {
        return Some(QuadSurd::from_rat(&Rat::one()));
    }
    let Expr::Mul(xs) = t else {
        return None;
    };
    let (mut seen, mut c) = (false, QuadSurd::from_rat(&Rat::one()));
    for x in xs {
        if x == &Expr::Symbol(var.clone()) && !seen {
            seen = true;
        } else if x.free_symbols().is_empty() {
            c = c.checked_mul(&QuadSurd::try_from_expr(x).ok()??).ok()?;
        } else {
            return None;
        }
    }
    seen.then_some(c)
}

fn match_trig_sq_v(t: &Expr, var: &SymbolId) -> Option<(bool, Rat, QuadSurd)> {
    let (coeff, core) = match t {
        Expr::Mul(xs) => {
            let (mut c, mut f) = (QuadSurd::from_rat(&Rat::one()), None);
            for x in xs {
                if x.free_symbols().is_empty() {
                    c = c.checked_mul(&QuadSurd::try_from_expr(x).ok()??).ok()?;
                } else if f.is_none() {
                    f = Some(x);
                } else {
                    return None;
                }
            }
            (c, f?)
        }
        other => (QuadSurd::from_rat(&Rat::one()), other),
    };
    let Expr::Pow(base, exp) = core else {
        return None;
    };
    if v_const_rat(exp) != Some(Rat::from_i64(2)) {
        return None;
    }
    let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = base.as_ref() else {
        return None;
    };
    let [arg] = a.as_slice() else {
        return None;
    };
    let p = UniPoly::from_expr(arg, var).ok()??;
    if p.degree() != Some(1) || !p.coeff(0).is_zero() || !p.coeff(1).is_positive() {
        return None;
    }
    Some((*k == FuncKind::Sin, p.coeff(1), coeff))
}

fn v_sin_roots_in_closed(freq: &Rat, rhs: &QuadSurd, lo: &Expr, hi: &Expr) -> Option<Vec<Expr>> {
    let bases = v_special_sin_angles_pi(rhs)?;
    let (a0, a1) = trig_v43_interval_verify::as_pi_linear(lo)?;
    let (b0, b1) = trig_v43_interval_verify::as_pi_linear(hi)?;
    if !a0.is_zero() || !b0.is_zero() {
        return None;
    }
    let period = Rat::from_i64(2).checked_div(freq).ok()?;
    let mut out = Vec::new();
    for base in bases {
        let bd = base.checked_div(freq).ok()?;
        for k in -8i64..=8i64 {
            let cand = bd
                .checked_add(&period.checked_mul(&Rat::from_i64(k)).ok()?)
                .ok()?;
            if cand >= a1 && cand <= b1 {
                out.push(trig_v43_interval_verify::pi_mul(cand));
            }
        }
    }
    Some(out)
}

fn v_special_sin_angles_pi(rhs: &QuadSurd) -> Option<Vec<Rat>> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let s2 = QuadSurd::from_sqrt_int(&Int::from_i64(2)).ok()?;
    let s3 = QuadSurd::from_sqrt_int(&Int::from_i64(3)).ok()?;
    let m1 = QuadSurd::from_rat(&Rat::from_i64(-1));
    let hs = QuadSurd::from_rat(&half);
    let table: [(QuadSurd, &[i64], i64); 9] = [
        (QuadSurd::from_rat(&Rat::zero()), &[0, 1], 1),
        (hs.clone(), &[1, 5], 6),
        (hs.checked_mul(&m1).ok()?, &[-1, -5], 6),
        (s2.checked_mul(&hs).ok()?, &[1, 3], 4),
        (
            s2.checked_mul(&hs).ok()?.checked_mul(&m1).ok()?,
            &[-1, -3],
            4,
        ),
        (s3.checked_mul(&hs).ok()?, &[1, 2], 3),
        (
            s3.checked_mul(&hs).ok()?.checked_mul(&m1).ok()?,
            &[-1, -2],
            3,
        ),
        (QuadSurd::from_rat(&Rat::one()), &[1], 2),
        (m1, &[-1], 2),
    ];
    for (tgt, nums, den) in table {
        if *rhs == tgt {
            return nums
                .iter()
                .map(|&n| Rat::new(Int::from_i64(n), Int::from_i64(den)).ok())
                .collect();
        }
    }
    None
}

pub(super) fn check_convex_sqrt_opt(problem: &Expr, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = problem
    else {
        return false;
    };
    let Some(kind) = VOptKind::from_name(name.as_str()) else {
        return false;
    };
    let ([spec, obj], [w_arg]) = (args.as_slice(), step_args) else {
        return false;
    };
    let Some(var) = parse_r_spec_v(spec) else {
        return false;
    };
    let Some((a, qpoly, b)) = extract_convex_sqrt_v(obj, &var) else {
        return false;
    };
    if !convex_sqrt_convex_v(&a, &qpoly, &b, kind.is_min()) {
        return false;
    }
    let (val, witness) = if kind.is_arg() {
        (w_arg, claimed)
    } else {
        (claimed, w_arg)
    };
    if !v_const_eq(&v_sub_one(obj, &var, witness), val) {
        return false;
    }
    let Ok(df) = super::super::diff::differentiate(obj, &var) else {
        return false;
    };
    v_const_eq(&v_sub_one(&df, &var, witness), &Expr::int(0))
}

fn convex_sqrt_convex_v(a: &Rat, qpoly: &UniPoly, b: &Rat, is_min: bool) -> bool {
    let (p, q, r) = (qpoly.coeff(2), qpoly.coeff(1), qpoly.coeff(0));
    if is_min != a.is_positive() || !p.is_positive() {
        return false;
    }
    let d_pos = Rat::from_i64(4)
        .checked_mul(&p)
        .and_then(|v| v.checked_mul(&r))
        .and_then(|v| q.checked_mul(&q).and_then(|q2| v.checked_sub(&q2)))
        .ok();
    let gap = a
        .checked_mul(a)
        .and_then(|a2| a2.checked_mul(&p))
        .and_then(|ap| b.checked_mul(b).and_then(|b2| ap.checked_sub(&b2)))
        .ok();
    d_pos.is_some_and(|v| v.is_positive()) && gap.is_some_and(|v| v.is_positive())
}

fn parse_r_spec_v(spec: &Expr) -> Option<SymbolId> {
    if let Expr::Symbol(v) = spec {
        return Some(v.clone());
    }
    if let Some([Expr::Symbol(v), s]) = v_func_args(spec, "set_in", 2)
        && v_func_args(s, "set_R", 1).is_some()
    {
        return Some(v.clone());
    }
    None
}

fn extract_convex_sqrt_v(expr: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly, Rat)> {
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut rad_part, mut lin_terms) = (None, Vec::new());
    for t in terms {
        if let Some((a, poly)) = match_sqrt_quad_v(t, var) {
            if rad_part.is_some() {
                return None;
            }
            rad_part = Some((a, poly));
        } else {
            lin_terms.push(t.clone());
        }
    }
    let (a, qpoly) = rad_part?;
    let lin = if lin_terms.is_empty() {
        UniPoly::zero()
    } else {
        UniPoly::from_expr(&Expr::add(lin_terms), var).ok()??
    };
    (lin.degree().is_none_or(|d| d <= 1)).then_some((a, qpoly, lin.coeff(1)))
}

fn match_sqrt_quad_v(term: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly)> {
    let (coeff, inner) = match term {
        Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 => (Rat::one(), &xs[0]),
        Expr::Mul(xs) => {
            let (mut c, mut rad) = (Rat::one(), None);
            for x in xs {
                if let Expr::Func(FuncKind::Sqrt, a) = x
                    && a.len() == 1
                    && rad.is_none()
                {
                    rad = Some(&a[0]);
                } else {
                    c = c.checked_mul(&v_const_rat(x)?).ok()?;
                }
            }
            (c, rad?)
        }
        _ => return None,
    };
    let poly = UniPoly::from_expr(inner, var).ok()??;
    (poly.degree() == Some(2)).then_some((coeff, poly))
}
