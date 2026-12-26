//! 1-var optimization solvers: trig+linear on closed intervals (O1) and convex radical (O2).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, MethodId, RelOp, Report, Solution, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::build_expr_sol;
use super::common::{clean, const_rat, exact_cmp, exact_eq, func_args, rat_expr, sub_one};
use super::opt::OptKind;

/// O1: 1-var `alpha*x + c0 + c1*sin^2(kx) + c2*cos^2(kx)` on `[lo, hi]`.
pub(super) fn try_solve_trig_linear_opt(input: &Expr) -> Option<(Solution, Report)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    let [spec, obj] = args.as_slice() else {
        return None;
    };
    let (var, lo, hi) = parse_closed_interval_spec(spec)?;
    let (alpha, c_sin2, c_cos2, freq) = extract_linear_trig_sq(obj, &var)?;
    let a_sin2k = c_sin2
        .checked_sub(&c_cos2)
        .ok()?
        .checked_mul(&QuadSurd::from_rat(&freq))
        .ok()?;
    if a_sin2k.is_zero() {
        return None;
    }
    let neg_alpha = QuadSurd::from_rat(&Rat::zero()).checked_sub(&alpha).ok()?;
    let rhs_sin = neg_alpha.checked_div(&a_sin2k).ok()?;
    let two_freq = freq.checked_mul(&Rat::from_i64(2)).ok()?;
    let mut cands = vec![lo.clone(), hi.clone()];
    cands.extend(sin_roots_in_closed(&two_freq, &rhs_sin, &lo, &hi)?);
    pick_best_1d(input, kind, &var, obj, &cands)
}

pub(super) fn parse_closed_interval_spec(spec: &Expr) -> Option<(SymbolId, Expr, Expr)> {
    if let Some([Expr::Symbol(v), set_e]) = func_args(spec, "set_in", 2)
        && let Some([lo, hi]) = func_args(set_e, "interval_cc", 2)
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

fn extract_linear_trig_sq(
    expr: &Expr,
    var: &SymbolId,
) -> Option<(QuadSurd, QuadSurd, QuadSurd, Rat)> {
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let z = QuadSurd::from_rat(&Rat::zero());
    let (mut alpha, mut s2, mut c2) = (z.clone(), z.clone(), z);
    let mut freq: Option<Rat> = None;
    for t in terms {
        if t.free_symbols().is_empty() {
            QuadSurd::try_from_expr(t).ok()??;
            continue;
        }
        if let Some(c) = match_linear_var_surd(t, var) {
            alpha = alpha.checked_add(&c).ok()?;
            continue;
        }
        let (is_sin, f, c) = match_trig_sq_term(t, var)?;
        if let Some(prev) = &freq {
            if prev != &f {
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

fn match_linear_var_surd(term: &Expr, var: &SymbolId) -> Option<QuadSurd> {
    if term == &Expr::Symbol(var.clone()) {
        return Some(QuadSurd::from_rat(&Rat::one()));
    }
    let Expr::Mul(xs) = term else {
        return None;
    };
    let mut seen = false;
    let mut coeff = QuadSurd::from_rat(&Rat::one());
    for x in xs {
        if x == &Expr::Symbol(var.clone()) && !seen {
            seen = true;
        } else if x.free_symbols().is_empty() {
            coeff = coeff.checked_mul(&QuadSurd::try_from_expr(x).ok()??).ok()?;
        } else {
            return None;
        }
    }
    seen.then_some(coeff)
}

fn match_trig_sq_term(term: &Expr, var: &SymbolId) -> Option<(bool, Rat, QuadSurd)> {
    let (coeff, core) = match term {
        Expr::Mul(xs) => {
            let mut c = QuadSurd::from_rat(&Rat::one());
            let mut found = None;
            for x in xs {
                if x.free_symbols().is_empty() {
                    c = c.checked_mul(&QuadSurd::try_from_expr(x).ok()??).ok()?;
                } else if found.is_none() {
                    found = Some(x);
                } else {
                    return None;
                }
            }
            (c, found?)
        }
        other => (QuadSurd::from_rat(&Rat::one()), other),
    };
    let Expr::Pow(base, exp) = core else {
        return None;
    };
    if const_rat(exp) != Some(Rat::from_i64(2)) {
        return None;
    }
    let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), args) = base.as_ref() else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    let p = UniPoly::from_expr(arg, var).ok()??;
    if p.degree() != Some(1) || !p.coeff(0).is_zero() || !p.coeff(1).is_positive() {
        return None;
    }
    Some((*k == FuncKind::Sin, p.coeff(1), coeff))
}

fn special_sin_angles_pi(val: &QuadSurd) -> Option<Vec<Rat>> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let sqrt2 = QuadSurd::from_sqrt_int(&Int::from_i64(2)).ok()?;
    let sqrt3 = QuadSurd::from_sqrt_int(&Int::from_i64(3)).ok()?;
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let half_s = QuadSurd::from_rat(&half);
    let table: [(QuadSurd, &[i64], i64); 9] = [
        (QuadSurd::from_rat(&Rat::zero()), &[0, 1], 1),
        (half_s.clone(), &[1, 5], 6),
        (half_s.checked_mul(&neg_one).ok()?, &[-1, -5], 6),
        (sqrt2.checked_mul(&half_s).ok()?, &[1, 3], 4),
        (
            sqrt2
                .checked_mul(&half_s)
                .ok()?
                .checked_mul(&neg_one)
                .ok()?,
            &[-1, -3],
            4,
        ),
        (sqrt3.checked_mul(&half_s).ok()?, &[1, 2], 3),
        (
            sqrt3
                .checked_mul(&half_s)
                .ok()?
                .checked_mul(&neg_one)
                .ok()?,
            &[-1, -2],
            3,
        ),
        (QuadSurd::from_rat(&Rat::one()), &[1], 2),
        (neg_one, &[-1], 2),
    ];
    for (target, nums, den) in table {
        if *val == target {
            return nums
                .iter()
                .map(|&n| Rat::new(Int::from_i64(n), Int::from_i64(den)).ok())
                .collect();
        }
    }
    None
}

fn sin_roots_in_closed(freq: &Rat, rhs: &QuadSurd, lo: &Expr, hi: &Expr) -> Option<Vec<Expr>> {
    let bases = special_sin_angles_pi(rhs)?;
    let (a0, a1) = as_pi_linear_opt(lo)?;
    let (b0, b1) = as_pi_linear_opt(hi)?;
    if !a0.is_zero() || !b0.is_zero() {
        return None;
    }
    let period = Rat::from_i64(2).checked_div(freq).ok()?;
    let mut out = Vec::new();
    for base in bases {
        let b_div = base.checked_div(freq).ok()?;
        for k in -8i64..=8i64 {
            let cand = b_div
                .checked_add(&period.checked_mul(&Rat::from_i64(k)).ok()?)
                .ok()?;
            if cand >= a1 && cand <= b1 {
                out.push(clean(&pi_mul_opt(&cand)));
            }
        }
    }
    Some(out)
}

fn as_pi_linear_opt(e: &Expr) -> Option<(Rat, Rat)> {
    let pi_s = SymbolId::new("__pi_opt");
    fn repl_pi(e: &Expr, s: &SymbolId) -> Expr {
        match e {
            Expr::Const(MathConst::Pi) => Expr::Symbol(s.clone()),
            Expr::Add(xs) => Expr::add(xs.iter().map(|c| repl_pi(c, s)).collect()),
            Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| repl_pi(c, s)).collect()),
            Expr::Pow(b, ex) => Expr::pow(repl_pi(b, s), repl_pi(ex, s)),
            _ => e.clone(),
        }
    }
    let up = UniPoly::from_expr(&repl_pi(e, &pi_s), &pi_s).ok()??;
    up.degree()
        .is_none_or(|d| d <= 1)
        .then(|| (up.coeff(0), up.coeff(1)))
}

fn pi_mul_opt(c: &Rat) -> Expr {
    if c.is_zero() {
        Expr::int(0)
    } else if c.is_one() {
        Expr::Const(MathConst::Pi)
    } else {
        Expr::mul(vec![rat_expr(c), Expr::Const(MathConst::Pi)])
    }
}

fn pick_best_1d(
    input: &Expr,
    kind: OptKind,
    var: &SymbolId,
    obj: &Expr,
    cands: &[Expr],
) -> Option<(Solution, Report)> {
    let mut best_pt: Option<Expr> = None;
    let mut best_val: Option<Expr> = None;
    let mut best_pts: Vec<Expr> = Vec::new();
    for pt in cands {
        let val = clean(&sub_one(obj, var, pt));
        match &best_val {
            None => {
                best_val = Some(val);
                best_pt = Some(pt.clone());
                best_pts = vec![pt.clone()];
            }
            Some(bv) => {
                let ord = exact_cmp(&val, bv)?;
                let better = (kind.is_min() && ord == Ordering::Less)
                    || (!kind.is_min() && ord == Ordering::Greater);
                if better {
                    best_val = Some(val);
                    best_pt = Some(pt.clone());
                    best_pts = vec![pt.clone()];
                } else if ord == Ordering::Equal && !best_pts.iter().any(|p| exact_eq(p, pt)) {
                    best_pts.push(pt.clone());
                }
            }
        }
    }
    let (bv, bp) = (best_val?, best_pt?);
    if kind.is_arg() && best_pts.len() != 1 {
        return None;
    }
    let (claimed, wit) = if kind.is_arg() { (bp, bv) } else { (bv, bp) };
    build_expr_sol(
        input,
        claimed,
        vec![wit],
        "param_v43_sys_deriv_expr",
        MethodId::FunctionAnalyze,
    )
}

/// O2: 1-var convex radical `a*sqrt(p*x^2 + q*x + r) + b*x + c` on `R`.
pub(super) fn try_solve_convex_sqrt_opt(input: &Expr) -> Option<(Solution, Report)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    let [spec, obj] = args.as_slice() else {
        return None;
    };
    let var = parse_all_reals_spec(spec)?;
    let (a, p, q, r, b, _c) = extract_convex_sqrt_form(obj, &var)?;
    if kind.is_min() != a.is_positive() || !p.is_positive() {
        return None;
    }
    let x_star = convex_sqrt_crit_point(&a, &p, &q, &r, &b)?;
    let v_star = clean(&sub_one(obj, &var, &x_star));
    let (claimed, wit) = if kind.is_arg() {
        (x_star, v_star)
    } else {
        (v_star, x_star)
    };
    build_expr_sol(
        input,
        claimed,
        vec![wit],
        "param_v43_sys_deriv_expr",
        MethodId::FunctionAnalyze,
    )
}

fn convex_sqrt_crit_point(a: &Rat, p: &Rat, q: &Rat, r: &Rat, b: &Rat) -> Option<Expr> {
    let four = Rat::from_i64(4);
    let two = Rat::from_i64(2);
    let d_pos = four
        .checked_mul(p)
        .ok()?
        .checked_mul(r)
        .ok()?
        .checked_sub(&q.checked_mul(q).ok()?)
        .ok()?;
    let gap = a
        .checked_mul(a)
        .ok()?
        .checked_mul(p)
        .ok()?
        .checked_sub(&b.checked_mul(b).ok()?)
        .ok()?;
    if !d_pos.is_positive() || !gap.is_positive() {
        return None;
    }
    let den = four
        .checked_mul(p)
        .ok()?
        .checked_mul(p)
        .ok()?
        .checked_mul(&gap)
        .ok()?;
    let t_sq = b
        .checked_mul(b)
        .ok()?
        .checked_mul(&d_pos)
        .ok()?
        .checked_div(&den)
        .ok()?;
    let t_abs = QuadSurd::from_sqrt_rat(&t_sq).ok()?;
    let t_signed = if a.checked_mul(b).ok()?.is_positive() {
        QuadSurd::from_rat(&Rat::zero()).checked_sub(&t_abs).ok()?
    } else {
        t_abs
    };
    let shift = q.neg_val().checked_div(&two.checked_mul(p).ok()?).ok()?;
    Some(clean(
        &t_signed
            .checked_add(&QuadSurd::from_rat(&shift))
            .ok()?
            .to_expr(),
    ))
}

fn parse_all_reals_spec(spec: &Expr) -> Option<SymbolId> {
    match spec {
        Expr::Symbol(v) => Some(v.clone()),
        _ => match func_args(spec, "set_in", 2)? {
            [Expr::Symbol(v), s] if func_args(s, "set_R", 1).is_some() => Some(v.clone()),
            _ => None,
        },
    }
}

fn extract_convex_sqrt_form(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Rat, Rat, Rat, Rat)> {
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut rad_part: Option<(Rat, UniPoly)> = None;
    let mut lin_terms = Vec::new();
    for t in terms {
        if let Some((a, poly)) = match_scaled_sqrt_quad(t, var) {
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
    lin.degree().is_none_or(|d| d <= 1).then(|| {
        (
            a,
            qpoly.coeff(2),
            qpoly.coeff(1),
            qpoly.coeff(0),
            lin.coeff(1),
            lin.coeff(0),
        )
    })
}

fn match_scaled_sqrt_quad(term: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly)> {
    let (coeff, inner) = match term {
        Expr::Func(FuncKind::Sqrt, xs) if xs.len() == 1 => (Rat::one(), &xs[0]),
        Expr::Mul(xs) => {
            let mut c = Rat::one();
            let mut rad = None;
            for x in xs {
                if let Expr::Func(FuncKind::Sqrt, a) = x
                    && a.len() == 1
                    && rad.is_none()
                {
                    rad = Some(&a[0]);
                } else {
                    c = c.checked_mul(&const_rat(x)?).ok()?;
                }
            }
            (c, rad?)
        }
        _ => return None,
    };
    let poly = UniPoly::from_expr(inner, var).ok()??;
    (poly.degree() == Some(2)).then_some((coeff, poly))
}
