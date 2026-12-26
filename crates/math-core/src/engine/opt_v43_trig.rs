//! Trigonometric 1-variable optimization solvers (global `R`, closed `[a, b]`,
//! and `|sin|+|cos|` / `|tan|+|cot|` forms) for `opt_v43`.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, PeriodicFamily, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;
use crate::verify::trig_v43_interval_verify;

use super::super::deriv_rules::differentiate;
use super::helpers::{
    UnivarSolve, best_of_candidates, const_rat, eval_clean, push_closed_endpoints, rat_to_expr,
    surd_poly_roots_in_unit,
};
use super::parse::{OptDomain, UnivarOpt};
use super::trig_roots::{
    enumerate_trig_in_closed, extract_trig_poly, extremize_surd_poly_on_unit, trig_eq_families,
};

/// Solves global trig polynomial, closed-interval trig, and `|sin|+|cos|` / `|tan|+|cot|` extrema.
pub(super) fn solve_univar_trig(opt: &UnivarOpt) -> Option<UnivarSolve> {
    if opt.domain == OptDomain::RealExclPoles {
        return solve_abs_trig(opt);
    }
    solve_trig_poly_global(opt)
        .or_else(|| solve_trig_interval(opt))
        .or_else(|| solve_abs_trig(opt))
}

fn solve_trig_poly_global(opt: &UnivarOpt) -> Option<UnivarSolve> {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    if bounds.lo.is_some() || bounds.hi.is_some() {
        return None;
    }
    for (kind, freq) in candidate_trig_atoms(&opt.obj, &opt.var) {
        let Some(coeffs) = extract_trig_poly(&opt.obj, &opt.var, kind, &freq) else {
            continue;
        };
        let Some((v_surd, u_opt)) = extremize_surd_poly_on_unit(&coeffs, opt.kind.is_min()) else {
            continue;
        };
        let val = eval_clean(&v_surd.to_expr());
        if opt.kind.is_arg() {
            if let Some(fams) = build_periodic_argmin(kind, &freq, &coeffs, &v_surd) {
                return Some(UnivarSolve {
                    val,
                    pts: Vec::new(),
                    periodic: Some(fams),
                });
            }
        } else if let Some(fams) = trig_eq_families(kind, &freq, &u_opt)
            && let Some((base, _)) = fams.first()
        {
            return Some(UnivarSolve {
                val,
                pts: vec![eval_clean(base)],
                periodic: None,
            });
        }
    }
    None
}

fn build_periodic_argmin(
    kind: FuncKind,
    freq: &Rat,
    coeffs: &[QuadSurd],
    v_surd: &QuadSurd,
) -> Option<Vec<PeriodicFamily>> {
    let mut shifted = coeffs.to_vec();
    shifted[0] = shifted[0].checked_sub(v_surd).ok()?;
    let u_roots = surd_poly_roots_in_unit(&shifted)?;
    let mut fams = Vec::new();
    for u in &u_roots {
        for (base, per_pi) in trig_eq_families(kind, freq, u)? {
            fams.push(PeriodicFamily {
                base: eval_clean(&base),
                period: eval_clean(&trig_v43_interval_verify::pi_mul(per_pi)),
                param: SymbolId::new("k"),
            });
        }
    }
    (!fams.is_empty()).then_some(fams)
}

fn solve_trig_interval(opt: &UnivarOpt) -> Option<UnivarSolve> {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    let (Some((lo, true)), Some((hi, true))) = (&bounds.lo, &bounds.hi) else {
        return None;
    };
    let target = peel_pos_abs_inner(&opt.obj).unwrap_or(&opt.obj);
    let (df, _) = differentiate(target, &opt.var).ok()?;
    for (kind, freq) in candidate_trig_atoms(&df, &opt.var) {
        let Some(coeffs) = extract_trig_poly(&df, &opt.var, kind, &freq) else {
            continue;
        };
        let Some(u_roots) = surd_poly_roots_in_unit(&coeffs) else {
            continue;
        };
        let mut cands = enumerate_trig_in_closed(kind, &freq, &u_roots, lo, hi)?;
        push_closed_endpoints(bounds, &mut cands);
        if let Some(res) = best_of_candidates(&opt.obj, &opt.var, opt.kind, bounds, &cands) {
            return Some(res);
        }
    }
    None
}

fn peel_pos_abs_inner(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => Some(&a[0]),
        Expr::Mul(xs) => {
            let mut found = None;
            for x in xs {
                if let Expr::Func(FuncKind::Abs, a) = x
                    && a.len() == 1
                    && found.is_none()
                {
                    found = Some(&a[0]);
                } else if !x.free_symbols().is_empty() {
                    return None;
                }
            }
            found
        }
        _ => None,
    }
}

fn solve_abs_trig(opt: &UnivarOpt) -> Option<UnivarSolve> {
    if opt.kind.is_arg() {
        return None;
    }
    let Expr::Add(items) = &opt.obj else {
        return None;
    };
    let [a, b] = items.as_slice() else {
        return None;
    };
    if let Some((lin, val_expr, angle_pi)) = match_abs_sin_cos(a, b, &opt.var, opt.kind.is_min()) {
        let w = solve_linear_for_angle(&lin, &angle_pi)?;
        return Some(UnivarSolve {
            val: eval_clean(&val_expr),
            pts: vec![w],
            periodic: None,
        });
    }
    if opt.kind.is_min()
        && let Some((lin, c1, c2)) = match_abs_tan_cot(a, b, &opt.var)
    {
        let prod = c1.checked_mul(&c2).ok()?;
        let val = QuadSurd::from_rat(&Rat::from_i64(2))
            .checked_mul(&QuadSurd::from_sqrt_rat(&prod).ok()?)
            .ok()?;
        let quarter = Rat::new(Int::one(), Int::from_i64(4)).ok()?;
        let w = (c1 == c2)
            .then(|| solve_linear_for_angle(&lin, &quarter))
            .flatten()?;
        return Some(UnivarSolve {
            val: eval_clean(&val.to_expr()),
            pts: vec![w],
            periodic: None,
        });
    }
    None
}

fn match_abs_sin_cos(
    a: &Expr,
    b: &Expr,
    var: &SymbolId,
    is_min: bool,
) -> Option<(UniPoly, Expr, Rat)> {
    fn ext(e: &Expr) -> Option<(FuncKind, &Expr)> {
        match e {
            Expr::Func(FuncKind::Abs, xs) if xs.len() == 1 => match &xs[0] {
                Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), u) if u.len() == 1 => {
                    Some((*k, &u[0]))
                }
                _ => None,
            },
            _ => None,
        }
    }
    let ((k1, u1), (k2, u2)) = (ext(a)?, ext(b)?);
    if k1 == k2 {
        return None;
    }
    let (p1, p2) = (
        UniPoly::from_expr(u1, var).ok()??,
        UniPoly::from_expr(u2, var).ok()??,
    );
    if p1 != p2 || p1.degree() != Some(1) {
        return None;
    }
    let (val, angle) = if is_min {
        (Expr::int(1), Rat::zero())
    } else {
        (
            Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]),
            Rat::new(Int::one(), Int::from_i64(4)).ok()?,
        )
    };
    Some((p1, val, angle))
}

fn match_abs_tan_cot(a: &Expr, b: &Expr, var: &SymbolId) -> Option<(UniPoly, Rat, Rat)> {
    fn ext(e: &Expr) -> Option<(Rat, FuncKind, &Expr)> {
        let (c, core) = match e {
            Expr::Mul(xs) if xs.len() == 2 => {
                if let Some(r) = const_rat(&xs[0]) {
                    (r, &xs[1])
                } else {
                    let r = const_rat(&xs[1])?;
                    (r, &xs[0])
                }
            }
            other => (Rat::one(), other),
        };
        let Expr::Func(FuncKind::Abs, xs) = core else {
            return None;
        };
        let [Expr::Func(k @ (FuncKind::Tan | FuncKind::Cot), u)] = xs.as_slice() else {
            return None;
        };
        (c.is_positive() && u.len() == 1).then_some((c, *k, &u[0]))
    }
    let ((c1, k1, u1), (c2, k2, u2)) = (ext(a)?, ext(b)?);
    let (p1, p2) = (
        UniPoly::from_expr(u1, var).ok()??,
        UniPoly::from_expr(u2, var).ok()??,
    );
    (k1 != k2 && p1 == p2 && p1.degree() == Some(1)).then_some((p1, c1, c2))
}

fn solve_linear_for_angle(lin: &UniPoly, angle_pi: &Rat) -> Option<Expr> {
    let (b, a) = (lin.coeff(0), lin.coeff(1));
    let target = trig_v43_interval_verify::pi_mul(angle_pi.clone());
    let num = Expr::add(vec![target, rat_to_expr(&b.neg_val())]);
    Some(eval_clean(&Expr::mul(vec![
        num,
        rat_to_expr(&a.checked_recip().ok()?),
    ])))
}

fn candidate_trig_atoms(expr: &Expr, var: &SymbolId) -> Vec<(FuncKind, Rat)> {
    let mut freqs = Vec::new();
    collect_trig_freqs(expr, var, &mut freqs);
    if freqs.is_empty() {
        return Vec::new();
    }
    let mut gcd_f = freqs[0].clone();
    for f in &freqs[1..] {
        if let Some(g) = rat_gcd(&gcd_f, f) {
            gcd_f = g;
        }
    }
    let mut out = Vec::new();
    let mut push = |f: Rat| {
        if f.is_positive() {
            for k in [FuncKind::Sin, FuncKind::Cos] {
                if !out.contains(&(k, f.clone())) {
                    out.push((k, f.clone()));
                }
            }
        }
    };
    push(gcd_f.clone());
    if let Ok(doubled) = gcd_f.checked_mul(&Rat::from_i64(2)) {
        push(doubled);
    }
    for f in freqs {
        push(f);
    }
    out
}

fn collect_trig_freqs(expr: &Expr, var: &SymbolId, out: &mut Vec<Rat>) {
    if let Expr::Func(FuncKind::Sin | FuncKind::Cos, args) = expr
        && let [arg] = args.as_slice()
        && let Ok(Some(p)) = UniPoly::from_expr(arg, var)
        && p.degree() == Some(1)
        && p.coeff(0).is_zero()
    {
        out.push(p.coeff(1).abs());
    }
    let _ = expr.any_child(|c| {
        collect_trig_freqs(c, var, out);
        false
    });
}

fn rat_gcd(a: &Rat, b: &Rat) -> Option<Rat> {
    let g_num = a.numer().abs().gcd(&b.numer().abs());
    let d_gcd = a.denom().gcd(&b.denom());
    let lcm_den = a
        .denom()
        .checked_div_euclid(&d_gcd)
        .ok()?
        .checked_mul(&b.denom())
        .ok()?;
    Rat::new(g_num, lcm_den).ok()
}
