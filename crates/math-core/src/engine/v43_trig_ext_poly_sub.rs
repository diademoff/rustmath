//! `s = sin(u) +- cos(u)` substitution, single-atom `MsPoly` reduction with
//! Chebyshev polynomials, and rational-`pi` shift expansion.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::super::poly_extract::rat_expr;
use super::common::{
    AngleLin, Family, PeriodUnit, diff_expr, flatten_add, flatten_mul, fold_trig_consts,
    linear_angle, map_expr, neg_expr, pi_expr, pi_multiple, prod_expr,
};
use super::ms::{Ms, ms_add, ms_div, ms_from_expr, ms_i64, ms_mul, ms_neg, ms_rat, ms_to_expr};
use super::ms_poly::{MsPoly, lift_trig_value, poly_add, poly_mul, poly_pow, solve_ms_poly};
use super::poly::{build_angle_expr, find_base_angle, split_ms_coeff};

/// Solves symmetric `(sin u, cos u)` equations via `s = sin(u) +- cos(u)`.
pub(super) fn try_sin_pm_cos_subst(diff: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let base = find_base_angle(diff, var)?;
    let u = build_angle_expr(&base, var);
    let (su, cu) = (
        Expr::func(FuncKind::Sin, vec![u.clone()]),
        Expr::func(FuncKind::Cos, vec![u.clone()]),
    );
    let exp = canon_expand(&fold_trig_consts(&clear_sc_denoms(diff, &su, &cu)?)).ok()?;
    for sign in [1i64, -1i64] {
        let Some(poly) = extract_sin_pm_cos_poly(&exp, &u, sign) else {
            continue;
        };
        let roots = solve_ms_poly(&poly)?;
        let q2 = QuadSurd::from_sqrt_int(&Int::from_i64(2)).ok()?;
        let qpi = pi_expr(&Rat::new(Int::from_i64(sign), Int::from_i64(4)).ok()?);
        let shifted = AngleLin {
            slope: base.slope.clone(),
            shift: canon(&Expr::add(vec![base.shift.clone(), qpi])).ok()?,
        };
        let mut out = Vec::new();
        let ms_q2 = ms_from_expr(&q2.to_expr(), 0);
        for r in roots {
            let val = if let (Some(rm), Some(q2m)) = (ms_from_expr(&r, 0), &ms_q2)
                && let Some(q) = ms_div(&rm, q2m)
            {
                canon(&ms_to_expr(&q)).ok()?
            } else {
                canon(&Expr::mul(vec![r, Expr::pow(q2.to_expr(), Expr::int(-1))])).ok()?
            };
            out.extend(lift_trig_value(FuncKind::Sin, &val, &shifted)?);
        }
        return Some(out);
    }
    None
}

fn clear_sc_denoms(expr: &Expr, su: &Expr, cu: &Expr) -> Option<Expr> {
    let (mut s_pow, mut c_pow) = (0i64, 0i64);
    let rw = map_expr(expr, &mut |e| match e {
        Expr::Func(FuncKind::Tan, a) if a.len() == 1 => Some(Expr::mul(vec![
            Expr::func(FuncKind::Sin, a.clone()),
            Expr::pow(Expr::func(FuncKind::Cos, a.clone()), Expr::int(-1)),
        ])),
        Expr::Func(FuncKind::Cot, a) if a.len() == 1 => Some(Expr::mul(vec![
            Expr::func(FuncKind::Cos, a.clone()),
            Expr::pow(Expr::func(FuncKind::Sin, a.clone()), Expr::int(-1)),
        ])),
        _ => None,
    });
    let _ = map_expr(&rw, &mut |e| {
        if let Expr::Pow(b, p) = e
            && let Expr::Int(n) = p.as_ref()
            && let Some(k) = n.to_i64().filter(|&v| (-2..0).contains(&v))
        {
            if b.as_ref() == su {
                s_pow = s_pow.max(-k);
            } else if b.as_ref() == cu {
                c_pow = c_pow.max(-k);
            }
        }
        None
    });
    let mut mul = vec![rw];
    if s_pow > 0 {
        mul.push(Expr::pow(su.clone(), Expr::int(s_pow)));
    }
    if c_pow > 0 {
        mul.push(Expr::pow(cu.clone(), Expr::int(c_pow)));
    }
    Some(prod_expr(mul))
}

struct ScAccum {
    poly: MsPoly,
    cs: Ms,
    cc: Ms,
    s4: Ms,
    c4: Ms,
}

fn extract_sin_pm_cos_poly(exp: &Expr, u: &Expr, sign: i64) -> Option<MsPoly> {
    let (su, cu) = (
        Expr::func(FuncKind::Sin, vec![u.clone()]),
        Expr::func(FuncKind::Cos, vec![u.clone()]),
    );
    let s2u = Expr::func(
        FuncKind::Sin,
        vec![canon(&Expr::mul(vec![Expr::int(2), u.clone()])).ok()?],
    );
    let s2p = if sign > 0 {
        BTreeMap::from([(0, ms_i64(-1)), (2, ms_i64(1))])
    } else {
        BTreeMap::from([(0, ms_i64(1)), (2, ms_i64(-1))])
    };
    let mut raw = Vec::new();
    flatten_add(exp, &mut raw);
    let mut acc = ScAccum {
        poly: BTreeMap::new(),
        cs: BTreeMap::new(),
        cc: BTreeMap::new(),
        s4: BTreeMap::new(),
        c4: BTreeMap::new(),
    };
    for term in raw {
        classify_sc_term(&term, &su, &cu, &s2u, &s2p, &mut acc)?;
    }
    finalize_sc_poly(acc, &s2p, sign)
}

fn classify_sc_term(
    term: &Expr,
    su: &Expr,
    cu: &Expr,
    s2u: &Expr,
    s2p: &MsPoly,
    acc: &mut ScAccum,
) -> Option<()> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let (coeff, core) = split_ms_coeff(term)?;
    if core == Expr::int(1) {
        acc.poly = poly_add(&acc.poly, &BTreeMap::from([(0, coeff)]))?;
    } else if core == *su {
        acc.cs = ms_add(&acc.cs, &coeff)?;
    } else if core == *cu {
        acc.cc = ms_add(&acc.cc, &coeff)?;
    } else if core == *s2u {
        let p = poly_mul(&BTreeMap::from([(0, coeff)]), s2p, 4)?;
        acc.poly = poly_add(&acc.poly, &p)?;
    } else if is_sc_prod(&core, su, cu) {
        let sc = ms_mul(&coeff, &ms_rat(half))?;
        let p = poly_mul(&BTreeMap::from([(0, sc)]), s2p, 4)?;
        acc.poly = poly_add(&acc.poly, &p)?;
    } else if core == Expr::pow(su.clone(), Expr::int(4)) {
        acc.s4 = ms_add(&acc.s4, &coeff)?;
    } else if core == Expr::pow(cu.clone(), Expr::int(4)) {
        acc.c4 = ms_add(&acc.c4, &coeff)?;
    } else {
        return None;
    }
    Some(())
}

fn finalize_sc_poly(mut acc: ScAccum, s2p: &MsPoly, sign: i64) -> Option<MsPoly> {
    if acc.s4 != acc.c4 {
        return None;
    }
    if !acc.s4.is_empty() {
        let neg_half = Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()?;
        let sq = poly_pow(s2p, 2, 4)?;
        let term = poly_add(
            &BTreeMap::from([(0, acc.s4.clone())]),
            &poly_mul(
                &BTreeMap::from([(0, ms_mul(&acc.s4, &ms_rat(neg_half))?)]),
                &sq,
                4,
            )?,
        )?;
        acc.poly = poly_add(&acc.poly, &term)?;
    }
    let expected_cc = if sign > 0 {
        acc.cs.clone()
    } else {
        ms_neg(&acc.cs)
    };
    if acc.cc != expected_cc {
        return None;
    }
    if !acc.cs.is_empty() {
        acc.poly = poly_add(&acc.poly, &BTreeMap::from([(1, acc.cs)]))?;
    }
    (!acc.poly.is_empty()).then_some(acc.poly)
}

fn is_sc_prod(core: &Expr, su: &Expr, cu: &Expr) -> bool {
    let mut fs = Vec::new();
    flatten_mul(core, &mut fs);
    fs.len() == 2 && ((fs[0] == *su && fs[1] == *cu) || (fs[0] == *cu && fs[1] == *su))
}

/// Solves a single-atom polynomial in `cos(k*u)`, `sin(k*u)`, or `tan(k*u)` using Chebyshev expansion.
pub(super) fn try_single_atom_ms_poly(diff: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let shifted = expand_pi_shifts(diff, var);
    let base = find_base_angle(&shifted, var)?;
    let u = build_angle_expr(&base, var);
    let (su, cu) = (
        Expr::func(FuncKind::Sin, vec![u.clone()]),
        Expr::func(FuncKind::Cos, vec![u.clone()]),
    );
    let exp = canon_expand(&fold_trig_consts(&clear_sc_denoms(&shifted, &su, &cu)?)).ok()?;
    for target in [FuncKind::Cos, FuncKind::Sin, FuncKind::Tan] {
        for mult in [1i64, 2i64] {
            let ang = scale_angle(&base, mult)?;
            let Some(poly) = extract_atom_poly(&exp, var, target, &ang) else {
                continue;
            };
            let Some(roots) = solve_ms_poly(&poly) else {
                continue;
            };
            let mut fams = Vec::new();
            for r in roots {
                fams.extend(lift_trig_value(target, &r, &ang)?);
            }
            return Some(fams);
        }
    }
    None
}

fn scale_angle(base: &AngleLin, m: i64) -> Option<AngleLin> {
    let mr = Rat::from_i64(m);
    let slope = match &base.slope {
        PeriodUnit::Rat(r) => PeriodUnit::Rat(r.checked_mul(&mr).ok()?),
        PeriodUnit::Pi(r) => PeriodUnit::Pi(r.checked_mul(&mr).ok()?),
    };
    let shift = canon(&Expr::mul(vec![Expr::int(m), base.shift.clone()])).ok()?;
    Some(AngleLin { slope, shift })
}

fn extract_atom_poly(
    exp: &Expr,
    var: &SymbolId,
    target: FuncKind,
    ang: &AngleLin,
) -> Option<MsPoly> {
    let mut terms = Vec::new();
    flatten_add(exp, &mut terms);
    let mut acc: MsPoly = BTreeMap::new();
    for term in terms {
        let mut facs = Vec::new();
        flatten_mul(&term, &mut facs);
        let mut poly = BTreeMap::from([(0u32, ms_i64(1))]);
        for f in facs {
            let fp = if !f.free_symbols().contains(var) {
                BTreeMap::from([(0u32, ms_from_expr(&f, 0)?)])
            } else {
                trig_factor_poly(&f, var, target, ang)?
            };
            poly = poly_mul(&poly, &fp, 6)?;
        }
        acc = poly_add(&acc, &poly)?;
    }
    (!acc.is_empty()).then_some(acc)
}

fn parse_trig_pow(f: &Expr) -> Option<(FuncKind, &Expr, u32)> {
    match f {
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), a) if a.len() == 1 => {
            Some((*k, &a[0], 1))
        }
        Expr::Pow(b, e) => {
            let Expr::Int(n) = e.as_ref() else {
                return None;
            };
            let p = n.to_i64().filter(|&v| (1..=6).contains(&v))?;
            let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), a) = b.as_ref()
            else {
                return None;
            };
            (a.len() == 1).then(|| (*k, &a[0], p as u32))
        }
        _ => None,
    }
}

fn trig_factor_poly(f: &Expr, var: &SymbolId, target: FuncKind, ang: &AngleLin) -> Option<MsPoly> {
    let (kind, arg, exp) = parse_trig_pow(f)?;
    let ratio = angle_ratio(&linear_angle(arg, var)?, ang)?;
    if target == FuncKind::Tan {
        return (ratio == Rat::one() && kind == FuncKind::Tan)
            .then(|| poly_pow(&BTreeMap::from([(1, ms_i64(1))]), exp, 6))?;
    }
    if kind == FuncKind::Tan {
        return None;
    }
    if ratio == Rat::one() && kind == target {
        return poly_pow(&BTreeMap::from([(1, ms_i64(1))]), exp, 6);
    }
    if ratio == Rat::one() && exp % 2 == 0 {
        let pyth = BTreeMap::from([(0, ms_i64(1)), (2, ms_i64(-1))]);
        return poly_pow(&pyth, exp / 2, 6);
    }
    if let Some(m) = ratio.is_integer().then(|| ratio.numer().to_i64()).flatten()
        && (2..=6).contains(&m)
    {
        return poly_pow(&chebyshev_poly(kind, target, m as u32)?, exp, 6);
    }
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    if ratio == half && target == FuncKind::Cos && exp % 2 == 0 {
        let sgn = if kind == FuncKind::Cos {
            half.clone()
        } else {
            half.neg_val()
        };
        return poly_pow(
            &BTreeMap::from([(0, ms_rat(half)), (1, ms_rat(sgn))]),
            exp / 2,
            6,
        );
    }
    None
}

fn chebyshev_poly(kind: FuncKind, target: FuncKind, m: u32) -> Option<MsPoly> {
    if target == FuncKind::Cos && kind == FuncKind::Cos {
        let mut prev2 = BTreeMap::from([(0u32, ms_i64(1))]);
        let mut prev1 = BTreeMap::from([(1u32, ms_i64(1))]);
        let two_t = BTreeMap::from([(1u32, ms_i64(2))]);
        for _ in 2..=m {
            let neg_p2: MsPoly = prev2.iter().map(|(&d, c)| (d, ms_neg(c))).collect();
            let next = poly_add(&poly_mul(&two_t, &prev1, 6)?, &neg_p2)?;
            prev2 = prev1;
            prev1 = next;
        }
        return Some(prev1);
    }
    if target == FuncKind::Sin && kind == FuncKind::Cos && m.is_multiple_of(2) {
        let c2 = BTreeMap::from([(0u32, ms_i64(1)), (2u32, ms_i64(-2))]);
        if m == 2 {
            return Some(c2);
        }
        if m == 4 {
            return poly_add(
                &poly_mul(&BTreeMap::from([(0, ms_i64(2))]), &poly_pow(&c2, 2, 6)?, 6)?,
                &BTreeMap::from([(0, ms_i64(-1))]),
            );
        }
    }
    if target == FuncKind::Sin && kind == FuncKind::Sin && m == 3 {
        return Some(BTreeMap::from([(1, ms_i64(3)), (3, ms_i64(-4))]));
    }
    None
}

fn angle_ratio(a: &AngleLin, base: &AngleLin) -> Option<Rat> {
    let ratio = match (&a.slope, &base.slope) {
        (PeriodUnit::Rat(s1), PeriodUnit::Rat(s2)) => s1.checked_div(s2).ok()?,
        (PeriodUnit::Pi(s1), PeriodUnit::Pi(s2)) => s1.checked_div(s2).ok()?,
        _ => return None,
    };
    let expected = Expr::mul(vec![rat_expr(&ratio), base.shift.clone()]);
    (canon(&diff_expr(&a.shift, &expected)).ok() == Some(Expr::int(0))).then_some(ratio)
}

/// Expands `trig(k*x + r*pi)` into exact multi-surd combinations of `trig(|k|*x)`.
pub(super) fn expand_pi_shifts(expr: &Expr, var: &SymbolId) -> Expr {
    map_expr(expr, &mut |e| expand_one_pi_shift(e, var))
}

fn expand_one_pi_shift(e: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot), a) = e
    else {
        return None;
    };
    if a.len() != 1 {
        return None;
    }
    let lin = linear_angle(&a[0], var)?;
    let r_pi = pi_multiple(&lin.shift)?;
    if r_pi.is_zero() {
        return None;
    }
    let (sl, neg) = match &lin.slope {
        PeriodUnit::Rat(r) if r.is_negative() => (PeriodUnit::Rat(r.neg_val()), true),
        PeriodUnit::Pi(r) if r.is_negative() => (PeriodUnit::Pi(r.neg_val()), true),
        other => (other.clone(), false),
    };
    let u = build_angle_expr(
        &AngleLin {
            slope: sl,
            shift: Expr::int(0),
        },
        var,
    );
    let sh = pi_expr(&r_pi);
    let sc = fold_trig_consts(&Expr::func(FuncKind::Sin, vec![sh.clone()]));
    let cc = fold_trig_consts(&Expr::func(FuncKind::Cos, vec![sh]));
    ms_from_expr(&sc, 0)?;
    ms_from_expr(&cc, 0)?;
    let su = Expr::func(FuncKind::Sin, vec![u.clone()]);
    let cu = Expr::func(FuncKind::Cos, vec![u.clone()]);
    let su_s = if neg { neg_expr(su) } else { su };
    build_shifted_trig(*k, u, su_s, cu, sc, cc, neg)
}

fn build_shifted_trig(
    k: FuncKind,
    u: Expr,
    su_s: Expr,
    cu: Expr,
    sc: Expr,
    cc: Expr,
    neg: bool,
) -> Option<Expr> {
    match k {
        FuncKind::Sin => Some(Expr::add(vec![
            Expr::mul(vec![su_s, cc]),
            Expr::mul(vec![cu, sc]),
        ])),
        FuncKind::Cos => Some(Expr::add(vec![
            Expr::mul(vec![cu, cc]),
            neg_expr(Expr::mul(vec![su_s, sc])),
        ])),
        FuncKind::Tan | FuncKind::Cot => {
            let tu = Expr::func(FuncKind::Tan, vec![u]);
            let tu_s = if neg { neg_expr(tu) } else { tu };
            let num = Expr::add(vec![Expr::mul(vec![tu_s.clone(), cc.clone()]), sc.clone()]);
            let den = Expr::add(vec![cc, neg_expr(Expr::mul(vec![tu_s, sc]))]);
            Some(if k == FuncKind::Tan {
                Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))])
            } else {
                Expr::mul(vec![den, Expr::pow(num, Expr::int(-1))])
            })
        }
        _ => None,
    }
}
