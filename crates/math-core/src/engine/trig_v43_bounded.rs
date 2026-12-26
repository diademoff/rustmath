//! Boundedness, extrema-lock ("method of estimates"), and exact periodic
//! family intersection for extended trigonometric equations.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::canon_expand;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::m3_trig_eq_forms::{flatten_add, surd_of};

#[path = "trig_v43_bounded_common.rs"]
pub(super) mod common;
#[path = "trig_v43_bounded_ms.rs"]
pub(super) mod ms;

use common::{
    PiFamily, fold_const_trig, intersect_lists, linear_pi_arg, norm_pi_family, pi_expr,
    split_surd_coeff,
};

#[derive(Clone, Debug)]
pub(super) enum BoundedResult {
    NoSolution,
    Periodic(Vec<(Expr, Expr)>),
}

#[derive(Clone)]
enum BoundTerm {
    Lin {
        a: QuadSurd,
        b: QuadSurd,
        r: QuadSurd,
        u: Expr,
    },
    Prod {
        a: QuadSurd,
        b: QuadSurd,
        r: QuadSurd,
        u: Expr,
        g: FuncKind,
        v: Expr,
    },
    EvenPow {
        c: QuadSurd,
        k: FuncKind,
        u: Expr,
    },
}

/// Attempts boundedness / extrema-lock / `sqrt_vs_aux` solving on `left = right`.
pub(super) fn try_solve_bounded(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<BoundedResult> {
    try_sqrt_vs_aux(left, right, var)
        .or_else(|| try_sqrt_vs_aux(right, left, var))
        .or_else(|| try_additive_bounded(left, right, var))
}

fn try_additive_bounded(left: &Expr, right: &Expr, var: &SymbolId) -> Option<BoundedResult> {
    let diff = Expr::add(vec![
        fold_const_trig(left),
        Expr::mul(vec![Expr::int(-1), fold_const_trig(right)]),
    ]);
    let (terms, target) = parse_bounded_sum(&canon_expand(&diff).ok()?)?;
    if terms.is_empty() {
        return None;
    }
    let (mut lo, mut hi) = (z_surd(), z_surd());
    for t in &terms {
        let (tl, th) = term_bounds(t)?;
        lo = lo.checked_add(&tl).ok()?;
        hi = hi.checked_add(&th).ok()?;
    }
    let (ch, cl) = (target.cmp_real(&hi).ok()?, target.cmp_real(&lo).ok()?);
    if ch == Ordering::Greater || cl == Ordering::Less {
        return Some(BoundedResult::NoSolution);
    }
    let want_max = match (ch, cl) {
        (Ordering::Equal, _) => true,
        (_, Ordering::Equal) => false,
        _ => return None,
    };
    let mut cur: Option<Vec<PiFamily>> = None;
    for t in &terms {
        let fams = term_extremum_families(t, want_max, var)?;
        cur = Some(match cur {
            None => fams,
            Some(prev) => intersect_lists(&prev, &fams),
        });
    }
    let fams = cur.unwrap_or_default();
    if fams.is_empty() {
        Some(BoundedResult::NoSolution)
    } else {
        let pairs = fams
            .iter()
            .map(|f| (pi_expr(&f.base), pi_expr(&f.period)))
            .collect();
        Some(BoundedResult::Periodic(pairs))
    }
}

fn term_bounds(t: &BoundTerm) -> Option<(QuadSurd, QuadSurd)> {
    match t {
        BoundTerm::Lin { r, .. } | BoundTerm::Prod { r, .. } => {
            Some((z_surd().checked_sub(r).ok()?, r.clone()))
        }
        BoundTerm::EvenPow { c, .. } => Some(if c.sign_real().ok()? == Ordering::Less {
            (c.clone(), z_surd())
        } else {
            (z_surd(), c.clone())
        }),
    }
}

fn parse_bounded_sum(expanded: &Expr) -> Option<(Vec<BoundTerm>, QuadSurd)> {
    let mut csum = z_surd();
    let mut singles: BTreeMap<Expr, (QuadSurd, QuadSurd)> = BTreeMap::new();
    let (mut raw_p, mut out) = (Vec::new(), Vec::new());
    for item in flatten_add(expanded) {
        let (coeff, core) = split_surd_coeff(&item)?;
        if core.free_symbols().is_empty() {
            csum = csum.checked_add(&surd_of(&item)?).ok()?;
        } else if let Some((k, u)) = trig_call(&core) {
            let entry = singles.entry(u).or_insert_with(|| (z_surd(), z_surd()));
            if k == FuncKind::Sin {
                entry.0 = entry.0.checked_add(&coeff).ok()?;
            } else {
                entry.1 = entry.1.checked_add(&coeff).ok()?;
            }
        } else if let Some((k, u)) = even_trig_pow(&core) {
            out.push(BoundTerm::EvenPow { c: coeff, k, u });
        } else if let Expr::Mul(xs) = &core
            && let [a, b] = xs.as_slice()
            && let (Some((f1, u1)), Some((f2, u2))) = (trig_call(a), trig_call(b))
        {
            raw_p.push((coeff, f1, u1, f2, u2));
        } else {
            return None;
        }
    }
    for (u, (a, b)) in singles {
        if !a.is_zero() || !b.is_zero() {
            out.push(BoundTerm::Lin {
                r: lin_radius(&a, &b)?,
                a,
                b,
                u,
            });
        }
    }
    group_products(&mut out, raw_p)?;
    Some((out, z_surd().checked_sub(&csum).ok()?))
}

fn group_products(
    out: &mut Vec<BoundTerm>,
    raw: Vec<(QuadSurd, FuncKind, Expr, FuncKind, Expr)>,
) -> Option<()> {
    let mut used = vec![false; raw.len()];
    for (i, (c1, f1, u1, g1, v1)) in raw.iter().enumerate() {
        if used[i] {
            continue;
        }
        used[i] = true;
        let (f1, g1) = (*f1, *g1);
        let partner = ((i + 1)..raw.len()).find_map(|j| {
            if used[j] {
                return None;
            }
            let (ref c2, f2, ref u2, g2, ref v2) = raw[j];
            let cases = [
                ((f1, u1), (g1, v1), (f2, u2), (g2, v2)),
                ((f1, u1), (g1, v1), (g2, v2), (f2, u2)),
                ((g1, v1), (f1, u1), (f2, u2), (g2, v2)),
                ((g1, v1), (f1, u1), (g2, v2), (f2, u2)),
            ];
            cases
                .into_iter()
                .find_map(|((fa, ua), (ga, va), (fb, ub), (gb, vb))| {
                    (ga == gb && va == vb && ua == ub && fa != fb).then(|| {
                        (
                            j,
                            c2.clone(),
                            fa == FuncKind::Sin,
                            ua.clone(),
                            ga,
                            va.clone(),
                        )
                    })
                })
        });
        let (a, b, u, g, v) = if let Some((j, c2, sf, u, g, v)) = partner {
            used[j] = true;
            if sf {
                (c1.clone(), c2, u, g, v)
            } else {
                (c2, c1.clone(), u, g, v)
            }
        } else if f1 == FuncKind::Sin {
            (c1.clone(), z_surd(), u1.clone(), g1, v1.clone())
        } else {
            (z_surd(), c1.clone(), u1.clone(), g1, v1.clone())
        };
        out.push(BoundTerm::Prod {
            r: lin_radius(&a, &b)?,
            a,
            b,
            u,
            g,
            v,
        });
    }
    Some(())
}

fn term_extremum_families(t: &BoundTerm, want_max: bool, var: &SymbolId) -> Option<Vec<PiFamily>> {
    let sgn = if want_max { 1 } else { -1 };
    let one = QuadSurd::from_rat(&Rat::one());
    let unit = |k: FuncKind| {
        if k == FuncKind::Sin {
            (one.clone(), z_surd())
        } else {
            (z_surd(), one.clone())
        }
    };
    match t {
        BoundTerm::Lin { a, b, r, u } => aux_extremum(a, b, r, u, sgn, var),
        BoundTerm::Prod { a, b, r, u, g, v } => {
            let (ga, gb) = unit(*g);
            let mut out = intersect_lists(
                &aux_extremum(a, b, r, u, 1, var)?,
                &aux_extremum(&ga, &gb, &one, v, sgn, var)?,
            );
            let p2 = intersect_lists(
                &aux_extremum(a, b, r, u, -1, var)?,
                &aux_extremum(&ga, &gb, &one, v, -sgn, var)?,
            );
            for f in p2 {
                if !out.contains(&f) {
                    out.push(f);
                }
            }
            Some(out)
        }
        BoundTerm::EvenPow { c, k, u } if want_max ^ (c.sign_real().ok()? == Ordering::Less) => {
            let (a, b) = unit(*k);
            let mut out = aux_extremum(&a, &b, &one, u, 1, var)?;
            out.extend(aux_extremum(&a, &b, &one, u, -1, var)?);
            out.sort();
            out.dedup();
            Some(out)
        }
        BoundTerm::EvenPow { k, u, .. } => zero_extremum(*k, u, var),
    }
}

fn zero_extremum(kind: FuncKind, arg: &Expr, var: &SymbolId) -> Option<Vec<PiFamily>> {
    let (k, shift) = linear_pi_arg(arg, var)?;
    let ub = if kind == FuncKind::Sin {
        Rat::zero()
    } else {
        Rat::new(Int::one(), Int::from_i64(2)).ok()?
    };
    let base = ub.checked_sub(&shift).ok()?.checked_div(&k).ok()?;
    let period = Rat::one().checked_div(&k.abs()).ok()?;
    Some(vec![norm_pi_family(&base, &period)?])
}

fn aux_extremum(
    a: &QuadSurd,
    b: &QuadSurd,
    r: &QuadSurd,
    arg: &Expr,
    sign: i8,
    var: &SymbolId,
) -> Option<Vec<PiFamily>> {
    let (k, shift) = linear_pi_arg(arg, var)?;
    let sc = QuadSurd::from_rat(&Rat::from_i64(i64::from(sign)));
    let s = a.checked_div(r).ok()?.checked_mul(&sc).ok()?;
    let c = b.checked_div(r).ok()?.checked_mul(&sc).ok()?;
    let theta = sc_special_angle(&s, &c)?;
    let base = theta.checked_sub(&shift).ok()?.checked_div(&k).ok()?;
    let period = Rat::from_i64(2).checked_div(&k.abs()).ok()?;
    Some(vec![norm_pi_family(&base, &period)?])
}

fn sc_special_angle(s: &QuadSurd, c: &QuadSurd) -> Option<Rat> {
    let h = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let q2 = QuadSurd::new(Rat::zero(), h.clone(), Int::from_i64(2)).ok()?;
    let q3 = QuadSurd::new(Rat::zero(), h.clone(), Int::from_i64(3)).ok()?;
    let one = QuadSurd::from_rat(&Rat::one());
    let tbl = [
        (0, 1, z_surd(), one.clone()),
        (1, 6, QuadSurd::from_rat(&h), q3.clone()),
        (1, 4, q2.clone(), q2),
        (1, 3, q3, QuadSurd::from_rat(&h)),
        (1, 2, one, z_surd()),
    ];
    let (sa, ca) = (surd_abs(s)?, surd_abs(c)?);
    let (n, d) = tbl
        .iter()
        .find_map(|(n, d, sv, cv)| (*sv == sa && *cv == ca).then_some((*n, *d)))?;
    let base = Rat::new(Int::from_i64(n), Int::from_i64(d)).ok()?;
    match (
        s.sign_real().ok()? == Ordering::Less,
        c.sign_real().ok()? == Ordering::Less,
    ) {
        (false, false) => Some(base),
        (false, true) => Rat::one().checked_sub(&base).ok(),
        (true, true) => Rat::one().checked_add(&base).ok(),
        (true, false) => Some(if base.is_zero() {
            Rat::zero()
        } else {
            Rat::from_i64(2).checked_sub(&base).ok()?
        }),
    }
}

fn try_sqrt_vs_aux(rad_side: &Expr, lin_side: &Expr, var: &SymbolId) -> Option<BoundedResult> {
    let Expr::Func(FuncKind::Sqrt, args) = rad_side else {
        return None;
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    let (mut c, mut found) = (z_surd(), None);
    for item in flatten_add(&canon_expand(&fold_const_trig(inner)).ok()?) {
        let (coeff, core) = split_surd_coeff(&item)?;
        if core.free_symbols().is_empty() {
            c = c.checked_add(&surd_of(&item)?).ok()?;
        } else if found.is_none()
            && coeff.sign_real().ok()? == Ordering::Greater
            && let Some((k, u)) = even_trig_pow(&core)
        {
            found = Some((k, u));
        } else {
            return None;
        }
    }
    let (f_v, v) = found?;
    if c.sign_real().ok()? != Ordering::Greater {
        return None;
    }
    let (lin_terms, lin_t) = parse_bounded_sum(&canon_expand(&fold_const_trig(lin_side)).ok()?)?;
    if !lin_t.is_zero() || lin_terms.len() != 1 {
        return None;
    }
    let BoundTerm::Lin { a, b, r, u } = &lin_terms[0] else {
        return None;
    };
    let r2 = a
        .checked_mul(a)
        .ok()?
        .checked_add(&b.checked_mul(b).ok()?)
        .ok()?;
    match c.cmp_real(&r2).ok()? {
        Ordering::Less => return None,
        Ordering::Greater => return Some(BoundedResult::NoSolution),
        Ordering::Equal => {}
    }
    if let Some(u_fams) = aux_extremum(a, b, r, u, 1, var) {
        let inter = intersect_lists(&u_fams, &zero_extremum(f_v, &v, var)?);
        return Some(if inter.is_empty() {
            BoundedResult::NoSolution
        } else {
            BoundedResult::Periodic(
                inter
                    .iter()
                    .map(|f| (pi_expr(&f.base), pi_expr(&f.period)))
                    .collect(),
            )
        });
    }
    sqrt_vs_aux_chebyshev(a, b, u, f_v, &v, var)
}

fn sqrt_vs_aux_chebyshev(
    a: &QuadSurd,
    b: &QuadSurd,
    u: &Expr,
    f_v: FuncKind,
    v: &Expr,
    var: &SymbolId,
) -> Option<BoundedResult> {
    let ((k1, b1), (k2, b2)) = (linear_pi_arg(u, var)?, linear_pi_arg(v, var)?);
    let ratio = k2.checked_div(&k1).ok()?;
    let m = ratio
        .is_integer()
        .then(|| ratio.numer().to_i64())
        .flatten()
        .filter(|&n| (1..=12).contains(&n.abs()))?;
    let diff_b = b2.checked_sub(&b1.checked_mul(&ratio).ok()?).ok()?;
    let q = diff_b.checked_mul(&Rat::from_i64(2)).ok()?;
    let qi = q.is_integer().then(|| q.numer().to_i64()).flatten()?;
    // Unscaled angle-addition recurrence: (sm, cm) = r^|m| * (sin(|m|u), cos(|m|u)).
    let (mut sm, mut cm) = (a.clone(), b.clone());
    for _ in 1..m.unsigned_abs() {
        let ns = sm
            .checked_mul(b)
            .ok()?
            .checked_add(&cm.checked_mul(a).ok()?)
            .ok()?;
        let nc = cm
            .checked_mul(b)
            .ok()?
            .checked_sub(&sm.checked_mul(a).ok()?)
            .ok()?;
        (sm, cm) = (ns, nc);
    }
    let val = match (f_v, qi.rem_euclid(4)) {
        (FuncKind::Sin, 0 | 2) | (FuncKind::Cos, 1 | 3) => sm,
        _ => cm,
    };
    (!val.is_zero()).then_some(BoundedResult::NoSolution)
}

fn lin_radius(a: &QuadSurd, b: &QuadSurd) -> Option<QuadSurd> {
    if b.is_zero() {
        return surd_abs(a);
    }
    if a.is_zero() {
        return surd_abs(b);
    }
    let r2 = a
        .checked_mul(a)
        .ok()?
        .checked_add(&b.checked_mul(b).ok()?)
        .ok()?;
    r2.b()
        .is_zero()
        .then(|| QuadSurd::from_sqrt_rat(r2.a()).ok())?
}

fn trig_call(e: &Expr) -> Option<(FuncKind, Expr)> {
    let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = e else {
        return None;
    };
    (a.len() == 1).then(|| (*k, a[0].clone()))
}

fn even_trig_pow(e: &Expr) -> Option<(FuncKind, Expr)> {
    let Expr::Pow(base, exp) = e else {
        return None;
    };
    let Expr::Int(n) = exp.as_ref() else {
        return None;
    };
    n.to_i64().filter(|&v| v >= 2 && v % 2 == 0)?;
    trig_call(base)
}

fn z_surd() -> QuadSurd {
    QuadSurd::from_rat(&Rat::zero())
}

fn surd_abs(v: &QuadSurd) -> Option<QuadSurd> {
    if v.sign_real().ok()? == Ordering::Less {
        z_surd().checked_sub(v).ok()
    } else {
        Some(v.clone())
    }
}
