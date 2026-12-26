//! Independent TCB verification for boundedness, extrema-lock ("method of estimates"),
//! and `sqrt(c + w*f(v)^(2p)) = a*sin(u) + b*cos(u)` equations.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, PeriodicFamily, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use crate::verify::{domain_check, trig_equiv};

use super::common::{
    PiFamily, diff_expr, even_trig_pow, flatten_mul, intersect_lists, lin_radius, norm_pi_family,
    one_surd, pi_expr, pi_families_match, rat_to_ast, surd_abs, tcb_const_surd, tcb_expand_sum,
    tcb_fold_const_trig, tcb_linear_pi_arg, tcb_pi_multiple, trig_call, z_surd, zero_extremum,
};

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

enum BoundedProof {
    Empty,
    Families(Vec<PiFamily>),
}

/// Independently proves `NoSolution` via exact boundedness / extrema-lock / Chebyshev.
pub(super) fn verify_bounded_no_sol(left: &Expr, right: &Expr, var: &SymbolId) -> bool {
    matches!(analyze_bounded(left, right, var), Some(BoundedProof::Empty))
}

/// Independently proves `PeriodicSet` soundness and completeness for extrema-lock.
pub(super) fn verify_bounded_periodic(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    claimed: &[PeriodicFamily],
) -> bool {
    let Some(BoundedProof::Families(expected)) = analyze_bounded(left, right, var) else {
        return false;
    };
    let Some(clm_pi): Option<Vec<PiFamily>> = claimed
        .iter()
        .map(|f| {
            let b = tcb_pi_multiple(&f.base)?;
            let p = tcb_pi_multiple(&f.period)?;
            norm_pi_family(&b, &p)
        })
        .collect()
    else {
        return false;
    };
    if pi_families_match(&expected, &clm_pi) != Some(true) {
        return false;
    }
    let residual = diff_expr(left, right);
    claimed.iter().all(|f| {
        [0i64, 1].into_iter().all(|k| {
            let pt = if k == 0 {
                f.base.clone()
            } else {
                Expr::add(vec![
                    f.base.clone(),
                    Expr::mul(vec![f.period.clone(), Expr::int(k)]),
                ])
            };
            let sub = tcb_fold_const_trig(&domain_check::substitute_expr(&residual, var, &pt));
            trig_equiv::equivalent(&sub, &Expr::int(0))
        })
    })
}

fn analyze_bounded(left: &Expr, right: &Expr, var: &SymbolId) -> Option<BoundedProof> {
    analyze_sqrt_vs_aux(left, right, var)
        .or_else(|| analyze_sqrt_vs_aux(right, left, var))
        .or_else(|| analyze_additive_bounded(left, right, var))
}

fn analyze_additive_bounded(left: &Expr, right: &Expr, var: &SymbolId) -> Option<BoundedProof> {
    let expanded = tcb_expand_sum(&tcb_fold_const_trig(&diff_expr(left, right)), 0)?;
    let (terms, target) = parse_bounded_sum(&expanded)?;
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
        return Some(BoundedProof::Empty);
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
    Some(if fams.is_empty() {
        BoundedProof::Empty
    } else {
        BoundedProof::Families(fams)
    })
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

fn split_tcb_surd(item: &Expr) -> Option<(QuadSurd, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(item, &mut factors);
    let (mut coeff, mut core) = (one_surd(), Vec::new());
    for f in factors {
        if let Some(v) = tcb_const_surd(&f) {
            coeff = coeff.checked_mul(&v).ok()?;
        } else {
            core.push(f);
        }
    }
    let body = match core.len() {
        0 => Expr::int(1),
        1 => core.remove(0),
        _ => Expr::mul(core),
    };
    Some((coeff, body))
}

fn parse_bounded_sum(items: &[Expr]) -> Option<(Vec<BoundTerm>, QuadSurd)> {
    let mut csum = z_surd();
    let mut singles: BTreeMap<Expr, (QuadSurd, QuadSurd)> = BTreeMap::new();
    let (mut raw_p, mut out) = (Vec::new(), Vec::new());
    for item in items {
        if item.free_symbols().is_empty() {
            csum = csum.checked_add(&tcb_const_surd(item)?).ok()?;
            continue;
        }
        let (coeff, core) = split_tcb_surd(item)?;
        if let Some((k, u)) = trig_call(&core) {
            let entry = singles
                .entry(norm_angle_key(&u))
                .or_insert_with(|| (z_surd(), z_surd()));
            if k == FuncKind::Sin {
                entry.0 = entry.0.checked_add(&coeff).ok()?;
            } else {
                entry.1 = entry.1.checked_add(&coeff).ok()?;
            }
        } else if let Some((k, u)) = even_trig_pow(&core) {
            out.push(BoundTerm::EvenPow { c: coeff, k, u });
        } else if let Some((f1, u1, f2, u2)) = trig_pair_product(&core) {
            raw_p.push((coeff, f1, norm_angle_key(&u1), f2, norm_angle_key(&u2)));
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

fn trig_pair_product(core: &Expr) -> Option<(FuncKind, Expr, FuncKind, Expr)> {
    let mut fs = Vec::new();
    flatten_mul(core, &mut fs);
    let [a, b] = fs.as_slice() else {
        return None;
    };
    let (f1, u1) = trig_call(a)?;
    let (f2, u2) = trig_call(b)?;
    Some((f1, u1, f2, u2))
}

fn norm_angle_key(u: &Expr) -> Expr {
    let syms = u.free_symbols();
    if syms.len() == 1
        && let Some(v) = syms.into_iter().next()
        && let Some((k, b)) = tcb_linear_pi_arg(u, &v)
    {
        let kx = if k.is_one() {
            Expr::Symbol(v)
        } else {
            Expr::mul(vec![rat_to_ast(&k), Expr::Symbol(v)])
        };
        return if b.is_zero() {
            kx
        } else {
            Expr::add(vec![kx, pi_expr(&b)])
        };
    }
    u.clone()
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
    let one = one_surd();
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

fn aux_extremum(
    a: &QuadSurd,
    b: &QuadSurd,
    r: &QuadSurd,
    arg: &Expr,
    sign: i8,
    var: &SymbolId,
) -> Option<Vec<PiFamily>> {
    let (k, shift) = tcb_linear_pi_arg(arg, var)?;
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
    let one = one_surd();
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

fn analyze_sqrt_vs_aux(rad_side: &Expr, lin_side: &Expr, var: &SymbolId) -> Option<BoundedProof> {
    let Expr::Func(FuncKind::Sqrt, args) = rad_side else {
        return None;
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    let (mut c, mut found) = (z_surd(), None);
    for item in tcb_expand_sum(&tcb_fold_const_trig(inner), 0)? {
        if item.free_symbols().is_empty() {
            c = c.checked_add(&tcb_const_surd(&item)?).ok()?;
            continue;
        }
        let (coeff, core) = split_tcb_surd(&item)?;
        if found.is_none()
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
    let lin_items = tcb_expand_sum(&tcb_fold_const_trig(lin_side), 0)?;
    let (lin_terms, lin_t) = parse_bounded_sum(&lin_items)?;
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
        Ordering::Greater => return Some(BoundedProof::Empty),
        Ordering::Equal => {}
    }
    if let Some(u_fams) = aux_extremum(a, b, r, u, 1, var) {
        let inter = intersect_lists(&u_fams, &zero_extremum(f_v, &v, var)?);
        return Some(if inter.is_empty() {
            BoundedProof::Empty
        } else {
            BoundedProof::Families(inter)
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
) -> Option<BoundedProof> {
    let ((k1, b1), (k2, b2)) = (tcb_linear_pi_arg(u, var)?, tcb_linear_pi_arg(v, var)?);
    let ratio = k2.checked_div(&k1).ok()?;
    let m = ratio
        .is_integer()
        .then(|| ratio.numer().to_i64())
        .flatten()
        .filter(|&n| (1..=12).contains(&n.abs()))?;
    let diff_b = b2.checked_sub(&b1.checked_mul(&ratio).ok()?).ok()?;
    let q = diff_b.checked_mul(&Rat::from_i64(2)).ok()?;
    let qi = q.is_integer().then(|| q.numer().to_i64()).flatten()?;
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
    (!val.is_zero()).then_some(BoundedProof::Empty)
}
