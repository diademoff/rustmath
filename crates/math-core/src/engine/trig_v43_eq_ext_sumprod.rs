//! Phase-shift normalization, denominator clearing, product-to-sum linearization,
//! and sum-to-product / square-difference factorization with TCB witnesses.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, Solution, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use crate::engine::alg_eq::difference;
use crate::engine::m3_trig_eq_forms::{flatten_add, linear_argument};
use crate::engine::m3_trig_eq_values::{self, ValueFamilies};
use crate::engine::poly_extract::rat_expr;
use crate::engine::trig_v43_bounded::common::{
    build_lin_pi, fold_const_trig, linear_pi_arg, map_expr, pi_expr, split_surd_coeff,
};
use crate::engine::trig_v43_bounded::ms::DenomInfo;

use super::{mk_no_sol, mk_per, push_shifted, qrat};

/// Normalizes half-turn / quarter-turn phase shifts relative to the minimal anchor angle.
pub(super) fn phase_shift_normalize(expr: &Expr, var: &SymbolId) -> Expr {
    let mut non_half = Vec::new();
    let _ = map_expr(expr, &mut |e| {
        if let Expr::Func(FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot, a) = e
            && a.len() == 1
            && let Some((k, b)) = linear_pi_arg(&a[0], var)
        {
            let (k, b) = if k.is_negative() {
                (k.neg_val(), b.neg_val())
            } else {
                (k, b)
            };
            if !b
                .checked_mul(&Rat::from_i64(2))
                .is_ok_and(|v| v.is_integer())
            {
                non_half.push((k, b));
            }
        }
        None
    });
    let anchor = non_half.into_iter().min_by(|a, b| a.0.cmp(&b.0));
    map_expr(expr, &mut |e| {
        let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot), a) = e
        else {
            return None;
        };
        (a.len() == 1)
            .then(|| reduce_phase_call(*k, &a[0], var, anchor.as_ref()))
            .flatten()
    })
}

const PHASE_TBL: [[(FuncKind, i64); 4]; 4] = [
    [
        (FuncKind::Sin, 1),
        (FuncKind::Cos, 1),
        (FuncKind::Sin, -1),
        (FuncKind::Cos, -1),
    ],
    [
        (FuncKind::Cos, 1),
        (FuncKind::Sin, -1),
        (FuncKind::Cos, -1),
        (FuncKind::Sin, 1),
    ],
    [
        (FuncKind::Tan, 1),
        (FuncKind::Cot, -1),
        (FuncKind::Tan, 1),
        (FuncKind::Cot, -1),
    ],
    [
        (FuncKind::Cot, 1),
        (FuncKind::Tan, -1),
        (FuncKind::Cot, 1),
        (FuncKind::Tan, -1),
    ],
];

fn reduce_phase_call(
    k: FuncKind,
    arg: &Expr,
    var: &SymbolId,
    anchor: Option<&(Rat, Rat)>,
) -> Option<Expr> {
    let (mut sl, mut sh) = linear_pi_arg(arg, var)?;
    let mut sgn = 1i64;
    if sl.is_negative() {
        (sl, sh) = (sl.neg_val(), sh.neg_val());
        if k != FuncKind::Cos {
            sgn = -1;
        }
    }
    let (base_b, rem) = if let Some((k0, b0)) = anchor
        && let Ok(m) = sl.checked_div(k0)
        && m.is_integer()
        && let Ok(r) = sh.checked_sub(&b0.checked_mul(&m).ok()?)
        && r.checked_mul(&Rat::from_i64(2))
            .is_ok_and(|v| v.is_integer())
    {
        (b0.checked_mul(&m).ok()?, r)
    } else if sh
        .checked_mul(&Rat::from_i64(2))
        .is_ok_and(|v| v.is_integer())
    {
        (Rat::zero(), sh)
    } else {
        return None;
    };
    let q = rem
        .checked_mul(&Rat::from_i64(2))
        .ok()?
        .numer()
        .to_i64()?
        .rem_euclid(4) as usize;
    let row = match k {
        FuncKind::Sin => 0,
        FuncKind::Cos => 1,
        FuncKind::Tan => 2,
        _ => 3,
    };
    let (nk, qs) = PHASE_TBL[row][q];
    let call = Expr::func(nk, vec![build_lin_pi(&sl, &base_b, var)]);
    Some(if sgn * qs < 0 {
        Expr::mul(vec![Expr::int(-1), call])
    } else {
        call
    })
}

/// Rewrites `1/(1+tan^2)`, `tan`, `cot` and clears negative `sin`/`cos` powers.
pub(super) fn clear_sin_cos_denoms(shifted: &Expr) -> Option<(Expr, DenomInfo)> {
    let mut info = DenomInfo::default();
    let mut ok = true;
    let rw = map_expr(shifted, &mut |e| rewrite_denom_node(e, &mut info, &mut ok));
    let _ = map_expr(&rw, &mut |e| {
        if let Expr::Pow(b, ex) = e
            && let Expr::Int(v) = ex.as_ref()
            && v.is_negative()
        {
            let Some(k) = v.to_i64().map(i64::abs).filter(|&n| n <= 4) else {
                ok = false;
                return None;
            };
            let Expr::Func(fk @ (FuncKind::Sin | FuncKind::Cos), a) = b.as_ref() else {
                ok = false;
                return None;
            };
            if a.len() != 1 || info.arg.as_ref().is_some_and(|p| p != &a[0]) {
                ok = false;
                return None;
            }
            info.arg.get_or_insert_with(|| a[0].clone());
            if *fk == FuncKind::Sin {
                info.sin_pow = info.sin_pow.max(k);
            } else {
                info.cos_pow = info.cos_pow.max(k);
            }
        }
        None
    });
    if !ok {
        return None;
    }
    let Some(ref u) = info.arg else {
        return Some((rw, info));
    };
    let mut mul = vec![rw];
    if info.sin_pow > 0 {
        mul.push(Expr::pow(
            Expr::func(FuncKind::Sin, vec![u.clone()]),
            Expr::int(info.sin_pow),
        ));
    }
    if info.cos_pow > 0 {
        mul.push(Expr::pow(
            Expr::func(FuncKind::Cos, vec![u.clone()]),
            Expr::int(info.cos_pow),
        ));
    }
    Some((canon_expand(&Expr::mul(mul)).ok()?, info))
}

fn rewrite_denom_node(e: &Expr, info: &mut DenomInfo, ok: &mut bool) -> Option<Expr> {
    let mut record = |u: &Expr| {
        if info.arg.as_ref().is_some_and(|p| p != u) {
            *ok = false;
        }
        info.arg.get_or_insert_with(|| u.clone());
    };
    match e {
        Expr::Pow(b, ex) if matches!(ex.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1)) => {
            let Expr::Add(xs) = b.as_ref() else {
                return None;
            };
            let [x, y] = xs.as_slice() else {
                return None;
            };
            let u = (*x == Expr::int(1))
                .then(|| tan_sq_arg(y))
                .flatten()
                .or_else(|| (*y == Expr::int(1)).then(|| tan_sq_arg(x)).flatten())?;
            info.has_tan = true;
            record(&u);
            Some(Expr::pow(Expr::func(FuncKind::Cos, vec![u]), Expr::int(2)))
        }
        Expr::Func(FuncKind::Tan, a) if a.len() == 1 => {
            info.has_tan = true;
            record(&a[0]);
            Some(Expr::mul(vec![
                Expr::func(FuncKind::Sin, a.clone()),
                Expr::pow(Expr::func(FuncKind::Cos, a.clone()), Expr::int(-1)),
            ]))
        }
        Expr::Func(FuncKind::Cot, a) if a.len() == 1 => {
            info.has_cot = true;
            record(&a[0]);
            Some(Expr::mul(vec![
                Expr::func(FuncKind::Cos, a.clone()),
                Expr::pow(Expr::func(FuncKind::Sin, a.clone()), Expr::int(-1)),
            ]))
        }
        _ => None,
    }
}

fn tan_sq_arg(n: &Expr) -> Option<Expr> {
    let Expr::Pow(tb, te) = n else {
        return None;
    };
    if !matches!(te.as_ref(), Expr::Int(v) if v.to_i64() == Some(2)) {
        return None;
    }
    let Expr::Func(FuncKind::Tan, a) = tb.as_ref() else {
        return None;
    };
    (a.len() == 1).then(|| a[0].clone())
}

/// Rewrites two-factor `sin`/`cos` products via product-to-sum or double-angle.
pub(super) fn linearize_products(expr: &Expr) -> Expr {
    map_expr(expr, &mut |e| {
        let Expr::Mul(xs) = e else {
            return None;
        };
        let idx: Vec<usize> = xs
            .iter()
            .enumerate()
            .filter_map(|(i, x)| {
                matches!(x, Expr::Func(FuncKind::Sin | FuncKind::Cos, a) if a.len() == 1)
                    .then_some(i)
            })
            .collect();
        if idx.len() != 2 {
            return None;
        }
        let (Expr::Func(f1, a1), Expr::Func(f2, a2)) = (&xs[idx[0]], &xs[idx[1]]) else {
            return None;
        };
        let mut rest: Vec<Expr> = xs
            .iter()
            .enumerate()
            .filter(|&(i, _)| i != idx[0] && i != idx[1])
            .map(|(_, x)| x.clone())
            .collect();
        if a1[0] == a2[0] {
            if f1 == f2 {
                return None;
            }
            let dbl = Expr::func(
                FuncKind::Sin,
                vec![Expr::mul(vec![Expr::int(2), a1[0].clone()])],
            );
            rest.push(Expr::mul(vec![Expr::rat(1, 2), dbl]));
            return Some(Expr::mul(rest));
        }
        let sum = Expr::add(vec![a1[0].clone(), a2[0].clone()]);
        let diff = Expr::add(vec![
            a1[0].clone(),
            Expr::mul(vec![Expr::int(-1), a2[0].clone()]),
        ]);
        let (k, s1, s2) = match (*f1, *f2) {
            (FuncKind::Sin, FuncKind::Sin) => (FuncKind::Cos, 1, -1),
            (FuncKind::Cos, FuncKind::Cos) => (FuncKind::Cos, 1, 1),
            (FuncKind::Sin, FuncKind::Cos) => (FuncKind::Sin, 1, 1),
            _ => (FuncKind::Sin, -1, 1),
        };
        let term = |s: i64, ang: Expr| {
            let call = Expr::func(k, vec![ang]);
            if s < 0 {
                Expr::mul(vec![Expr::int(-1), call])
            } else {
                call
            }
        };
        rest.push(Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::add(vec![term(s1, diff), term(s2, sum)]),
        ]));
        Some(Expr::mul(rest))
    })
}

/// Solves two-term `sin^2`/`cos^2` differences and three-term AP sum-to-product equations.
pub(super) fn try_sum_to_product(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Solution> {
    let terms = flatten_add(&canon_expand(&fold_const_trig(&difference(left, right))).ok()?);
    if terms.len() == 2
        && let Some(sol) = try_sq_pair(input, &terms[0], &terms[1], var)
    {
        return Some(sol);
    }
    if terms.len() != 3 {
        return None;
    }
    for (i, j, k) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] {
        if let Some((fams, w)) = try_ap_triple(&terms[i], &terms[j], &terms[k], var) {
            return Some(if fams.is_empty() {
                mk_no_sol(input, var, vec![w])
            } else {
                mk_per(input, var, fams, "trig_eq_basic", vec![w])
            });
        }
    }
    None
}

fn try_sq_pair(input: &Expr, t1: &Expr, t2: &Expr, var: &SymbolId) -> Option<Solution> {
    let sq = |e: &Expr| -> Option<(QuadSurd, FuncKind, Expr)> {
        let (c, Expr::Pow(b, ex)) = split_surd_coeff(e)? else {
            return None;
        };
        matches!(ex.as_ref(), Expr::Int(v) if v.to_i64() == Some(2)).then_some(())?;
        let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = b.as_ref() else {
            return None;
        };
        (a.len() == 1).then(|| (c, *k, a[0].clone()))
    };
    let ((c1, k1, u1), (c2, k2, u2)) = (sq(t1)?, sq(t2)?);
    if !c1.checked_add(&c2).ok()?.is_zero() {
        return None;
    }
    let ((ka, ba), (kb, bb)) = (linear_pi_arg(&u1, var)?, linear_pi_arg(&u2, var)?);
    let (s1, s2) = (ka.checked_add(&kb).ok()?, ka.checked_sub(&kb).ok()?);
    if s1.is_zero() || s2.is_zero() {
        return None;
    }
    let kind = if k1 != k2 {
        FuncKind::Cos
    } else {
        FuncKind::Sin
    };
    let scale = if k2 == FuncKind::Cos {
        c1.checked_mul(&qrat(-1)).ok()?
    } else {
        c1
    };
    let (mut fams, mut facs) = (Vec::new(), vec![scale.to_expr()]);
    for (sl, sh) in [
        (s1, ba.checked_add(&bb).ok()?),
        (s2, ba.checked_sub(&bb).ok()?),
    ] {
        facs.push(Expr::func(kind, vec![build_lin_pi(&sl, &sh, var)]));
        let ValueFamilies::Families(raw) = m3_trig_eq_values::solve_value(kind, &qrat(0)) else {
            return None;
        };
        push_shifted(&mut fams, raw, &sl, &pi_expr(&sh))?;
    }
    Some(mk_per(
        input,
        var,
        fams,
        "trig_eq_basic",
        vec![Expr::mul(facs)],
    ))
}

type LinTrig = (QuadSurd, FuncKind, Rat, Expr);

fn parse_lin_trig(e: &Expr, var: &SymbolId) -> Option<LinTrig> {
    let (c, Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a)) = split_surd_coeff(e)? else {
        return None;
    };
    let (sl, sh) = linear_argument(&a[0], var)?;
    Some((c, k, sl, canon(&sh).ok()?))
}

fn try_ap_triple(
    t1: &Expr,
    t2: &Expr,
    t3: &Expr,
    var: &SymbolId,
) -> Option<(Vec<(Expr, Expr)>, Expr)> {
    let (mut p1, mut p2, (c3, k3, s3, b3)) = (
        parse_lin_trig(t1, var)?,
        parse_lin_trig(t2, var)?,
        parse_lin_trig(t3, var)?,
    );
    if p1.2 < p2.2 {
        core::mem::swap(&mut p1, &mut p2);
    }
    let ((c1, k1, s1, b1), (c2, k2, s2, b2)) = (p1, p2);
    let same = c1 == c2;
    if k1 != k2 || (!same && !c1.checked_add(&c2).ok()?.is_zero()) {
        return None;
    }
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let ms = s1.checked_add(&s2).ok()?.checked_mul(&half).ok()?;
    let ds = s1.checked_sub(&s2).ok()?.checked_mul(&half).ok()?;
    if ms.is_zero() || ds.is_zero() {
        return None;
    }
    let mb = canon(&Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![b1.clone(), b2.clone()]),
    ]))
    .ok()?;
    let db = canon(&Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![b1, Expr::mul(vec![Expr::int(-1), b2])]),
    ]))
    .ok()?;
    let (fm, fd, sgn) = match (k1, same) {
        (FuncKind::Sin, true) => (FuncKind::Sin, FuncKind::Cos, 2),
        (FuncKind::Sin, false) => (FuncKind::Cos, FuncKind::Sin, 2),
        (FuncKind::Cos, true) => (FuncKind::Cos, FuncKind::Cos, 2),
        _ => (FuncKind::Sin, FuncKind::Sin, -2),
    };
    let (common, other) = if k3 == fm && s3 == ms && b3 == mb {
        ((fm, ms, mb), (fd, ds, db))
    } else if k3 == fd && s3 == ds && b3 == db {
        ((fd, ds, db), (fm, ms, mb))
    } else {
        return None;
    };
    finish_ap_triple(&c1, &c3, sgn, common, other, var)
}

fn finish_ap_triple(
    c1: &QuadSurd,
    c3: &QuadSurd,
    sgn: i64,
    common: (FuncKind, Rat, Expr),
    other: (FuncKind, Rat, Expr),
    var: &SymbolId,
) -> Option<(Vec<(Expr, Expr)>, Expr)> {
    let scale = c1.checked_mul(&qrat(sgn)).ok()?;
    let rhs = qrat(0).checked_sub(c3).ok()?.checked_div(&scale).ok()?;
    let mut fams = Vec::new();
    for (fk, sl, sh, val) in [
        (common.0, &common.1, &common.2, &qrat(0)),
        (other.0, &other.1, &other.2, &rhs),
    ] {
        if let ValueFamilies::Families(raw) = m3_trig_eq_values::solve_value(fk, val) {
            push_shifted(&mut fams, raw, sl, sh)?;
        }
    }
    let mk_arg = |sl: &Rat, sh: &Expr| {
        Expr::add(vec![
            Expr::mul(vec![rat_expr(sl), Expr::Symbol(var.clone())]),
            sh.clone(),
        ])
    };
    let f1 = Expr::func(common.0, vec![mk_arg(&common.1, &common.2)]);
    let f2 = Expr::add(vec![
        Expr::func(other.0, vec![mk_arg(&other.1, &other.2)]),
        Expr::mul(vec![Expr::int(-1), rhs.to_expr()]),
    ]);
    Some((fams, Expr::mul(vec![scale.to_expr(), f1, f2])))
}
