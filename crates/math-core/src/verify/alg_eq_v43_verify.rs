//! Independent TCB verifier for v4.3.0 univariate equation fallback routes:
//! 1. Negative / high-power quadratic trinomials (`a*x^(2k) + b*x^k + c = 0`).
//! 2. Square-root quotient (`sqrt(A)/sqrt(B) = sqrt(C)/sqrt(D)`) and
//!    nested square-root (`sqrt(P + c*sqrt(Q)) = k*sqrt(R)` or `= R`).
//! 3. Isolated real constant linear equations (`x = C`).
//!
//! Zero solver imports: independently re-derives every algebraic consequence,
//! checks every claimed root, and certifies exact real-root completeness.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, Completeness, Expr, FuncKind, RelOp, Root, Step, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::obligations::VerificationContext;

/// Verifies `RootIsolation` or `NoSolutionProof` steps produced by v4.3.0 routes.
pub(super) fn check(ctx: &VerificationContext<'_>, _step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real {
        return false;
    }
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return false;
    };
    let syms = ctx.original_problem.free_symbols();
    if syms.len() != 1 {
        return false;
    }
    let Some(var) = syms.into_iter().next() else {
        return false;
    };
    check_power_trinomial(ctx, left, right, &var)
        || check_sqrt_quotient(ctx, left, right, &var)
        || check_nested_sqrt(ctx, left, right, &var)
        || check_isolated_const_linear(ctx, left, right, &var)
}

fn check_power_trinomial(
    ctx: &VerificationContext<'_>,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> bool {
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let Some((a, b, c, k)) = parse_trinomial_tcb(&diff, var) else {
        return false;
    };
    let Some(disc) = b.checked_mul(&b).ok().and_then(|bb| {
        a.checked_mul(&c)
            .ok()
            .and_then(|ac| ac.checked_mul(&Rat::from_i64(4)).ok())
            .and_then(|f| bb.checked_sub(&f).ok())
    }) else {
        return false;
    };
    let abs_k = u32::try_from(k.unsigned_abs()).unwrap_or(1);
    let expected_count = count_real_trinomial_roots(&a, &b, &disc, k, abs_k);
    let Some(expected_count) = expected_count else {
        return false;
    };
    match ctx.answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => expected_count == 0,
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }) if roots.len() == expected_count => {
            if roots.iter().any(|r| r.multiplicity != 1) || !distinct_roots(roots) {
                return false;
            }
            roots.iter().all(|r| {
                let Some(rv) = super::exact_eval::constant_rational(&r.expr) else {
                    return false;
                };
                if k < 0 && rv.is_zero() {
                    return false;
                }
                let Ok(ki) = i32::try_from(k) else {
                    return false;
                };
                let Ok(t) = rv.checked_pow(ki) else {
                    return false;
                };
                let Ok(t2) = t.checked_mul(&t) else {
                    return false;
                };
                let Ok(val) = a
                    .checked_mul(&t2)
                    .and_then(|x| x.checked_add(&b.checked_mul(&t)?))
                    .and_then(|x| x.checked_add(&c))
                else {
                    return false;
                };
                val.is_zero()
            })
        }
        _ => false,
    }
}

fn count_real_trinomial_roots(a: &Rat, b: &Rat, disc: &Rat, k: i64, abs_k: u32) -> Option<usize> {
    if disc.is_negative() {
        return Some(0);
    }
    let sqrt_d = disc.checked_exact_sqrt().ok()??;
    let two_a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    let mut ts = vec![
        b.neg_val()
            .checked_sub(&sqrt_d)
            .ok()?
            .checked_div(&two_a)
            .ok()?,
    ];
    if !sqrt_d.is_zero() {
        ts.push(
            b.neg_val()
                .checked_add(&sqrt_d)
                .ok()?
                .checked_div(&two_a)
                .ok()?,
        );
    }
    let mut count = 0;
    for t in ts {
        if t.is_zero() {
            if k > 0 {
                count += 1;
            }
        } else if abs_k.is_multiple_of(2) {
            if t.is_positive() {
                count += 2;
            }
        } else {
            count += 1;
        }
    }
    Some(count)
}

fn parse_trinomial_tcb(diff: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Rat, i64)> {
    let mut by_exp: BTreeMap<i64, Rat> = BTreeMap::new();
    collect_add_terms(diff, var, &Rat::one(), &mut by_exp)?;
    let exps: Vec<i64> = by_exp.keys().copied().filter(|&e| e != 0).collect();
    if exps.len() != 2 {
        return None;
    }
    let k = if exps[0] == 2 * exps[1] {
        exps[1]
    } else if exps[1] == 2 * exps[0] {
        exps[0]
    } else {
        return None;
    };
    if !(2..=12).contains(&k.unsigned_abs()) {
        return None;
    }
    Some((
        by_exp.get(&(2 * k))?.clone(),
        by_exp.get(&k)?.clone(),
        by_exp.get(&0).cloned().unwrap_or_else(Rat::zero),
        k,
    ))
}

fn collect_add_terms(
    expr: &Expr,
    var: &SymbolId,
    scale: &Rat,
    out: &mut BTreeMap<i64, Rat>,
) -> Option<()> {
    match expr {
        Expr::Add(xs) => {
            for x in xs {
                collect_add_terms(x, var, scale, out)?;
            }
            Some(())
        }
        Expr::Mul(xs) if xs.len() == 2 && xs[0] == Expr::int(-1) => {
            collect_add_terms(&xs[1], var, &scale.neg_val(), out)
        }
        other => {
            let (c, e) = mono_pow_tcb(other, var)?;
            let sc = c.checked_mul(scale).ok()?;
            let next = out
                .get(&e)
                .cloned()
                .unwrap_or_else(Rat::zero)
                .checked_add(&sc)
                .ok()?;
            if next.is_zero() {
                out.remove(&e);
            } else {
                out.insert(e, next);
            }
            Some(())
        }
    }
}

fn mono_pow_tcb(expr: &Expr, var: &SymbolId) -> Option<(Rat, i64)> {
    if let Some(r) = super::exact_eval::constant_rational(expr) {
        return Some((r, 0));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some((Rat::one(), 1)),
        Expr::Pow(b, e) if matches!(b.as_ref(), Expr::Symbol(s) if s == var) => {
            let er = super::exact_eval::constant_rational(e).filter(Rat::is_integer)?;
            Some((Rat::one(), er.numer().to_i64()?))
        }
        Expr::Mul(xs) => {
            let (mut coeff, mut exp) = (Rat::one(), 0_i64);
            for x in xs {
                let (c, e) = mono_pow_tcb(x, var)?;
                coeff = coeff.checked_mul(&c).ok()?;
                exp = exp.checked_add(e)?;
            }
            Some((coeff, exp))
        }
        _ => None,
    }
}

fn check_sqrt_quotient(
    ctx: &VerificationContext<'_>,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> bool {
    let (Some((a, b)), Some((c, d))) = (parse_sqrt_ratio_tcb(left), parse_sqrt_ratio_tcb(right))
    else {
        return false;
    };
    let poly_expr = Expr::add(vec![
        Expr::mul(vec![a.clone(), d.clone()]),
        Expr::mul(vec![Expr::int(-1), b.clone(), c.clone()]),
    ]);
    verify_poly_filtered_roots(ctx, var, &poly_expr, |pt| {
        let eval = |e: &Expr| super::exact_eval::eval_at_point(e, var, pt);
        let (Some(va), Some(vb), Some(vc), Some(vd)) = (eval(&a), eval(&b), eval(&c), eval(&d))
        else {
            return false;
        };
        let nn = |v: &QuadSurd| v.sign_real().is_ok_and(|o| o != core::cmp::Ordering::Less);
        let pos = |v: &QuadSurd| {
            v.sign_real()
                .is_ok_and(|o| o == core::cmp::Ordering::Greater)
        };
        nn(&va)
            && pos(&vb)
            && nn(&vc)
            && pos(&vd)
            && va
                .checked_mul(&vd)
                .ok()
                .zip(vb.checked_mul(&vc).ok())
                .is_some_and(|(x, y)| x == y)
    })
}

fn parse_sqrt_ratio_tcb(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut num, mut den) = (None, None);
    for item in items {
        match item {
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && num.is_none() => {
                num = Some(a[0].clone());
            }
            Expr::Pow(b, e)
                if super::exact_eval::constant_rational(e)
                    .is_some_and(|r| r == Rat::from_i64(-1))
                    && matches!(b.as_ref(), Expr::Func(FuncKind::Sqrt, a) if a.len() == 1)
                    && den.is_none() =>
            {
                if let Expr::Func(FuncKind::Sqrt, a) = b.as_ref() {
                    den = Some(a[0].clone());
                }
            }
            _ => return None,
        }
    }
    num.zip(den)
}

fn check_nested_sqrt(
    ctx: &VerificationContext<'_>,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> bool {
    let parsed = parse_nested_tcb(left, right).or_else(|| parse_nested_tcb(right, left));
    let Some((p, c, q, k, r, rhs_is_sqrt)) = parsed else {
        return false;
    };
    let Ok(k2) = k.checked_mul(&k) else {
        return false;
    };
    let Ok(c2) = c.checked_mul(&c) else {
        return false;
    };
    let rhs_sq = if rhs_is_sqrt {
        Expr::mul(vec![Expr::Rat(k2.clone()), r.clone()])
    } else {
        Expr::pow(r.clone(), Expr::int(2))
    };
    let shifted = Expr::add(vec![rhs_sq, Expr::mul(vec![Expr::int(-1), p.clone()])]);
    let poly_expr = Expr::add(vec![
        Expr::pow(shifted, Expr::int(2)),
        Expr::mul(vec![Expr::int(-1), Expr::Rat(c2.clone()), q.clone()]),
    ]);
    verify_poly_filtered_roots(ctx, var, &poly_expr, |pt| {
        let eval = |e: &Expr| super::exact_eval::eval_at_point(e, var, pt);
        let (Some(vp), Some(vq), Some(vr)) = (eval(&p), eval(&q), eval(&r)) else {
            return false;
        };
        if vq.sign_real().ok() == Some(core::cmp::Ordering::Less)
            || vr.sign_real().ok() == Some(core::cmp::Ordering::Less)
            || (rhs_is_sqrt && k.is_negative())
        {
            return false;
        }
        let rhs_sq_v = if rhs_is_sqrt {
            QuadSurd::from_rat(&k2).checked_mul(&vr).ok()
        } else {
            vr.checked_mul(&vr).ok()
        };
        let Some(lhs_inner) = rhs_sq_v.and_then(|v| v.checked_sub(&vp).ok()) else {
            return false;
        };
        if lhs_inner
            .checked_mul(&QuadSurd::from_rat(&c))
            .ok()
            .and_then(|x| x.sign_real().ok())
            == Some(core::cmp::Ordering::Less)
        {
            return false;
        }
        lhs_inner
            .checked_mul(&lhs_inner)
            .ok()
            .zip(QuadSurd::from_rat(&c2).checked_mul(&vq).ok())
            .is_some_and(|(a, b)| a == b)
    })
}

fn parse_nested_tcb(left: &Expr, right: &Expr) -> Option<(Expr, Rat, Expr, Rat, Expr, bool)> {
    let Expr::Func(FuncKind::Sqrt, outer) = left else {
        return None;
    };
    if outer.len() != 1 {
        return None;
    }
    let Expr::Add(terms) = &outer[0] else {
        return None;
    };
    let (mut inner_sqrt, mut rest) = (None, Vec::new());
    for t in terms {
        if let Some((c, q)) = scaled_sqrt_tcb(t) {
            if inner_sqrt.is_some() {
                return None;
            }
            inner_sqrt = Some((c, q));
        } else {
            rest.push(t.clone());
        }
    }
    let (c, q) = inner_sqrt?;
    let p = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    if let Some((k, r)) = scaled_sqrt_tcb(right) {
        Some((p, c, q, k, r, true))
    } else {
        Some((p, c, q, Rat::one(), right.clone(), false))
    }
}

fn scaled_sqrt_tcb(expr: &Expr) -> Option<(Rat, Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => Some((Rat::one(), a[0].clone())),
        Expr::Mul(xs) => {
            let (mut coeff, mut rad) = (Rat::one(), None);
            for x in xs {
                if let Some(r) = super::exact_eval::constant_rational(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if let Expr::Func(FuncKind::Sqrt, a) = x
                    && a.len() == 1
                    && rad.is_none()
                {
                    rad = Some(a[0].clone());
                } else {
                    return None;
                }
            }
            rad.map(|r| (coeff, r))
        }
        _ => None,
    }
}

fn verify_poly_filtered_roots<F: Fn(&QuadSurd) -> bool>(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    poly_expr: &Expr,
    holds: F,
) -> bool {
    let Ok(Some(uni)) = UniPoly::from_expr(poly_expr, var) else {
        return false;
    };
    if uni.is_zero() || uni.degree().is_none_or(|d| d == 0 || d > 4) {
        return false;
    }
    let Some(all_roots) = super::interval_scan::roots_of(&uni) else {
        return false;
    };
    let expected: Vec<QuadSurd> = all_roots.into_iter().filter(|r| holds(r)).collect();
    match ctx.answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => expected.is_empty(),
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }) if roots.len() == expected.len() => {
            if roots.iter().any(|r| r.multiplicity != 1) || !distinct_roots(roots) {
                return false;
            }
            roots.iter().all(|r| {
                super::exact_eval::constant_expr_value(&r.expr)
                    .is_some_and(|v| expected.contains(&v))
            })
        }
        _ => false,
    }
}

fn check_isolated_const_linear(
    ctx: &VerificationContext<'_>,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> bool {
    let rhs = if matches!(left, Expr::Symbol(s) if s == var) && right.free_symbols().is_empty() {
        right
    } else if matches!(right, Expr::Symbol(s) if s == var) && left.free_symbols().is_empty() {
        left
    } else {
        return false;
    };
    if super::domain_check_const::reject_unsatisfiable_const(rhs, BaseSet::Real).is_err() {
        return false;
    }
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    roots.len() == 1
        && roots[0].multiplicity == 1
        && roots[0].expr.free_symbols().is_empty()
        && (super::eval::eval_diff_is_zero(&roots[0].expr, rhs)
            || super::trans_const_eq_holds(&roots[0].expr, rhs))
}

fn distinct_roots(roots: &[Root]) -> bool {
    for i in 0..roots.len() {
        for j in (i + 1)..roots.len() {
            if super::trans_const_eq_holds(&roots[i].expr, &roots[j].expr) {
                return false;
            }
        }
    }
    true
}
