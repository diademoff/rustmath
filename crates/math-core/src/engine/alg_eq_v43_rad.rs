//! Square-root quotient (`sqrt(A)/sqrt(B) = sqrt(C)/sqrt(D)`) and nested
//! square-root (`sqrt(P + c*sqrt(Q)) = k*sqrt(R)` or `= R`) equation solvers.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Constraint, Domain, Expr, FuncKind, Obligation, Root, Solution,
    SymbolId, Unsupported,
};
use crate::canon::canon_expand;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::alg_eq::{difference, real_roots};
use super::alg_eq_v43::build_eq_solution;
use super::poly_extract::rat_expr;

pub(super) fn try_sqrt_quotient(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Solution>, Unsupported> {
    let (Some((a, b)), Some((c, d))) = (parse_sqrt_ratio(left), parse_sqrt_ratio(right)) else {
        return Ok(None);
    };
    let poly_expr = canon_expand(&difference(
        &Expr::mul(vec![a.clone(), d.clone()]),
        &Expr::mul(vec![b.clone(), c.clone()]),
    ))?;
    let Some(uni) = UniPoly::from_expr(&poly_expr, var)? else {
        return Ok(None);
    };
    let guards = vec![
        Constraint::non_negative(a.clone()),
        Constraint::positive(b.clone()),
        Constraint::non_zero(Expr::func(FuncKind::Sqrt, vec![b.clone()])),
        Constraint::non_negative(c.clone()),
        Constraint::positive(d.clone()),
        Constraint::non_zero(Expr::func(FuncKind::Sqrt, vec![d.clone()])),
    ];
    filter_radical_candidates(input, var, &uni, guards, |pt| {
        let eval = |e: &Expr| crate::verify::eval_at_point(e, var, pt);
        let (Some(va), Some(vb), Some(vc), Some(vd)) = (eval(&a), eval(&b), eval(&c), eval(&d))
        else {
            return false;
        };
        let nonneg = |v: &QuadSurd| v.sign_real().is_ok_and(|o| o != core::cmp::Ordering::Less);
        let pos = |v: &QuadSurd| {
            v.sign_real()
                .is_ok_and(|o| o == core::cmp::Ordering::Greater)
        };
        nonneg(&va)
            && pos(&vb)
            && nonneg(&vc)
            && pos(&vd)
            && va
                .checked_mul(&vd)
                .ok()
                .zip(vb.checked_mul(&vc).ok())
                .is_some_and(|(lhs, rhs)| lhs == rhs)
    })
}

fn parse_sqrt_ratio(expr: &Expr) -> Option<(Expr, Expr)> {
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
                if as_rat(e).is_some_and(|r| r == Rat::from_i64(-1))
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

pub(super) fn try_nested_sqrt(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Solution>, Unsupported> {
    let parsed = parse_nested_pair(left, right).or_else(|| parse_nested_pair(right, left));
    let Some((p, c, q, k, r, rhs_is_sqrt)) = parsed else {
        return Ok(None);
    };
    let k2 = k
        .checked_mul(&k)
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    let c_sq = c
        .checked_mul(&c)
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    let rhs_sq = if rhs_is_sqrt {
        Expr::mul(vec![rat_expr(&k2), r.clone()])
    } else {
        Expr::pow(r.clone(), Expr::int(2))
    };
    let shifted = difference(&rhs_sq, &p);
    let poly_expr = canon_expand(&difference(
        &Expr::pow(shifted, Expr::int(2)),
        &Expr::mul(vec![rat_expr(&c_sq), q.clone()]),
    ))?;
    let Some(uni) = UniPoly::from_expr(&poly_expr, var)? else {
        return Ok(None);
    };
    let mut guards = vec![Constraint::non_negative(q.clone())];
    if let Expr::Func(FuncKind::Sqrt, outer) = left
        && outer.len() == 1
    {
        guards.push(Constraint::non_negative(outer[0].clone()));
    } else if let Expr::Func(FuncKind::Sqrt, outer) = right
        && outer.len() == 1
    {
        guards.push(Constraint::non_negative(outer[0].clone()));
    }
    if rhs_is_sqrt {
        guards.push(Constraint::non_negative(r.clone()));
    }
    filter_radical_candidates(input, var, &uni, guards, |pt| {
        nested_point_holds(&p, &c, &c_sq, &q, &k, &k2, &r, rhs_is_sqrt, var, pt)
    })
}

#[allow(clippy::too_many_arguments)]
fn nested_point_holds(
    p: &Expr,
    c: &Rat,
    c_sq: &Rat,
    q: &Expr,
    k: &Rat,
    k2: &Rat,
    r: &Expr,
    rhs_is_sqrt: bool,
    var: &SymbolId,
    pt: &QuadSurd,
) -> bool {
    let eval = |e: &Expr| crate::verify::eval_at_point(e, var, pt);
    let (Some(vp), Some(vq), Some(vr)) = (eval(p), eval(q), eval(r)) else {
        return false;
    };
    if vq.sign_real().ok() == Some(core::cmp::Ordering::Less)
        || vr.sign_real().ok() == Some(core::cmp::Ordering::Less)
        || (rhs_is_sqrt && k.is_negative())
    {
        return false;
    }
    let rhs_sq_v = if rhs_is_sqrt {
        QuadSurd::from_rat(k2).checked_mul(&vr).ok()
    } else {
        vr.checked_mul(&vr).ok()
    };
    let Some(lhs_inner) = rhs_sq_v.and_then(|v| v.checked_sub(&vp).ok()) else {
        return false;
    };
    if lhs_inner
        .checked_mul(&QuadSurd::from_rat(c))
        .ok()
        .and_then(|x| x.sign_real().ok())
        == Some(core::cmp::Ordering::Less)
    {
        return false;
    }
    lhs_inner
        .checked_mul(&lhs_inner)
        .ok()
        .zip(QuadSurd::from_rat(c_sq).checked_mul(&vq).ok())
        .is_some_and(|(a, b)| a == b)
}

fn parse_nested_pair(left: &Expr, right: &Expr) -> Option<(Expr, Rat, Expr, Rat, Expr, bool)> {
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
        if let Some((c, q)) = scaled_sqrt_node(t) {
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
    if let Some((k, r)) = scaled_sqrt_node(right) {
        Some((p, c, q, k, r, true))
    } else {
        Some((p, c, q, Rat::one(), right.clone(), false))
    }
}

fn scaled_sqrt_node(expr: &Expr) -> Option<(Rat, Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => Some((Rat::one(), a[0].clone())),
        Expr::Mul(xs) => {
            let (mut coeff, mut rad) = (Rat::one(), None);
            for x in xs {
                if let Some(r) = as_rat(x) {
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

fn filter_radical_candidates<F: Fn(&QuadSurd) -> bool>(
    input: &Expr,
    var: &SymbolId,
    uni: &UniPoly,
    guards: Vec<Constraint>,
    holds: F,
) -> Result<Option<Solution>, Unsupported> {
    if uni.is_zero() || uni.degree().is_none_or(|d| d == 0 || d > 4) {
        return Ok(None);
    }
    let ext = real_roots(uni)?;
    if ext.unresolved_real {
        return Ok(None);
    }
    let mut kept = Vec::new();
    for (expr, _) in ext.roots {
        let Some(pt) = QuadSurd::try_from_expr(&expr)? else {
            return Ok(None);
        };
        if holds(&pt) {
            kept.push(Root {
                expr,
                multiplicity: 1,
            });
        }
    }
    let mut domain = Domain::real();
    for g in guards {
        domain.insert(g);
    }
    let (answer, obligation) = if kept.is_empty() {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        (
            Answer::RootSet {
                roots: kept,
                completeness: Completeness::Complete,
            },
            Obligation::RootIsolation {
                degree: u8::try_from(uni.degree().unwrap_or(1)).unwrap_or(2),
            },
        )
    };
    Ok(Some(build_eq_solution(
        input, var, answer, obligation, domain, None,
    )))
}
