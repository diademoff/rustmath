//! Geometric area helper systems: 2D vector Heron area and right-triangle altitude area.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::surd::const_rat;

/// Solves `eval_where(S, {u,v in R^2, |u|=a, |v|=b, |u +/- v|=c, S = k*|det(u,v)|})`.
pub(in super::super) fn try_solve_vector_heron(
    target: &Expr,
    rels: &[Expr],
) -> Result<Option<(Expr, Vec<Expr>)>, Unsupported> {
    let Expr::Symbol(s_var) = target else {
        return Ok(None);
    };
    let Some((u, v, scale)) = find_det_area_formula(rels, s_var) else {
        return Ok(None);
    };
    let Some((a, b, c, is_sum)) = extract_vector_norms(rels, &u, &v)? else {
        return Ok(None);
    };
    let Some(det2) = heron_det_squared(&a, &b, &c, is_sum) else {
        return Ok(None);
    };
    let val = QuadSurd::from_sqrt_rat(&det2)?
        .checked_mul(&QuadSurd::from_rat(&scale))?
        .to_expr();
    Ok(Some((canon(&val)?, vec![val])))
}

fn extract_vector_norms(
    rels: &[Expr],
    u: &SymbolId,
    v: &SymbolId,
) -> Result<Option<(Rat, Rat, Rat, bool)>, Unsupported> {
    let (mut nu, mut nv, mut nd, mut is_sum) = (None, None, None, false);
    let pu = MultiPoly::var(u.clone());
    let pv = MultiPoly::var(v.clone());
    let p_uv = pu.checked_sub(&pv)?;
    let p_vu = pv.checked_sub(&pu)?;
    let p_sum = pu.checked_add(&pv)?;
    for rel in rels {
        let Some((arg, val)) = match_abs_eq_pos(rel) else {
            continue;
        };
        let Some(poly) = MultiPoly::from_expr(arg)? else {
            continue;
        };
        if poly == pu {
            nu = Some(val);
        } else if poly == pv {
            nv = Some(val);
        } else if poly == p_uv || poly == p_vu {
            nd = Some(val);
            is_sum = false;
        } else if poly == p_sum {
            nd = Some(val);
            is_sum = true;
        }
    }
    Ok(match (nu, nv, nd) {
        (Some(a), Some(b), Some(c)) => Some((a, b, c, is_sum)),
        _ => None,
    })
}

fn match_abs_eq_pos(rel: &Expr) -> Option<(&Expr, Rat)> {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = rel else {
        return None;
    };
    let (abs_e, val) = if let Some(r) = const_rat(rhs) {
        (lhs.as_ref(), r)
    } else {
        let r = const_rat(lhs)?;
        (rhs.as_ref(), r)
    };
    let Expr::Func(FuncKind::Abs, args) = abs_e else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    val.is_positive().then_some((arg, val))
}

fn heron_det_squared(a: &Rat, b: &Rat, c: &Rat, is_sum: bool) -> Option<Rat> {
    let (a2, b2, c2) = (
        a.checked_mul(a).ok()?,
        b.checked_mul(b).ok()?,
        c.checked_mul(c).ok()?,
    );
    let dot_num = if is_sum {
        c2.checked_sub(&a2).ok()?.checked_sub(&b2).ok()?
    } else {
        a2.checked_add(&b2).ok()?.checked_sub(&c2).ok()?
    };
    let dot = dot_num.checked_div(&Rat::from_i64(2)).ok()?;
    let det2 = a2
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&dot.checked_mul(&dot).ok()?)
        .ok()?;
    det2.is_positive().then_some(det2)
}

/// Solves right-triangle altitude area `{b > 0, (h*b)/sqrt(h^2+b^2) = alt, S = expr(b)}`.
pub(in super::super) fn try_solve_altitude_area(
    rels: &[Expr],
) -> Result<Option<(Expr, Vec<Expr>)>, Unsupported> {
    let Some((b_var, alt_eq, rhs_s)) = parse_altitude_system(rels) else {
        return Ok(None);
    };
    let Some(b_val) = solve_altitude_var(alt_eq, &b_var) else {
        return Ok(None);
    };
    let sub = crate::verify::domain_check_substitute(rhs_s, &b_var, &b_val.to_expr());
    Ok(Some((canon(&sub)?, vec![sub])))
}

fn parse_altitude_system(rels: &[Expr]) -> Option<(SymbolId, &Expr, &Expr)> {
    if rels.len() != 3 {
        return None;
    }
    let (mut pos_var, mut alt_eq, mut rhs_s) = (None, None, None);
    for rel in rels {
        match rel {
            Expr::Rel(RelOp::Gt, l, r) if const_rat(r).is_some_and(|v| v.is_zero()) => {
                let Expr::Symbol(s) = l.as_ref() else {
                    return None;
                };
                pos_var = Some(s.clone());
            }
            Expr::Rel(RelOp::Lt, l, r) if const_rat(l).is_some_and(|v| v.is_zero()) => {
                let Expr::Symbol(s) = r.as_ref() else {
                    return None;
                };
                pos_var = Some(s.clone());
            }
            Expr::Rel(RelOp::Eq, l, r) if matches!(l.as_ref(), Expr::Symbol(s) if s.as_str() == "S") =>
            {
                rhs_s = Some(r.as_ref());
            }
            Expr::Rel(RelOp::Eq, l, r) if matches!(r.as_ref(), Expr::Symbol(s) if s.as_str() == "S") =>
            {
                rhs_s = Some(l.as_ref());
            }
            Expr::Rel(RelOp::Eq, _, _) => alt_eq = Some(rel),
            _ => return None,
        }
    }
    Some((pos_var?, alt_eq?, rhs_s?))
}

fn solve_altitude_var(eq: &Expr, var: &SymbolId) -> Option<QuadSurd> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (quot, rhs_v) = if let Some(rv) = const_rat(r) {
        (l.as_ref(), rv)
    } else {
        let rv = const_rat(l)?;
        (r.as_ref(), rv)
    };
    if !rhs_v.is_positive() {
        return None;
    }
    let (num_e, rad_e) = parse_over_sqrt(quot)?;
    let num_p = UniPoly::from_expr(&num_e, var).ok()??;
    let rad_p = UniPoly::from_expr(&rad_e, var).ok()??;
    if num_p.degree() != Some(1)
        || !num_p.coeff(0).is_zero()
        || rad_p.degree() != Some(2)
        || !rad_p.coeff(1).is_zero()
    {
        return None;
    }
    let (c1, p, q) = (num_p.coeff(1), rad_p.coeff(2), rad_p.coeff(0));
    let rhs2 = rhs_v.checked_mul(&rhs_v).ok()?;
    let denom = c1
        .checked_mul(&c1)
        .ok()?
        .checked_sub(&rhs2.checked_mul(&p).ok()?)
        .ok()?;
    if !denom.is_positive() || !q.is_positive() {
        return None;
    }
    QuadSurd::from_sqrt_rat(&rhs2.checked_mul(&q).ok()?.checked_div(&denom).ok()?).ok()
}

fn parse_over_sqrt(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut num_parts, mut rad) = (Vec::new(), None);
    for item in items {
        if let Expr::Pow(base, exp) = item
            && const_rat(exp) == Some(Rat::from_i64(-1))
            && let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
            && args.len() == 1
            && rad.is_none()
        {
            rad = Some(args[0].clone());
        } else {
            num_parts.push(item.clone());
        }
    }
    let num = match num_parts.len() {
        0 => Expr::int(1),
        1 => num_parts.remove(0),
        _ => Expr::mul(num_parts),
    };
    Some((num, rad?))
}

fn find_det_area_formula(rels: &[Expr], s_var: &SymbolId) -> Option<(SymbolId, SymbolId, Rat)> {
    for rel in rels {
        let Expr::Rel(RelOp::Eq, l, r) = rel else {
            continue;
        };
        let rhs = if matches!(l.as_ref(), Expr::Symbol(s) if s == s_var) {
            r.as_ref()
        } else if matches!(r.as_ref(), Expr::Symbol(s) if s == s_var) {
            l.as_ref()
        } else {
            continue;
        };
        let (mut scale, mut det_node) = (Rat::one(), None);
        let items = match rhs {
            Expr::Mul(xs) => xs.as_slice(),
            other => core::slice::from_ref(other),
        };
        for item in items {
            if let Some(c) = const_rat(item) {
                scale = scale.checked_mul(&c).ok()?;
            } else if det_node.is_none() {
                det_node = Some(item);
            } else {
                return None;
            }
        }
        let Expr::Func(FuncKind::Abs, a) = det_node? else {
            continue;
        };
        let [Expr::Det(inner)] = a.as_slice() else {
            continue;
        };
        let Expr::FuncCall {
            name,
            order: 0,
            args,
        } = inner.as_ref()
        else {
            continue;
        };
        if name.as_str() == "tuple_expr"
            && let [Expr::Symbol(u), Expr::Symbol(v)] = args.as_slice()
            && u != v
            && scale.is_positive()
        {
            return Some((u.clone(), v.clone(), scale));
        }
    }
    None
}
