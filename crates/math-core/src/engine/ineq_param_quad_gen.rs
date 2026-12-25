//! General parametric quadratic inequality solver `A*x^2 + B*x + C op 0`
//! via leading-coefficient sign split (`A < 0, A = 0, A > 0`) and discriminant
//! trichotomy (`D < 0, D = 0, D > 0`).
#![forbid(unsafe_code)]

use crate::ast::{Answer, Expr, FuncKind, Guard, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::ineq_param::{
    Branch, branch, condition, flip, guard, linear_branches, obligation_for, ratio,
};
use super::ineq_param_quad::{all_reals, distinct_roots_answer, double_root_answer, no_solution};
use super::parametric::reduce_under_zero;
use super::parametric_guards::perfect_square_poly;
use super::parametric_helpers::substitute_parameters;
use super::poly_extract::num_error;

/// True when `a*x^2 + b*x + c op 0` can be solved by general discriminant splitting.
pub(super) fn supports_general_quadratic(
    coeffs: &std::collections::BTreeMap<u32, MultiPoly>,
    var: &SymbolId,
) -> bool {
    let Some(a) = coeffs.get(&2).filter(|p| !p.is_zero()) else {
        return false;
    };
    let b = coeffs.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let c = coeffs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    if a.as_constant().is_some() {
        return !b.to_expr().free_symbols().is_empty() || !c.to_expr().free_symbols().is_empty();
    }
    let a_syms = a.to_expr().free_symbols();
    if a_syms.len() != 1 || a_syms.contains(var) {
        return false;
    }
    let param = a_syms.iter().next().unwrap_or(var);
    a.degree_in(param) == 1 || (a.degree_in(param) == 2 && perfect_square_poly(a).is_some())
}

/// Builds complete parametric branches for `a*x^2 + b*x + c op 0`.
pub(super) fn general_quadratic_branches(
    op: RelOp,
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    if let Some(a_rat) = a.as_constant() {
        if a_rat.is_zero() {
            return Ok(Vec::new());
        }
        let (eff_op, ea, eb, ec) = if a_rat.is_negative() {
            (
                flip(op),
                a.checked_neg()?,
                b.checked_neg()?,
                c.checked_neg()?,
            )
        } else {
            (op, a.clone(), b.clone(), c.clone())
        };
        return disc_branches(Vec::new(), eff_op, &ea, &eb, &ec, false, var);
    }
    if let Some((q, scale)) = perfect_square_poly(a) {
        let mut out = Vec::new();
        let neg_lead = scale.is_negative();
        let eff_op = if neg_lead { flip(op) } else { op };
        out.extend(disc_branches(
            vec![guard(RelOp::Neq, &q)?],
            eff_op,
            a,
            b,
            c,
            neg_lead,
            var,
        )?);
        let red_b = reduce_under_zero(b, &q)?;
        let red_c = reduce_under_zero(c, &q)?;
        out.extend(zero_lead_branches(
            op,
            &red_b,
            &red_c,
            guard(RelOp::Eq, &q)?,
            var,
        )?);
        return Ok(out);
    }
    let mut out = Vec::new();
    let g_pos = guard(RelOp::Gt, a)?;
    let g_neg = guard(RelOp::Lt, a)?;
    let g_zero = guard(RelOp::Eq, a)?;
    out.extend(disc_branches(vec![g_pos], op, a, b, c, false, var)?);
    out.extend(disc_branches(vec![g_neg], flip(op), a, b, c, true, var)?);
    let red_b = reduce_under_zero(b, a)?;
    let red_c = reduce_under_zero(c, a)?;
    out.extend(zero_lead_branches(op, &red_b, &red_c, g_zero, var)?);
    Ok(out)
}

fn zero_lead_branches(
    op: RelOp,
    red_b: &MultiPoly,
    red_c: &MultiPoly,
    g_zero: Guard,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    if red_b.is_zero() {
        return super::ineq_param::zero_branches_pub(op, red_c, g_zero, var);
    }
    if let Some(br) = red_b.as_constant() {
        let root = ratio(&red_c.checked_neg()?, red_b)?;
        let cond = condition(vec![g_zero]);
        let eff = if br.is_negative() { flip(op) } else { op };
        let sub_root = canon(&substitute_parameters(&root, &cond))?;
        let ans = super::ineq_param_quad::ray(var, eff, sub_root)?;
        let obl = obligation_for(&ans);
        return Ok(vec![branch(cond, ans, obl)]);
    }
    let mut sub = linear_branches(op, red_b, red_c, var)?;
    for b_item in &mut sub {
        let mut guards = vec![g_zero.clone()];
        guards.extend(b_item.condition.guards().iter().cloned());
        b_item.condition = condition(guards);
        b_item.domain = super::ineq_param::domain_of(&b_item.condition);
    }
    Ok(sub)
}

fn disc_branches(
    prefix: Vec<Guard>,
    eff_op: RelOp,
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    neg_lead: bool,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    let four = Rat::from_i64(4);
    let disc = b
        .checked_mul(b)?
        .checked_sub(&a.checked_mul(c)?.checked_scale(&four)?)?;
    if let Some(d_rat) = disc.as_constant() {
        let sign = if d_rat.is_positive() {
            RelOp::Gt
        } else if d_rat.is_negative() {
            RelOp::Lt
        } else {
            RelOp::Eq
        };
        return Ok(vec![make_disc_branch(
            prefix, eff_op, a, b, &disc, sign, neg_lead, var,
        )?]);
    }
    if let Some(const_sign) = definite_univariate_sign(&disc) {
        return Ok(vec![make_disc_branch(
            prefix, eff_op, a, b, &disc, const_sign, neg_lead, var,
        )?]);
    }
    if let Some((q, scale)) = perfect_square_poly(&disc) {
        return square_disc_branches(prefix, eff_op, (a, b, &disc), (&q, &scale), neg_lead, var);
    }
    let mut sat = Vec::with_capacity(3);
    let (guard_poly, flip_guard) = strip_prefix_sign_factors(&disc, &prefix);
    for sign in [RelOp::Lt, RelOp::Eq, RelOp::Gt] {
        let g_sign = if flip_guard { flip(sign) } else { sign };
        let mut guards = prefix.clone();
        guards.push(guard(g_sign, &guard_poly)?);
        if guards_satisfiable(&guards) {
            sat.push((sign, guards));
        }
    }
    let mut out = Vec::with_capacity(sat.len());
    let single = sat.len() == 1;
    for (sign, guards) in sat {
        let use_guards = if single { prefix.clone() } else { guards };
        out.push(make_disc_branch(
            use_guards, eff_op, a, b, &disc, sign, neg_lead, var,
        )?);
    }
    Ok(out)
}

fn square_disc_branches(
    prefix: Vec<Guard>,
    eff_op: RelOp,
    polys: (&MultiPoly, &MultiPoly, &MultiPoly),
    sq: (&MultiPoly, &Rat),
    neg_lead: bool,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    let (a, b, disc) = polys;
    let (q, scale) = sq;
    if scale.is_positive()
        && let Ok(Some(sqrt_scale)) = scale.checked_exact_sqrt()
    {
        let q_s = q.checked_scale(&sqrt_scale)?;
        return perfect_square_disc_branches(prefix, eff_op, a, b, &q_s, neg_lead, var);
    }
    let nz_sign = if scale.is_positive() {
        RelOp::Gt
    } else {
        RelOp::Lt
    };
    let (mut g_nz, mut g_eq) = (prefix.clone(), prefix.clone());
    g_nz.push(guard(RelOp::Neq, q)?);
    g_eq.push(guard(RelOp::Eq, q)?);
    let (nz_ok, eq_ok) = (guards_satisfiable(&g_nz), guards_satisfiable(&g_eq));
    let mut out = Vec::new();
    if nz_ok && !eq_ok {
        out.push(make_disc_branch(
            prefix, eff_op, a, b, disc, nz_sign, neg_lead, var,
        )?);
        return Ok(out);
    }
    if nz_ok {
        out.push(make_disc_branch(
            g_nz, eff_op, a, b, disc, nz_sign, neg_lead, var,
        )?);
    }
    if eq_ok {
        out.push(make_disc_branch(
            g_eq,
            eff_op,
            a,
            b,
            disc,
            RelOp::Eq,
            neg_lead,
            var,
        )?);
    }
    Ok(out)
}

/// Divides out factors of `poly` whose strict sign (`>` or `<`) is already fixed by `prefix`.
fn strip_prefix_sign_factors(poly: &MultiPoly, prefix: &[Guard]) -> (MultiPoly, bool) {
    let mut cur = poly.clone();
    let mut flipped = false;
    for _ in 0..4 {
        let mut divided = false;
        for g in prefix {
            if !matches!(g.op(), RelOp::Gt | RelOp::Lt) {
                continue;
            }
            let Ok(Some(gp)) = MultiPoly::from_expr(g.lhs()) else {
                continue;
            };
            if gp.is_zero() || gp.as_constant().is_some() {
                continue;
            }
            if let Ok(Some(q)) = cur.exact_div_by(&gp)
                && !q.is_zero()
                && q.as_constant().is_none()
            {
                cur = q;
                if g.op() == RelOp::Lt {
                    flipped = !flipped;
                }
                divided = true;
                break;
            }
        }
        if !divided {
            break;
        }
    }
    (cur, flipped)
}

fn perfect_square_disc_branches(
    prefix: Vec<Guard>,
    eff_op: RelOp,
    a: &MultiPoly,
    b: &MultiPoly,
    q_s: &MultiPoly,
    neg_lead: bool,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    let two_a = a.checked_scale(&Rat::from_i64(2))?;
    let neg_b = b.checked_neg()?;
    let r_minus = ratio(&neg_b.checked_sub(q_s)?, &two_a)?;
    let r_plus = ratio(&neg_b.checked_add(q_s)?, &two_a)?;
    let r_mid = ratio(&neg_b, &two_a)?;
    let mut sat = Vec::with_capacity(3);
    for sign in [RelOp::Lt, RelOp::Eq, RelOp::Gt] {
        let mut guards = prefix.clone();
        guards.push(guard(sign, q_s)?);
        if guards_satisfiable(&guards) {
            sat.push((sign, guards));
        }
    }
    let single = sat.len() == 1;
    let mut out = Vec::with_capacity(sat.len());
    for (sign, guards) in sat {
        let cond = condition(if single { prefix.clone() } else { guards });
        let ans = if sign == RelOp::Eq {
            let root = canon(&substitute_parameters(&r_mid, &cond))?;
            double_root_answer(eff_op, root, var)?
        } else {
            // `r_plus - r_minus = q_s / a`. It is positive iff `(sign == Gt) != neg_lead`.
            let (lo_raw, hi_raw) = if (sign == RelOp::Gt) != neg_lead {
                (&r_minus, &r_plus)
            } else {
                (&r_plus, &r_minus)
            };
            let lo = canon(&substitute_parameters(lo_raw, &cond))?;
            let hi = canon(&substitute_parameters(hi_raw, &cond))?;
            distinct_roots_answer(eff_op, lo, hi, var)?
        };
        let obl = obligation_for(&ans);
        out.push(branch(cond, ans, obl));
    }
    Ok(out)
}

/// Returns false when a univariate single-parameter conjunction of polynomial guards is unsatisfiable over `R`.
fn guards_satisfiable(guards: &[Guard]) -> bool {
    let mut syms = std::collections::BTreeSet::new();
    for g in guards {
        syms.extend(g.lhs().free_symbols());
    }
    if syms.len() != 1 {
        return true;
    }
    let Some(param) = syms.into_iter().next() else {
        return true;
    };
    let mut parsed = Vec::with_capacity(guards.len());
    let mut crit = Vec::new();
    for g in guards {
        let Ok(Some(poly)) = UniPoly::from_expr(g.lhs(), &param) else {
            return true;
        };
        let Ok(roots) = super::ineq_extra::roots_of(&poly) else {
            return true;
        };
        crit.extend(roots);
        parsed.push((g.op(), poly));
    }
    let Ok(crit) = super::ineq_extra::sorted_roots(crit) else {
        return true;
    };
    let one = crate::canon::surd::QuadSurd::from_rat(&Rat::one());
    let mut samples = crit.clone();
    if let Some(first) = crit.first() {
        if let Ok(lo) = first.checked_sub(&one) {
            samples.push(lo);
        }
        for pair in crit.windows(2) {
            if let Ok(mid) = super::ineq_extra::sample_between(&pair[0], &pair[1]) {
                samples.push(mid);
            }
        }
        if let Some(last) = crit.last()
            && let Ok(hi) = last.checked_add(&one)
        {
            samples.push(hi);
        }
    } else {
        samples.push(crate::canon::surd::QuadSurd::from_rat(&Rat::zero()));
    }
    samples.iter().any(|pt| {
        parsed.iter().all(|(op, poly)| {
            poly.eval_surd(pt)
                .ok()
                .and_then(|v| v.sign_real().ok())
                .is_some_and(|s| super::ineq_extra::holds(*op, s))
        })
    })
}

#[allow(clippy::too_many_arguments)]
fn make_disc_branch(
    guards: Vec<Guard>,
    eff_op: RelOp,
    a: &MultiPoly,
    b: &MultiPoly,
    disc: &MultiPoly,
    sign: RelOp,
    neg_lead: bool,
    var: &SymbolId,
) -> Result<Branch, Unsupported> {
    let cond = condition(guards);
    let ans = match sign {
        RelOp::Lt => {
            if matches!(eff_op, RelOp::Gt | RelOp::Ge | RelOp::Neq) {
                all_reals(var)
            } else {
                no_solution()
            }
        }
        RelOp::Eq => {
            let two_a = a.checked_scale(&Rat::from_i64(2))?;
            let root_raw = ratio(&b.checked_neg()?, &two_a)?;
            let root = canon(&substitute_parameters(&root_raw, &cond))?;
            double_root_answer(eff_op, root, var)?
        }
        RelOp::Gt => {
            let (lo, hi) = quad_roots_expr(a, b, disc, neg_lead)?;
            let lo_c = canon(&substitute_parameters(&lo, &cond))?;
            let hi_c = canon(&substitute_parameters(&hi, &cond))?;
            distinct_roots_answer(eff_op, lo_c, hi_c, var)?
        }
        _ => Answer::NoSolution {
            base_set: crate::ast::BaseSet::Real,
        },
    };
    let obl = obligation_for(&ans);
    Ok(branch(cond, ans, obl))
}

fn quad_roots_expr(
    a: &MultiPoly,
    b: &MultiPoly,
    disc: &MultiPoly,
    neg_lead: bool,
) -> Result<(Expr, Expr), Unsupported> {
    let two_a = a.checked_scale(&Rat::from_i64(2))?.to_expr();
    let inv_2a = Expr::pow(two_a, Expr::int(-1));
    let neg_b = b.checked_neg()?.to_expr();
    let sqrt_d = Expr::func(FuncKind::Sqrt, vec![disc.to_expr()]);
    let minus_sqrt = Expr::mul(vec![Expr::int(-1), sqrt_d.clone()]);
    let r_minus = canon(&Expr::mul(vec![
        Expr::add(vec![neg_b.clone(), minus_sqrt]),
        inv_2a.clone(),
    ]))?;
    let r_plus = canon(&Expr::mul(vec![Expr::add(vec![neg_b, sqrt_d]), inv_2a]))?;
    Ok(if neg_lead {
        (r_plus, r_minus)
    } else {
        (r_minus, r_plus)
    })
}

/// Returns `Some(Gt)` or `Some(Lt)` if `poly` is a univariate quadratic with negative discriminant.
fn definite_univariate_sign(poly: &MultiPoly) -> Option<RelOp> {
    let e = poly.to_expr();
    let syms = e.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let sym = syms.into_iter().next()?;
    let uni = UniPoly::from_expr(&e, &sym).ok()??;
    if uni.degree() != Some(2) {
        return None;
    }
    let b2 = uni.coeff(1).checked_mul(&uni.coeff(1)).ok()?;
    let ac4 = Rat::from_i64(4)
        .checked_mul(&uni.coeff(2))
        .ok()?
        .checked_mul(&uni.coeff(0))
        .ok()?;
    let d = b2.checked_sub(&ac4).ok()?;
    if !d.is_negative() {
        return None;
    }
    let _ = num_error;
    Some(if uni.coeff(2).is_positive() {
        RelOp::Gt
    } else {
        RelOp::Lt
    })
}
