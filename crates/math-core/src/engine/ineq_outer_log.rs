//! Single outer-logarithm inequality solver for complex arguments (`exp`, `abs`,
//! radicals) and irrational surd bases (including `sqrt(p) +/- sqrt(q)`).
#![forbid(unsafe_code)]

#[path = "ineq_outer_log_parse.rs"]
mod parse;

use core::cmp::Ordering;

use crate::ast::{
    Answer, Condition, Constraint, Endpoint, Expr, FuncKind, Interval, MathConst, Opts, RelOp,
    SymbolId, Unsupported,
};
use crate::canon::interval::cmp_endpoint;
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use self::parse::{parse_outer_log, rat_to_i32};
use super::exp_subst_common::eval_const_rat;
use super::ineq_extra::{finish, holds, intervals_from_checks, relation, roots_of, sorted_roots};
use super::ineq_log_sum_parse::push_unique;
use super::kernels::KernelOutcome;

/// Solves `sum(const_logs) + c * log_B(A(x)) op const` by monotone reduction and
/// verified sub-inequality intersection.
pub(super) fn solve_outer_log(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    if op == RelOp::Eq {
        return Ok(None);
    }
    let Some(plan) = parse_outer_log(op, left, right, var)? else {
        return Ok(None);
    };
    let simple = !plan.has_const_logs
        && plan.target.b().is_zero()
        && (extract_rational(&plan.arg, var)?.is_some()
            || matches!(&plan.arg, Expr::Func(FuncKind::Abs, a) if a.len() == 1
                && UniPoly::from_expr(&a[0], var).ok().flatten().is_some()));
    if simple {
        return Ok(None);
    }
    let Some((rel_ivs, mut guards)) =
        solve_sub_ineq(plan.eff_op, &plan.arg, Some(&plan.target), var)?
    else {
        return Ok(None);
    };
    let intersected = if matches!(plan.eff_op, RelOp::Gt | RelOp::Ge) {
        rel_ivs
    } else if rel_ivs.is_empty() {
        Vec::new()
    } else {
        let Some((dom_ivs, dom_guards)) = solve_sub_ineq(RelOp::Gt, &plan.arg, None, var)? else {
            return Ok(None);
        };
        dom_guards
            .into_iter()
            .for_each(|g| push_unique(&mut guards, g));
        let Some(both) = intersect_intervals(&dom_ivs, &rel_ivs)? else {
            return Ok(None);
        };
        both
    };
    push_unique(&mut guards, Constraint::positive(plan.arg));
    finish(current, var, intersected, guards)
}

type SubIneqResult = (Vec<Interval>, Vec<Constraint>);

fn solve_sub_ineq(
    op: RelOp,
    arg: &Expr,
    target: Option<&QuadSurd>,
    var: &SymbolId,
) -> Result<Option<SubIneqResult>, Unsupported> {
    if !has_var_nonpoly(arg, var)
        && let Some(ivs) = solve_surd_poly_sub(op, arg, target, var)?
    {
        return Ok(Some((ivs, Vec::new())));
    }
    let rhs = target.map_or_else(|| Expr::int(0), QuadSurd::to_expr);
    let opts = Opts::new().with_target_var(var.clone());
    let Ok((sol, _)) = super::api::solve_inner(&Expr::rel(op, arg.clone(), rhs), &opts) else {
        return Ok(None);
    };
    let ivs = match sol.answer {
        Answer::IntervalSet { intervals, .. } => intervals,
        Answer::Identity(_) => vec![Interval::all_reals()],
        Answer::NoSolution { .. } => Vec::new(),
        _ => return Ok(None),
    };
    Ok(Some((ivs, sol.domain.constraints.into_iter().collect())))
}

fn has_var_nonpoly(expr: &Expr, var: &SymbolId) -> bool {
    if !expr.free_symbols().contains(var) {
        return false;
    }
    match expr {
        Expr::Symbol(s) => s != var,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().any(|x| has_var_nonpoly(x, var)),
        Expr::Pow(b, e) => {
            has_var_nonpoly(b, var)
                || !matches!(e.as_ref(), Expr::Int(v) if !v.is_negative() && v.to_i64().is_some_and(|n| n <= 6))
        }
        _ => true,
    }
}

fn solve_surd_poly_sub(
    op: RelOp,
    arg: &Expr,
    target: Option<&QuadSurd>,
    var: &SymbolId,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let diff = match target {
        Some(t) => canon_expand(&Expr::add(vec![
            arg.clone(),
            Expr::mul(vec![Expr::int(-1), t.to_expr()]),
        ]))?,
        None => canon_expand(arg)?,
    };
    if let Some(poly) = UniPoly::from_expr(&diff, var)? {
        let crit = sorted_roots(roots_of(&poly)?)?;
        let check = |pt: &QuadSurd| Ok(holds(op, poly.eval_surd(pt)?.sign_real()?));
        return intervals_from_checks(&crit, check, check).map(Some);
    }
    let Some([c0, c1, c2]) = extract_quad_surd(&diff, var)? else {
        return Ok(None);
    };
    if c2.is_zero() {
        return Ok(None);
    }
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let Some(disc) = c1.checked_mul(&c1).ok().and_then(|b2| {
        four.checked_mul(&c2)
            .ok()?
            .checked_mul(&c0)
            .ok()
            .and_then(|ac4| b2.checked_sub(&ac4).ok())
    }) else {
        return Ok(None);
    };
    Ok((disc.sign_real()? == Ordering::Less).then(|| {
        if holds(op, c2.sign_real().unwrap_or(Ordering::Equal)) {
            vec![Interval::all_reals()]
        } else {
            Vec::new()
        }
    }))
}

fn extract_quad_surd(expr: &Expr, var: &SymbolId) -> Result<Option<[QuadSurd; 3]>, Unsupported> {
    let items = match expr {
        Expr::Add(xs) => xs.as_slice(),
        o => core::slice::from_ref(o),
    };
    let z = QuadSurd::from_rat(&Rat::zero());
    let mut cs = [z.clone(), z.clone(), z];
    for item in items {
        let fs = match item {
            Expr::Mul(v) => v.as_slice(),
            o => core::slice::from_ref(o),
        };
        let (mut deg, mut coeff) = (0usize, QuadSurd::from_rat(&Rat::one()));
        for f in fs {
            if matches!(f, Expr::Symbol(s) if s == var) {
                deg += 1;
            } else if let Expr::Pow(b, e) = f
                && matches!(b.as_ref(), Expr::Symbol(s) if s == var)
                && let Expr::Int(v) = e.as_ref()
                && let Some(k) = v.to_i64().and_then(|n| usize::try_from(n).ok())
            {
                deg += k;
            } else if !f.free_symbols().contains(var)
                && let Some(s) = QuadSurd::try_from_expr(&canon(f)?)?
                && let Ok(next) = coeff.checked_mul(&s)
            {
                coeff = next;
            } else {
                return Ok(None);
            }
        }
        if deg > 2 {
            return Ok(None);
        }
        let Ok(next) = cs[deg].checked_add(&coeff) else {
            return Ok(None);
        };
        cs[deg] = next;
    }
    Ok(Some(cs))
}

fn scaled_log(expr: &Expr) -> Option<(Rat, Expr, Expr)> {
    let as_log = |e: &Expr| match e {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => Some((a[0].clone(), a[1].clone())),
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => Some((a[0].clone(), Expr::int(10))),
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => {
            Some((a[0].clone(), Expr::Const(MathConst::E)))
        }
        _ => None,
    };
    if let Some((a, b)) = as_log(expr) {
        return Some((Rat::one(), a, b));
    }
    let Expr::Mul(items) = expr else { return None };
    let (mut coeff, mut found) = (Rat::one(), None);
    for item in items {
        if let Some(r) = eval_const_rat(item) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if found.is_none()
            && let Some(p) = as_log(item)
        {
            found = Some(p);
        } else {
            return None;
        }
    }
    found.map(|(a, b)| (coeff, a, b))
}

fn cmp_endpoint_ext(lhs: &Endpoint, rhs: &Endpoint) -> Option<Ordering> {
    if let Some(ord) = cmp_endpoint(lhs, rhs, &Condition::empty()) {
        return Some(ord);
    }
    let (Endpoint::Finite(a), Endpoint::Finite(b)) = (lhs, rhs) else {
        return None;
    };
    cmp_log_vs_rat(a, b).or_else(|| cmp_log_vs_rat(b, a).map(Ordering::reverse))
}

fn cmp_log_vs_rat(log_e: &Expr, rat_e: &Expr) -> Option<Ordering> {
    let (c, arg_e, base_e) = scaled_log(log_e)?;
    let (arg, r) = (
        QuadSurd::try_from_expr(&canon(&arg_e).ok()?).ok()??,
        eval_const_rat(rat_e)?,
    );
    if c.is_zero() || arg.sign_real().ok()? != Ordering::Greater {
        return None;
    }
    let (mut ord, lt1) = if r.is_zero() {
        let lt1 = !matches!(base_e, Expr::Const(MathConst::E | MathConst::Pi))
            && eval_const_rat(&base_e).filter(|b| b.is_positive() && !b.is_one())? < Rat::one();
        (arg.cmp_real(&QuadSurd::from_rat(&Rat::one())).ok()?, lt1)
    } else {
        let (base, q) = (
            eval_const_rat(&base_e).filter(|b| b.is_positive() && !b.is_one())?,
            r.checked_div(&c).ok()?,
        );
        let o = if arg.b().is_zero() {
            let p = i32::try_from(q.numer().to_i64()?)
                .ok()
                .filter(|k| k.abs() <= 16)?;
            let d = i32::try_from(q.denom().to_i64()?)
                .ok()
                .filter(|k| (1..=12).contains(k))?;
            arg.a().checked_pow(d).ok()?.cmp(&base.checked_pow(p).ok()?)
        } else {
            let m = rat_to_i32(&q.checked_mul(&Rat::from_i64(2)).ok()?)
                .filter(|k| (-16..=16).contains(k))?;
            arg.checked_mul(&arg)
                .ok()?
                .cmp_real(&QuadSurd::from_rat(&base.checked_pow(m).ok()?))
                .ok()?
        };
        (o, base < Rat::one())
    };
    if lt1 {
        ord = ord.reverse();
    }
    Some(if c.is_negative() { ord.reverse() } else { ord })
}

fn intersect_intervals(
    left: &[Interval],
    right: &[Interval],
) -> Result<Option<Vec<Interval>>, Unsupported> {
    if let Ok(ivs) = super::m2_ineq_system::intersect_sets(left, right) {
        return Ok(Some(ivs));
    }
    let (mut i, mut j, mut out) = (0, 0, Vec::new());
    while i < left.len() && j < right.len() {
        let (a, b) = (&left[i], &right[j]);
        let Some(lo_ord) = cmp_endpoint_ext(a.lower().endpoint(), b.lower().endpoint()) else {
            return Ok(None);
        };
        let lo = if lo_ord == Ordering::Greater
            || (lo_ord == Ordering::Equal && !a.lower().is_inclusive())
        {
            a.lower()
        } else {
            b.lower()
        };
        let Some(hi_ord) = cmp_endpoint_ext(a.upper().endpoint(), b.upper().endpoint()) else {
            return Ok(None);
        };
        let (hi, adv_a) = if hi_ord == Ordering::Less
            || (hi_ord == Ordering::Equal && !a.upper().is_inclusive())
        {
            (a.upper(), true)
        } else {
            (b.upper(), false)
        };
        let Some(span) = cmp_endpoint_ext(lo.endpoint(), hi.endpoint()) else {
            return Ok(None);
        };
        if span == Ordering::Less
            || (span == Ordering::Equal && lo.is_inclusive() && hi.is_inclusive())
        {
            out.push(Interval::new(lo.clone(), hi.clone())?);
        }
        if adv_a {
            i += 1;
        } else {
            j += 1;
        }
    }
    Ok(Some(out))
}
