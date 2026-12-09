//! Exact inverse-trigonometric compositions (`cos(asin(u))`, `tan(acos(u))`, …)
//! and principal-range reductions (`acos(cos(7))`, `acos(sin(2))`, …) with
//! textbook intermediate steps.

use core::cmp::Ordering;

use crate::ast::{Answer, Expr, FuncKind, MathConst, Obligation, Step, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::kernels::{KernelOutcome, KernelStep};

const PI_LO_NUM: i64 = 3_141_592_653_589_793;
const PI_HI_NUM: i64 = 3_141_592_653_589_794;
const PI_DEN: i64 = 1_000_000_000_000_000;

/// Evaluates an exact closed expression containing inverse-trig compositions
/// or rational-angle inverse-trig range reductions.
pub(crate) fn evaluate_exact(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some((rule, intermediate)) = rewrite_top(current)? {
        return build_outcome(current, rule, intermediate);
    }
    let mut used_rule: Option<&'static str> = None;
    let rewritten = rewrite_nested(current, &mut used_rule)?;
    let Some(rule) = used_rule else {
        return Ok(None);
    };
    build_outcome(current, rule, rewritten)
}

fn build_outcome(
    current: &Expr,
    rule: &'static str,
    intermediate: Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let simplified = crate::canon::canon_expand(&intermediate)?;
    if simplified == *current {
        return Ok(None);
    }
    let mut steps = Vec::new();
    let mid_differs = intermediate != simplified
        && crate::display_ast::expr_to_display(&intermediate)
            != crate::display_ast::expr_to_display(&simplified);
    if mid_differs {
        steps.push(trig_step(intermediate, Some(rule), vec![current.clone()]));
        steps.push(trig_step(
            simplified.clone(),
            Some("kernel_trig_evaluate"),
            Vec::new(),
        ));
    } else {
        steps.push(trig_step(
            simplified.clone(),
            Some(rule),
            vec![current.clone()],
        ));
    }
    let step = steps.remove(0);
    let extra_steps = steps.into_iter().map(|s| (s.rule, s)).collect();
    Ok(Some(KernelOutcome {
        step,
        answer: Some(Answer::Expr(simplified)),
        guards: Vec::new(),
        extra_steps,
    }))
}

fn trig_step(after: Expr, rule: Option<&'static str>, args: Vec<Expr>) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::TrigIdentity,
        args,
        kind: Step::default_kind_for(&Obligation::TrigIdentity),
        rule,
        detail: None,
        substeps: Vec::new(),
    }
}

fn rewrite_nested(expr: &Expr, used_rule: &mut Option<&'static str>) -> Result<Expr, Unsupported> {
    if let Some((rule, next)) = rewrite_top(expr)? {
        if used_rule.is_none() {
            *used_rule = Some(rule);
        }
        return Ok(next);
    }
    match expr {
        Expr::Add(items) => Ok(Expr::add(
            items
                .iter()
                .map(|i| rewrite_nested(i, used_rule))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Mul(items) => Ok(Expr::mul(
            items
                .iter()
                .map(|i| rewrite_nested(i, used_rule))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Pow(base, exp) => Ok(Expr::pow(
            rewrite_nested(base, used_rule)?,
            rewrite_nested(exp, used_rule)?,
        )),
        Expr::Func(kind, args) => Ok(Expr::func(
            *kind,
            args.iter()
                .map(|a| rewrite_nested(a, used_rule))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        other => Ok(other.clone()),
    }
}

fn rewrite_top(expr: &Expr) -> Result<Option<(&'static str, Expr)>, Unsupported> {
    let Expr::Func(outer, outer_args) = expr else {
        return Ok(None);
    };
    let [Expr::Func(inner, inner_args)] = outer_args.as_slice() else {
        return Ok(None);
    };
    let [arg] = inner_args.as_slice() else {
        return Ok(None);
    };
    if let Some(rewritten) = compose_trig_of_inv(*outer, *inner, arg)? {
        return Ok(Some(("kernel_trig_inv_compose", rewritten)));
    }
    if let Some(rewritten) = reduce_inv_of_trig(*outer, *inner, arg)? {
        return Ok(Some(("kernel_trig_inv_range", rewritten)));
    }
    Ok(None)
}

/// Applies exact right-triangle identities for `trig(inv_trig(u))` on the principal domain.
fn compose_trig_of_inv(
    outer: FuncKind,
    inner: FuncKind,
    arg: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    if !matches!(
        outer,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
    ) || !matches!(inner, FuncKind::Asin | FuncKind::Acos | FuncKind::Atan)
    {
        return Ok(None);
    }
    let u = canon(arg)?;
    let Some(val) = QuadSurd::try_from_expr(&u)? else {
        return Ok(None);
    };
    if matches!(inner, FuncKind::Asin | FuncKind::Acos) {
        compose_asin_acos(outer, inner, u, &val)
    } else {
        compose_atan(outer, u, val.is_zero())
    }
}

fn compose_asin_acos(
    outer: FuncKind,
    inner: FuncKind,
    u: Expr,
    val: &QuadSurd,
) -> Result<Option<Expr>, Unsupported> {
    let one = QuadSurd::from_rat(&Rat::one());
    let cmp = one.checked_sub(&val.checked_mul(val)?)?.sign_real()?;
    if cmp == Ordering::Less {
        return Err(Unsupported::OutOfScope("trig_singular_point"));
    }
    let rad = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), Expr::pow(u.clone(), Expr::int(2))]),
        ])],
    );
    let is_zero = val.is_zero();
    match (outer, inner) {
        (FuncKind::Sin, FuncKind::Asin) | (FuncKind::Cos, FuncKind::Acos) => Ok(Some(u)),
        (FuncKind::Cos, FuncKind::Asin) | (FuncKind::Sin, FuncKind::Acos) => Ok(Some(rad)),
        (FuncKind::Tan, FuncKind::Asin) | (FuncKind::Cot, FuncKind::Acos) => {
            if cmp == Ordering::Equal {
                return Err(Unsupported::OutOfScope("trig_singular_point"));
            }
            Ok(Some(div_expr(u, rad)))
        }
        (FuncKind::Cot, FuncKind::Asin) | (FuncKind::Tan, FuncKind::Acos) => {
            if is_zero {
                return Err(Unsupported::OutOfScope("trig_singular_point"));
            }
            Ok(Some(div_expr(rad, u)))
        }
        (FuncKind::Sec, FuncKind::Asin) | (FuncKind::Csc, FuncKind::Acos) => {
            if cmp == Ordering::Equal {
                return Err(Unsupported::OutOfScope("trig_singular_point"));
            }
            Ok(Some(div_expr(Expr::int(1), rad)))
        }
        (FuncKind::Csc, FuncKind::Asin) | (FuncKind::Sec, FuncKind::Acos) => {
            if is_zero {
                return Err(Unsupported::OutOfScope("trig_singular_point"));
            }
            Ok(Some(div_expr(Expr::int(1), u)))
        }
        _ => Ok(None),
    }
}

fn compose_atan(outer: FuncKind, u: Expr, is_zero: bool) -> Result<Option<Expr>, Unsupported> {
    let rad = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::add(vec![
            Expr::int(1),
            Expr::pow(u.clone(), Expr::int(2)),
        ])],
    );
    match outer {
        FuncKind::Tan => Ok(Some(u)),
        FuncKind::Sin => Ok(Some(div_expr(u, rad))),
        FuncKind::Cos => Ok(Some(div_expr(Expr::int(1), rad))),
        FuncKind::Sec => Ok(Some(rad)),
        FuncKind::Cot if !is_zero => Ok(Some(div_expr(Expr::int(1), u))),
        FuncKind::Csc if !is_zero => Ok(Some(div_expr(rad, u))),
        FuncKind::Cot | FuncKind::Csc => Err(Unsupported::OutOfScope("trig_singular_point")),
        _ => Ok(None),
    }
}

/// Reduces `inv_trig(trig(r))` for a nonzero exact rational angle `r` using
/// certified rational bounds on `pi`.
fn reduce_inv_of_trig(
    outer: FuncKind,
    inner: FuncKind,
    arg: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    if !matches!(outer, FuncKind::Asin | FuncKind::Acos | FuncKind::Atan)
        || !matches!(inner, FuncKind::Sin | FuncKind::Cos | FuncKind::Tan)
    {
        return Ok(None);
    }
    let r_expr = canon(arg)?;
    let Some(r) = as_bounded_rat(&r_expr) else {
        return Ok(None);
    };
    if r.is_zero() {
        return Ok(None);
    }
    match (outer, inner) {
        (FuncKind::Acos, FuncKind::Cos) => Ok(reduce_acos_cos(&r)),
        (FuncKind::Asin, FuncKind::Sin) => Ok(reduce_asin_sin(&r)),
        (FuncKind::Atan, FuncKind::Tan) => Ok(reduce_atan_tan(&r)),
        (FuncKind::Acos, FuncKind::Sin) => Ok(reduce_asin_sin(&r).map(half_pi_minus)),
        (FuncKind::Asin, FuncKind::Cos) => Ok(reduce_acos_cos(&r).map(half_pi_minus)),
        _ => Ok(None),
    }
}

fn reduce_acos_cos(r: &Rat) -> Option<Expr> {
    let (q_lo, q_hi) = div_by_pi_bounds(r)?;
    let two = Rat::from_i64(2);
    let k_lo = floor_int(&q_lo.checked_div(&two).ok()?)?;
    let k_hi = floor_int(&q_hi.checked_div(&two).ok()?)?;
    if k_lo != k_hi {
        return None;
    }
    let k = k_lo;
    let mid = Rat::from_i64(2 * k + 1);
    if q_hi < mid {
        Some(linear_r_pi(1, r, -2 * k))
    } else if q_lo > mid {
        Some(linear_r_pi(-1, r, 2 * k + 2))
    } else {
        None
    }
}

fn reduce_asin_sin(r: &Rat) -> Option<Expr> {
    let m = nearest_pi_int(r)?;
    if m % 2 == 0 {
        Some(linear_r_pi(1, r, -m))
    } else {
        Some(linear_r_pi(-1, r, m))
    }
}

fn reduce_atan_tan(r: &Rat) -> Option<Expr> {
    let m = nearest_pi_int(r)?;
    Some(linear_r_pi(1, r, -m))
}

fn nearest_pi_int(r: &Rat) -> Option<i64> {
    let (q_lo, q_hi) = div_by_pi_bounds(r)?;
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    let m_lo = floor_int(&q_lo.checked_add(&half).ok()?)?;
    let m_hi = floor_int(&q_hi.checked_add(&half).ok()?)?;
    (m_lo == m_hi).then_some(m_lo)
}

/// Returns certified rational bounds `(q_lo, q_hi)` such that `q_lo < r / pi < q_hi`.
fn div_by_pi_bounds(r: &Rat) -> Option<(Rat, Rat)> {
    let pi_lo = Rat::new(Int::from_i64(PI_LO_NUM), Int::from_i64(PI_DEN)).ok()?;
    let pi_hi = Rat::new(Int::from_i64(PI_HI_NUM), Int::from_i64(PI_DEN)).ok()?;
    let a = r.checked_div(&pi_lo).ok()?;
    let b = r.checked_div(&pi_hi).ok()?;
    Some(if a <= b { (a, b) } else { (b, a) })
}

fn floor_int(q: &Rat) -> Option<i64> {
    let (n, d) = (q.numer().to_i64()?, q.denom().to_i64()?);
    if d <= 0 {
        return None;
    }
    Some(n.div_euclid(d))
}

fn as_bounded_rat(expr: &Expr) -> Option<Rat> {
    let r = match expr {
        Expr::Int(v) => Rat::from_int(v.clone()),
        Expr::Rat(v) => v.clone(),
        _ => return None,
    };
    let n = r.numer().to_i64()?;
    let d = r.denom().to_i64()?;
    (n.abs() <= 1_000_000 && d <= 1_000_000).then_some(r)
}

fn linear_r_pi(r_sign: i64, r: &Rat, pi_coeff: i64) -> Expr {
    let r_term = if r_sign < 0 {
        Expr::Rat(r.neg_val())
    } else {
        Expr::Rat(r.clone())
    };
    if pi_coeff == 0 {
        return r_term;
    }
    let pi_term = Expr::mul(vec![Expr::int(pi_coeff), Expr::constant(MathConst::Pi)]);
    Expr::add(vec![r_term, pi_term])
}

fn half_pi_minus(expr: Expr) -> Expr {
    Expr::add(vec![
        Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]),
        Expr::mul(vec![Expr::int(-1), expr]),
    ])
}

fn div_expr(num: Expr, den: Expr) -> Expr {
    Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))])
}
