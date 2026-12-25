//! Verify a displayed zero product by multiplying its unit-circle factors back.
//! Enumerate every root modulo 2π independently of the reported periods.
use super::obligations::VerificationContext;
use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, MathConst, RelOp, Step, StepKind,
    SymbolId, VerifyFailure,
};
use crate::num::{
    Int, Rat,
    cyclotomic::{Coeff, Poly},
    harmonic::{Phase, freq_scale, numerator_scaled_ext},
};
use std::collections::BTreeSet;

fn literal(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Int(i) => Rat::new(i.clone(), Int::from_i64(1)).ok(),
        Expr::Rat(r) => Some(r.clone()),
        _ => None,
    }
}

fn pi(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Const(MathConst::Pi) => Some(Rat::one()),
        Expr::Mul(v) => match v.as_slice() {
            [r, Expr::Const(MathConst::Pi)] => literal(r),
            _ => None,
        },
        _ if *e == Expr::int(0) => Some(Rat::zero()),
        _ => None,
    }
}
fn integer(r: Rat, k: i64) -> Option<i64> {
    let value = r.checked_mul(&Rat::from_i64(k)).ok()?;
    value.is_integer().then(|| value.numer().to_i64())?
}
fn phase(e: &Expr, x: &SymbolId, scale: i64) -> Option<Phase> {
    let Expr::Func(FuncKind::Sin, args) = e else {
        return None;
    };
    let [angle] = args.as_slice() else {
        return None;
    };
    let (linear, shift) = if let Expr::Add(parts) = angle {
        let [a, b] = parts.as_slice() else {
            return None;
        };
        (a, integer(pi(b)?, -24)?)
    } else {
        (angle, 0)
    };
    let m = match linear {
        Expr::Symbol(v) if v == x => 2 * scale,
        Expr::Mul(v) => match v.as_slice() {
            [k, Expr::Symbol(s)] if s == x => integer(literal(k)?, 2 * scale)?,
            _ => return None,
        },
        _ => return None,
    };
    ((1..=64).contains(&m) && (-11..=12).contains(&shift)).then_some((m, shift))
}

// For t in [0,1], t^p <= t with strict inequality on (0,1) if p>1.
fn bounded(problem: &Expr, x: &SymbolId) -> Option<bool> {
    let Expr::Rel(RelOp::Eq, a, b) = problem else {
        return None;
    };
    let lhs = if **a == Expr::int(1) {
        b
    } else if **b == Expr::int(1) {
        a
    } else {
        return None;
    };
    let Expr::Add(terms) = lhs.as_ref() else {
        return None;
    };
    if terms.len() != 2 {
        return None;
    }
    let (mut sin, mut cos, mut strict) = (false, false, false);
    for term in terms {
        let Expr::Pow(base, exp) = term else {
            return None;
        };
        let Expr::Func(f, args) = base.as_ref() else {
            return None;
        };
        let n = integer(literal(exp)?, 1)?;
        if n < 2 || n % 2 != 0 || args != &[Expr::Symbol(x.clone())] {
            return None;
        }
        strict |= n > 2;
        sin |= *f == FuncKind::Sin;
        cos |= *f == FuncKind::Cos;
    }
    Some(sin && cos && strict)
}

fn certificate(
    problem: &Expr,
    x: &SymbolId,
    factors: &[Phase],
    scale: i64,
) -> Option<(Vec<Phase>, Vec<Poly>)> {
    if scale == 1 && factors == [(4, 0)] && bounded(problem, x) == Some(true) {
        return Some((vec![], vec![]));
    }
    let (mut rem, poles, extra_denoms) = numerator_scaled_ext(problem, x, scale)?;
    for &(m, j) in factors {
        rem = rem.divide_binomial(m, j)?;
    }
    (rem.excludes_unit_roots() == Some(true)).then_some((poles, extra_denoms))
}

fn representative(base: &Rat, period: &Rat) -> Option<Rat> {
    let ratio = base.checked_div(period).ok()?;
    let rem = ratio.numer().checked_rem_euclid(&ratio.denom()).ok()?;
    period.checked_mul(&Rat::new(rem, ratio.denom()).ok()?).ok()
}

fn extra_denom_hits(extra_denoms: &[Poly], a: i64, m: i64) -> Option<bool> {
    if extra_denoms.is_empty() {
        return Some(false);
    }
    if a % m != 0 {
        return None;
    }
    let phase_j = a / m;
    for d in extra_denoms {
        if d.eval_unit(phase_j)? == Coeff::default() {
            return Some(true);
        }
    }
    Some(false)
}

fn complete(
    factors: &[Phase],
    poles: &[Phase],
    extra_denoms: &[Poly],
    var: &SymbolId,
    answer: &Answer,
    direct: bool,
    scale: i64,
) -> Option<bool> {
    let Answer::PeriodicSet {
        var: x,
        families,
        completeness: Completeness::Complete,
    } = answer
    else {
        return None;
    };
    if x != var || families.is_empty() || families.len() > 64 {
        return None;
    }
    let mut roots = BTreeSet::new();
    for &(m, j) in factors {
        for k in 0..m {
            let a = (24 * k + j).rem_euclid(24 * m);
            if poles
                .iter()
                .any(|&(n, p)| (n * a).rem_euclid(24 * m) == (m * p).rem_euclid(24 * m))
                || extra_denom_hits(extra_denoms, a, m)?
            {
                continue;
            }
            roots.insert(Rat::new(Int::from_i64(scale * a), Int::from_i64(12 * m)).ok()?);
        }
    }
    let mut actual = BTreeSet::new();
    let span = Rat::from_i64(2 * scale);
    for family in families {
        if &family.param == var {
            return None;
        }
        let (base, period) = if direct {
            let base = super::trig_equiv_angles::pi_multiple(&family.base)?;
            let period = super::trig_equiv_angles::pi_multiple(&family.period)?;
            (representative(&base, &period)?, period)
        } else {
            let (base, period) = (pi(&family.base)?, pi(&family.period)?);
            if base.is_negative() || base >= period {
                return None;
            }
            (base, period)
        };
        let count = integer(span.checked_div(&period).ok()?, 1)?;
        if !(1..=64).contains(&count) {
            return None;
        }
        for k in 0..count {
            actual.insert(
                base.checked_add(&period.checked_mul(&Rat::from_i64(k)).ok()?)
                    .ok()?,
            );
        }
    }
    Some(actual == roots)
}

pub(super) fn valid(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    let var = ctx.target_var?;
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    let Expr::Rel(RelOp::Eq, l, r) = &step.after else {
        return None;
    };
    if **r != Expr::int(0) {
        return None;
    }
    let terms = match l.as_ref() {
        Expr::Mul(items) => items.as_slice(),
        e => std::slice::from_ref(e),
    };
    if terms.is_empty() || terms.len() > 16 {
        return None;
    }
    let scale = freq_scale(ctx.original_problem, var)?;
    let factors = terms
        .iter()
        .map(|v| phase(v, var, scale))
        .collect::<Option<Vec<_>>>()?;
    let (poles, extra_denoms) = certificate(ctx.original_problem, var, &factors, scale)?;
    if step.kind == StepKind::Transform {
        if !super::chain_equiv::chain_equiv(&step.before, ctx.original_problem) {
            return None;
        }
        if ctx.answer.is_none() {
            return Some(true);
        }
    } else if step.before != step.after {
        return None;
    }
    complete(
        &factors,
        &poles,
        &extra_denoms,
        var,
        ctx.answer?,
        false,
        scale,
    )
}
// A direct conclusion must still cover every zero, even if its factorization step was removed.
// Synthetic division from the constant term upward. Each accepted factor
// removes its full degree, so shared roots cannot disguise a residual factor.
fn quotient(p: &Poly, degree: i64, m: i64, j: i64) -> Option<Poly> {
    let inverse = Coeff::unit(-j, 1)?;
    let mut q = Poly::default();
    for k in 0..=degree - m {
        let lower = q.0.get(&(k - m)).copied().unwrap_or_default();
        let term = p.0.get(&k).copied().unwrap_or_default();
        q.insert(
            k,
            lower
                .plus(term.times(Coeff::unit(0, -1)?)?)?
                .times(inverse)?,
        )?;
    }
    let factor = Poly::term(m, 0, 1)?.add(&Poly::term(0, j, -1)?)?;
    (q.mul(&factor)? == *p).then_some(q)
}

fn scaled_trig_lhs(expr: &Expr) -> Option<(crate::canon::surd::QuadSurd, FuncKind, &Expr)> {
    if let Expr::Func(kind, args) = expr
        && let [angle] = args.as_slice()
    {
        return Some((
            crate::canon::surd::QuadSurd::from_rat(&Rat::one()),
            *kind,
            angle,
        ));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut scale = crate::canon::surd::QuadSurd::from_rat(&Rat::one());
    let mut found = None;
    for item in items {
        if let Expr::Func(kind, args) = item
            && let [angle] = args.as_slice()
            && found.is_none()
        {
            found = Some((*kind, angle));
        } else {
            let v = super::trig_eq_verify::surd(item)?;
            scale = scale.checked_mul(&v).ok()?;
        }
    }
    let (kind, angle) = found?;
    (!scale.is_zero()).then_some((scale, kind, angle))
}

// Once exact substitution proves membership, count distinct inverse images
// in a fundamental period. This works even for large or fractional frequencies.
fn elementary(ctx: &VerificationContext<'_>, left: &Expr, right: &Expr) -> Option<bool> {
    let (scale, kind, angle) = scaled_trig_lhs(left)?;
    let Answer::PeriodicSet {
        var,
        families,
        completeness: Completeness::Complete,
    } = ctx.answer?
    else {
        return None;
    };
    if ctx.target_var != Some(var) || !right.free_symbols().is_empty() {
        return None;
    }
    let (a, _) = super::trig_eq_verify_poles::linear_pi_arg(angle, var)?;
    let target = super::trig_eq_verify::surd(right)?
        .checked_div(&scale)
        .ok()?;
    let (period, expected) = match kind {
        FuncKind::Sin | FuncKind::Cos => {
            let square = target.checked_mul(&target).ok()?;
            let one = crate::canon::surd::QuadSurd::from_rat(&Rat::one());
            match square.cmp_real(&one).ok()? {
                std::cmp::Ordering::Greater => return Some(false),
                std::cmp::Ordering::Equal => (2, 1),
                std::cmp::Ordering::Less => (2, 2),
            }
        }
        FuncKind::Tan | FuncKind::Cot => (1, 1),
        _ => return None,
    };
    let span = Rat::from_i64(period).checked_div(&a.abs()).ok()?;
    let mut points = BTreeSet::new();
    for family in families {
        let base = super::trig_equiv_angles::pi_multiple(&family.base)?;
        let step = super::trig_equiv_angles::pi_multiple(&family.period)?;
        let count = integer(span.checked_div(&step).ok()?, 1)?;
        if &family.param == var || !(1..=expected).contains(&count) {
            return Some(false);
        }
        for i in 0..count {
            let x = base
                .checked_add(&step.checked_mul(&Rat::from_i64(i)).ok()?)
                .ok()?;
            points.insert(representative(&x, &span)?);
        }
    }
    Some(points.len() == expected as usize)
}

pub(super) fn direct_coverage(ctx: &VerificationContext<'_>) -> Option<bool> {
    let x = ctx.target_var?;
    let problem = ctx.original_problem;
    if let Expr::Rel(RelOp::Eq, a, b) = problem
        && let Some(valid) = elementary(ctx, a, b).or_else(|| elementary(ctx, b, a))
    {
        return Some(valid);
    }
    if bounded(problem, x) == Some(true) {
        return complete(&[(4, 0)], &[], &[], x, ctx.answer?, false, 1);
    }
    if super::trig_homogeneous::requires_product(problem, x) {
        return Some(false);
    }
    let scale = freq_scale(problem, x)?;
    let (mut p, poles, extra_denoms) = numerator_scaled_ext(problem, x, scale)?;
    let mut degree = *p.0.keys().next_back()?;
    if !(1..=64).contains(&degree) {
        return None;
    }
    let mut factors = vec![];
    for m in (1..=degree).rev() {
        for j in -11..=12 {
            while m <= degree
                && (m..=degree)
                    .step_by(m as usize)
                    .any(|k| p.0.contains_key(&k))
            {
                let Some(q) = quotient(&p, degree, m, j) else {
                    break;
                };
                factors.push((m, j));
                p = q;
                degree -= m;
            }
        }
    }
    if factors.is_empty() || p.excludes_unit_roots() != Some(true) {
        return Some(false);
    }
    complete(&factors, &poles, &extra_denoms, x, ctx.answer?, true, scale)
}

pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    if !super::domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
        || super::domain_check::check_domain(ctx.active_domain, ctx.original_problem, &step.after)
            .is_err()
    {
        return Err(VerifyFailure::NonZeroResidual);
    }
    if step.kind == StepKind::Conclusion
        && super::chain_equiv::is_no_op(&step.after, ctx.original_problem)
    {
        let confidence = super::trig_eq_verify::check_equation(ctx, step)?;
        if confidence == Confidence::Proved
            && direct_coverage(ctx).or_else(|| super::harmonic_affine::affine_coverage(ctx))
                != Some(true)
        {
            return Err(VerifyFailure::NonZeroResidual);
        }
        return Ok(confidence);
    }
    (ctx.active_domain.base_set == BaseSet::Real
        && (valid(ctx, step) == Some(true)
            || super::harmonic_affine::valid_shifted(ctx, step) == Some(true)
            || super::trig_homogeneous::valid(ctx, step) == Some(true)
            || super::trig_sc_poly::valid(ctx, step) == Some(true)))
    .then_some(Confidence::Proved)
    .ok_or(VerifyFailure::NonZeroResidual)
}
