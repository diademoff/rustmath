//! Independent algebraic-operand helpers shared by `Exp` and `Factored`
//! replay in `math-cert`.
use super::super::super::arithmetic::{constant, reduce};
pub(in crate::real::expression) use super::super::logarithm::copy_algebraic as copy_alg;
use super::super::logarithm::{Log, LogBase};
use super::super::{CertError, Form, Meter, Op, Q, Result, Scalar, SignDomain, Value, restrict};

pub(in crate::real::expression) const MAX_NEST_DEPTH: u8 = 3;

pub(in crate::real::expression) fn is_algebraic(v: &Value) -> bool {
    matches!(v, Value::Scalar(_) | Value::SameBase(_) | Value::Radical(_))
}

pub(in crate::real::expression) fn is_opaque_algebraic(v: &Value) -> bool {
    matches!(v, Value::Scalar(s) if s.is_opaque())
        || matches!(v, Value::SameBase(sb) if !sb.index.is_power_of_two())
}

pub(in crate::real::expression) fn is_tower_algebraic(v: &Value) -> bool {
    is_algebraic(v) && !is_opaque_algebraic(v)
}

pub(in crate::real::expression) fn nest_depth(v: &Value) -> u8 {
    match v {
        Value::Scalar(_) | Value::SameBase(_) | Value::Radical(_) => 0,
        Value::Exp(e) => 1 + nest_depth(&e.scale_exp).max(nest_depth(&e.ratio_exp)),
        Value::SurdExp(s) => 1 + nest_depth(&s.exp),
        Value::Log(l) => match l.as_ref() {
            Log::Rat(r) => {
                let base_d = match &r.base {
                    LogBase::Alg(x) => nest_depth(x),
                    _ => 0,
                };
                1 + nest_depth(&r.arg_num)
                    .max(nest_depth(&r.arg_den))
                    .max(base_d)
            }
            Log::Prod(_) => MAX_NEST_DEPTH + 1,
        },
        _ => MAX_NEST_DEPTH + 1,
    }
}

pub(in crate::real::expression) fn is_exp_operand(v: &Value) -> bool {
    is_algebraic(v)
        || (matches!(v, Value::Exp(_) | Value::SurdExp(_))
            || matches!(v, Value::Log(l) if matches!(l.as_ref(), Log::Rat(_))))
            && nest_depth(v) < MAX_NEST_DEPTH
}

pub(in crate::real::expression) fn is_log_operand(v: &Value) -> bool {
    is_exp_operand(v)
}

pub(in crate::real::expression) fn const_alg(q: Q, line: &dyn SignDomain) -> Value {
    Value::Scalar(Scalar::new(constant(q), line))
}

pub(super) fn zero_alg(line: &dyn SignDomain) -> Value {
    const_alg(Q::zero(), line)
}

pub(in crate::real::expression) fn alg_defined_mask(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<bool>> {
    m.pay(line.len(), line.len())?;
    match v {
        Value::Scalar(s) if s.form == Form::PLAIN => {
            let mut valid = s.valid.clone();
            restrict(&mut valid, &line.signs(&s.q, m)?);
            Ok(valid)
        }
        Value::Scalar(s) => Ok(s.signs(line, m)?.into_iter().map(|x| x.is_some()).collect()),
        Value::SameBase(sb) => sb.defined_mask(line, m),
        Value::Radical(r) => Ok(r.scale.iter().map(|&s| s != 0).collect()),
        Value::Exp(e) => e.defined_mask(line, m),
        Value::SurdExp(s) => s.defined_mask(line, m),
        Value::Log(l) => l.defined_mask(line, m),
        _ => Err(CertError::UnsupportedOperator),
    }
}

pub(in crate::real::expression) fn intersect_valid(
    a: &[bool],
    b: &[bool],
    m: &mut Meter<'_>,
) -> Result<Vec<bool>> {
    if a.len() != b.len() {
        return Err(CertError::CompletenessUnproved);
    }
    m.pay(a.len(), a.len())?;
    Ok(a.iter().zip(b).map(|(&x, &y)| x && y).collect())
}

pub(in crate::real::expression) fn strict_const(v: &Value, m: &mut Meter<'_>) -> Result<Option<Q>> {
    let Value::Scalar(s) = v else {
        return Ok(None);
    };
    if s.form != Form::PLAIN || s.p.len() > 1 || s.q.len() != 1 || s.valid.iter().any(|ok| !*ok) {
        return Ok(None);
    }
    Ok(Some(s.constant(m)?))
}

pub(in crate::real::expression) fn plain_const_with_mask(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, Vec<bool>)>> {
    let Value::Scalar(s) = v else {
        return Ok(None);
    };
    if s.form != Form::PLAIN || s.q.is_empty() {
        return Ok(None);
    }
    let valid = alg_defined_mask(v, line, m)?;
    let (p, q) = if s.p.is_empty() {
        (vec![], vec![Q::one()])
    } else {
        reduce(&s.p, &s.q, m)?
    };
    if p.len() > 1 || q.len() != 1 {
        return Ok(None);
    }
    let val = p
        .first()
        .cloned()
        .unwrap_or_else(Q::zero)
        .checked_div(&q[0], m.bits())?;
    Ok(Some((val, valid)))
}

pub(in crate::real::expression) fn alg_binary(
    op: Op,
    a: &Value,
    b: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    if matches!(a, Value::Log(_)) || matches!(b, Value::Log(_)) {
        return super::super::logarithm::Log::binary(op, a, Some(b), line, m);
    }
    Value::arithmetic(op, &[a, b], line, m)
}

pub(in crate::real::expression) fn alg_scale(
    v: &Value,
    k: &Q,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    if *k == Q::one() {
        return copy_alg(v, m);
    }
    let c = const_alg(k.clone(), line);
    alg_binary(Op::Multiply, &c, v, line, m)
}

pub(super) fn alg_add_const(
    v: &Value,
    c: &Q,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    if c.is_zero() {
        return copy_alg(v, m);
    }
    let k = const_alg(c.clone(), line);
    alg_binary(Op::Add, v, &k, line, m)
}

/// Prove f2 = a*f1 + b on the full joint domain. A suggested slope
/// supplies no intercept or sign information. Subtraction avoids dividing
/// by an exponent, which could exclude one of its zeros.
pub(super) fn affine_relation(
    f1: &Value,
    f2: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, Q)>> {
    for a in line.scales() {
        m.pay(1, 0)?;
        let mut diff = match alg_scale(f1, a, line, m)
            .and_then(|v| alg_binary(Op::Subtract, f2, &v, line, m))
        {
            Ok(v) => v,
            Err(CertError::UnsupportedOperator) => continue,
            Err(e) => return Err(e),
        };
        // Distinct generators may cancel. Check the radical part on every
        // defined cell before using the remaining rational intercept.
        if let Value::Radical(r) = &mut diff
            && r.p.len() > 1
            && r.q.len() == 1
        {
            let rational = core::mem::take(&mut r.p[0]);
            match r.signed(line, m) {
                Ok(s) if s.iter().all(|&x| x == 0) => {}
                Ok(_) | Err(CertError::UnsupportedOperator | CertError::CompletenessUnproved) => {
                    continue;
                }
                Err(e) => return Err(e),
            }
            r.p.truncate(1);
            r.p[0] = rational;
        }
        let Some(b) = alg_constant_value(&diff, line, m)? else {
            continue;
        };
        let joint = intersect_valid(
            &alg_defined_mask(f1, line, m)?,
            &alg_defined_mask(f2, line, m)?,
            m,
        )?;
        if super::lin_combo::mask_covers(&joint, &alg_defined_mask(&diff, line, m)?) {
            return Ok(Some((a.clone(), b)));
        }
    }
    Ok(None)
}

/// Independently checks structurally whether `v` equals a single constant rational `c`
/// on its defined domain without requiring auxiliary cuts in `line`.
pub(in crate::real::expression) fn alg_constant_value(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Q>> {
    match v {
        Value::Scalar(_) => Ok(plain_const_with_mask(v, line, m)?.map(|(c, _)| c)),
        Value::SameBase(sb) => sb.constant_rational(m),
        Value::Radical(r) => r.constant_rational(m),
        Value::Exp(e)
            if e.scale_base == Q::one()
                && e.num.len() <= 1
                && e.den.len() == 1
                && !e.den[0].is_zero() =>
        {
            let num = e.num.first().cloned().unwrap_or_else(Q::zero);
            Ok(Some(num.checked_div(&e.den[0], m.bits())?))
        }
        Value::SurdExp(s) if s.num.len() <= 1 && s.den.len() == 1 && !s.den[0].is_zero() => {
            let num = s.num.first().cloned().unwrap_or_else(Q::zero);
            Ok(Some(num.checked_div(&s.den[0], m.bits())?))
        }
        Value::Log(l) => match l.as_ref() {
            Log::Rat(r) if r.num.len() <= 1 && r.den.len() == 1 && !r.den[0].is_zero() => {
                let num = r.num.first().cloned().unwrap_or_else(Q::zero);
                Ok(Some(num.checked_div(&r.den[0], m.bits())?))
            }
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

pub(super) fn positive_mask(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<bool>> {
    m.pay(line.len(), line.len())?;
    Ok(v.signs(line, m)?
        .into_iter()
        .map(|s| s == Some(1))
        .collect())
}

pub(in crate::real::expression) fn is_same_value(
    a: &Value,
    b: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    let Ok(diff) = alg_binary(Op::Subtract, a, b, line, m) else {
        return Ok(false);
    };
    Ok(alg_constant_value(&diff, line, m)?.is_some_and(|c| c.is_zero()))
}

pub(super) fn is_identically_zero(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    Ok(alg_constant_value(v, line, m)?.is_some_and(|c| c.is_zero()))
}

pub(in crate::real::expression) fn value_defined(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<bool>> {
    match v {
        Value::Exp(e) => e.defined_mask(line, m),
        Value::SurdExp(s) => s.defined_mask(line, m),
        Value::VarExp(v) => v.defined_mask(m),
        Value::Factored(f) => f.defined_mask(line, m),
        Value::LinCombo(lc) => lc.defined_mask(m),
        Value::TransRad(tr) => tr.defined_mask(m),
        Value::Log(l) => l.defined_mask(line, m),
        _ if is_algebraic(v) => alg_defined_mask(v, line, m),
        _ => Ok(v.signs(line, m)?.into_iter().map(|s| s.is_some()).collect()),
    }
}

pub(in crate::real::expression) fn try_opaque_binary(
    op: Op,
    x: &Value,
    y: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    if !is_opaque_algebraic(x) && !is_opaque_algebraic(y) {
        return Ok(None);
    }
    Ok(Some(match op {
        Op::Add | Op::Subtract => super::LinCombo::combine(op, x, y, line, m)?,
        Op::Multiply | Op::Divide => {
            Value::Factored(Box::new(super::Factored::combine(op, x, y, line, m)?))
        }
        _ => return Err(CertError::UnsupportedOperator),
    }))
}

pub(in crate::real::expression) fn try_arithmetic(
    op: Op,
    args: &[&Value],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    if let Some(out) = super::super::trans_rad::try_arithmetic(op, args, line, m)? {
        return Ok(Some(out));
    }
    let is_exp = |v: &Value| {
        matches!(
            v,
            Value::Exp(_) | Value::SurdExp(_) | Value::VarExp(_) | Value::Factored(_)
        )
    };
    let out = match (op, args) {
        (Op::Negate, [Value::Exp(x)]) => Value::Exp(Box::new(x.duplicate(m)?.negate())),
        (Op::Negate, [Value::SurdExp(x)]) => Value::SurdExp(Box::new(x.duplicate(m)?.negate())),
        (Op::Negate, [x @ Value::VarExp(_)]) => {
            Value::Factored(Box::new(super::Factored::from_value(x, line, m)?.negate()))
        }
        (Op::Negate, [Value::Factored(x)]) => Value::Factored(Box::new(x.duplicate(m)?.negate())),
        (Op::Negate, [Value::LinCombo(x)]) => {
            Value::LinCombo(Box::new(x.duplicate(m)?.negate(line, m)?))
        }
        (Op::Sqrt, [x]) if is_exp(x) => {
            let half = const_alg(Q::from_pair(1, 2, m.bits())?, line);
            super::Exp::from_power(x, &half, line, m)?
        }
        (Op::Root, [n, x]) if is_exp(x) => {
            let (p, q) = strict_const(n, m)?
                .ok_or(CertError::UnsupportedOperator)?
                .exponent()?;
            if q != 1 || p <= 0 {
                return Err(CertError::UnsupportedOperator);
            }
            let frac = const_alg(Q::from_pair(1, p, m.bits())?, line);
            super::Exp::from_power(x, &frac, line, m)?
        }
        (Op::Power, [Value::Log(l), n]) => log_power(l, n, line, m)?,
        (Op::Power, [x, n])
            if is_exp(x) || matches!(x, Value::LinCombo(_)) || strict_const(n, m)?.is_none() =>
        {
            super::Exp::from_power(x, n, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [x, y])
            if matches!(x, Value::LinCombo(_)) || matches!(y, Value::LinCombo(_)) =>
        {
            super::LinCombo::combine(op, x, y, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [x, y])
            if matches!(x, Value::VarExp(_)) || matches!(y, Value::VarExp(_)) =>
        {
            super::VarExp::combine(op, x, y, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [x, y])
            if matches!(x, Value::SurdExp(_)) || matches!(y, Value::SurdExp(_)) =>
        {
            super::SurdExp::combine(op, x, y, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [x, y]) if is_exp(x) || is_exp(y) => {
            super::Exp::combine(op, x, y, line, m)?
        }
        _ => return Ok(None),
    };
    Ok(Some(out))
}

fn log_power(l: &Log, n: &Value, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Value> {
    let (c, n_mask) = plain_const_with_mask(n, line, m)?.ok_or(CertError::UnsupportedOperator)?;
    let (p, q) = c.exponent()?;
    if q == 1 {
        let mut out = l.int_power(p, m)?;
        out.apply_mask(&n_mask, m)?;
        return Ok(Value::Log(Box::new(out)));
    }
    if let Log::Rat(lr) = l {
        let mut out = super::super::trans_rad::TransRad::from_log_power(lr, p, q, line, m)?;
        out.apply_mask(&n_mask);
        return Ok(Value::TransRad(Box::new(out)));
    }
    Err(CertError::UnsupportedOperator)
}
