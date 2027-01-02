//! Lifting, `Exp` sum expansion, and like-term proportionality matching for
//! `LinCombo` in `math-cert`.
use super::super::logarithm::{Log, LogBase, LogRat};
use super::super::{CertError, Form, Meter, Op, Q, Result, SignDomain, Value};
use super::Exp;
use super::alg::{
    alg_add_const, alg_binary, alg_scale, const_alg, copy_alg, is_opaque_algebraic, is_same_value,
    is_tower_algebraic, strict_const, zero_alg,
};
use super::combine::combine_monomial_mul_div;
use super::factored::Factored;
use super::lin_combo::{LinCombo, LinTerm, mask_covers};
use super::poly::exact_log_int;

const MAX_EXPAND_EXP_DEG: usize = 8;

pub(super) fn copy_trans(v: &Value, m: &mut Meter<'_>) -> Result<Value> {
    match v {
        Value::Scalar(_) | Value::SameBase(_) => copy_alg(v, m),
        Value::Exp(e) => Ok(Value::Exp(Box::new(e.duplicate(m)?))),
        Value::SurdExp(s) => Ok(Value::SurdExp(Box::new(s.duplicate(m)?))),
        Value::VarExp(ve) => Ok(Value::VarExp(Box::new(ve.duplicate(m)?))),
        Value::Log(l) => Ok(Value::Log(Box::new(l.duplicate(m)?))),
        Value::Factored(f) => Ok(Value::Factored(Box::new(f.duplicate(m)?))),
        _ => Err(CertError::UnsupportedOperator),
    }
}

pub(super) fn unit_exp_one(line: &dyn SignDomain) -> Exp {
    Exp {
        scale_base: Q::one(),
        scale_exp: Box::new(zero_alg(line)),
        ratio_base: Q::one(),
        ratio_exp: Box::new(zero_alg(line)),
        num: vec![Q::one()],
        den: vec![Q::one()],
        guards: Vec::new(),
        valid: vec![true; line.len()],
    }
}

fn expand_single_exp_term(
    e: &Exp,
    k: usize,
    alg: Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LinTerm>> {
    if e.scale_base == Q::one() && (k == 0 || e.ratio_base == Q::one()) {
        return Ok(Some(LinTerm { alg, trans: None }));
    }
    let mut mono = unit_exp_one(line);
    mono.scale_base = e.scale_base.clone();
    *mono.scale_exp = copy_alg(&e.scale_exp, m)?;
    if k > 0 && e.ratio_base != Q::one() {
        let mut r_part = unit_exp_one(line);
        r_part.scale_base = e.ratio_base.clone();
        let kq = Q::from_pair(k as i64, 1, m.bits())?;
        *r_part.scale_exp = alg_scale(&e.ratio_exp, &kq, line, m)?;
        let Some(prod) = combine_monomial_mul_div(Op::Multiply, mono, r_part, line, m)? else {
            return Ok(None);
        };
        mono = prod;
    }
    let coeff = mono.num.first().cloned().unwrap_or_else(Q::zero);
    let alg_c = alg_scale(&alg, &coeff, line, m)?;
    if mono.scale_base == Q::one() {
        return Ok(Some(LinTerm {
            alg: alg_c,
            trans: None,
        }));
    }
    mono.num = vec![Q::one()];
    mono.den = vec![Q::one()];
    Ok(Some(LinTerm {
        alg: alg_c,
        trans: Some(Value::Exp(Box::new(mono))),
    }))
}

pub(super) fn expand_exp_terms(
    e: &Exp,
    alg_scale_val: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Vec<LinTerm>>> {
    if e.den.len() != 1 || !e.guards.is_empty() || e.num.len() > MAX_EXPAND_EXP_DEG + 1 {
        return Ok(None);
    }
    let den0 = &e.den[0];
    if den0.is_zero() {
        return Ok(None);
    }
    let mut out = Vec::new();
    for (k, raw_c) in e.num.iter().enumerate() {
        if raw_c.is_zero() {
            continue;
        }
        let c = raw_c.checked_div(den0, m.bits())?;
        let alg = alg_scale(alg_scale_val, &c, line, m)?;
        let Some(term) = expand_single_exp_term(e, k, alg, line, m)? else {
            return Ok(None);
        };
        out.push(term);
    }
    Ok(Some(out))
}

pub(super) fn mul_term_exp(
    trans: Option<Value>,
    em: &Exp,
    alg: &mut Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let mut out = match trans {
        None => em.duplicate(m)?,
        Some(Value::Exp(prev)) if prev.is_monomial() => {
            combine_monomial_mul_div(Op::Multiply, *prev, em.duplicate(m)?, line, m)?
                .ok_or(CertError::UnsupportedOperator)?
        }
        _ => return Err(CertError::UnsupportedOperator),
    };
    let c = out.num.first().cloned().unwrap_or_else(Q::zero);
    if c != Q::one() {
        *alg = alg_scale(alg, &c, line, m)?;
        out.num = vec![Q::one()];
    }
    if out.scale_base == Q::one() {
        Ok(None)
    } else {
        Ok(Some(Value::Exp(Box::new(out))))
    }
}

fn unwrap_log_exp_den(
    lr: &LogRat,
    a1: &Q,
    c0: &Q,
    alg_scale_val: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Vec<LinTerm>>> {
    let LogBase::Prim(r) = &lr.base else {
        return Ok(None);
    };
    let Value::Exp(ed) = lr.arg_den.as_ref() else {
        return Ok(None);
    };
    if !ed.is_monomial()
        || ed.scale_base != *r
        || ed.num.len() != 1
        || ed.den.len() != 1
        || ed.den[0].is_zero()
        || !is_tower_algebraic(&ed.scale_exp)
    {
        return Ok(None);
    }
    let cd = ed.num[0].checked_div(&ed.den[0], m.bits())?;
    let Some(k_den) = exact_log_int(&cd, r, m)? else {
        return Ok(None);
    };
    let kq = Q::from_pair(k_den, 1, m.bits())?;
    let shift = alg_add_const(&ed.scale_exp, &kq, line, m)?;
    let neg_a1 = a1.neg();
    let scaled_shift = alg_scale(&shift, &neg_a1, line, m)?;
    let lin_alg = alg_add_const(&scaled_shift, c0, line, m)?;
    let mut out = Vec::with_capacity(2);
    if !strict_const(&lr.arg_num, m)?.is_some_and(|c| c == Q::one()) {
        let pure_log = LogRat {
            base: lr.base.duplicate(m)?,
            arg_num: Box::new(copy_alg(&lr.arg_num, m)?),
            arg_den: Box::new(const_alg(Q::one(), line)),
            num: vec![Q::zero(), Q::one()],
            den: vec![Q::one()],
            guards: Vec::new(),
            valid: lr.defined_mask(line, m)?,
        };
        out.push(LinTerm {
            alg: alg_scale(alg_scale_val, a1, line, m)?,
            trans: Some(Value::Log(Box::new(Log::Rat(pure_log)))),
        });
    }
    out.push(LinTerm {
        alg: alg_binary(Op::Multiply, alg_scale_val, &lin_alg, line, m)?,
        trans: None,
    });
    Ok(Some(out))
}

pub(super) fn expand_log_rat_terms(
    lr: &LogRat,
    alg_scale_val: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<LinTerm>> {
    if lr.den.len() != 1 || !lr.guards.is_empty() || lr.num.len() > 2 || lr.den[0].is_zero() {
        return Ok(vec![LinTerm {
            alg: copy_alg(alg_scale_val, m)?,
            trans: Some(Value::Log(Box::new(Log::Rat(lr.duplicate(m)?)))),
        }]);
    }
    let den0 = &lr.den[0];
    let c0 = lr
        .num
        .first()
        .cloned()
        .unwrap_or_else(Q::zero)
        .checked_div(den0, m.bits())?;
    let a1 = lr
        .num
        .get(1)
        .cloned()
        .unwrap_or_else(Q::zero)
        .checked_div(den0, m.bits())?;
    if a1.is_zero() {
        return Ok(vec![LinTerm {
            alg: alg_scale(alg_scale_val, &c0, line, m)?,
            trans: None,
        }]);
    }
    if let Some(terms) = unwrap_log_exp_den(lr, &a1, &c0, alg_scale_val, line, m)? {
        return Ok(terms);
    }
    if !c0.is_zero() {
        let mut pure = lr.duplicate(m)?;
        pure.num = vec![Q::zero(), Q::one()];
        pure.den = vec![Q::one()];
        return Ok(vec![
            LinTerm {
                alg: alg_scale(alg_scale_val, &a1, line, m)?,
                trans: Some(Value::Log(Box::new(Log::Rat(pure)))),
            },
            LinTerm {
                alg: alg_scale(alg_scale_val, &c0, line, m)?,
                trans: None,
            },
        ]);
    }
    Ok(vec![LinTerm {
        alg: copy_alg(alg_scale_val, m)?,
        trans: Some(Value::Log(Box::new(Log::Rat(lr.duplicate(m)?)))),
    }])
}

fn build_factored_terms(
    alg: Value,
    exp_mono: Option<Exp>,
    extra_trans: Option<&Value>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Vec<LinTerm>>> {
    Ok(match (extra_trans, exp_mono) {
        (None, None) => Some(vec![LinTerm { alg, trans: None }]),
        (None, Some(em)) if em.scale_base == Q::one() => Some(vec![LinTerm { alg, trans: None }]),
        (None, Some(em)) => Some(vec![LinTerm {
            alg,
            trans: Some(Value::Exp(Box::new(em))),
        }]),
        (Some(Value::Exp(e)), None) => expand_exp_terms(e, &alg, line, m)?,
        (Some(Value::Exp(e)), Some(em)) => {
            let Some(mut ts) = expand_exp_terms(e, &alg, line, m)? else {
                return Ok(None);
            };
            for t in &mut ts {
                t.trans = mul_term_exp(t.trans.take(), &em, &mut t.alg, line, m)?;
            }
            Some(ts)
        }
        (Some(Value::Log(l)), None) if matches!(l.as_ref(), Log::Rat(_)) => {
            let Log::Rat(lr) = l.as_ref() else {
                return Ok(None);
            };
            Some(expand_log_rat_terms(lr, &alg, line, m)?)
        }
        (Some(tr), None) => Some(vec![LinTerm {
            alg,
            trans: Some(copy_trans(tr, m)?),
        }]),
        (Some(_), Some(_)) => None,
    })
}

fn finish_factored_pair(
    alg: Value,
    l1: &Value,
    l2: &Value,
    valid: Vec<bool>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<LinCombo> {
    let pair = Factored::combine(Op::Multiply, l1, l2, line, m)?;
    let mut out = LinCombo {
        terms: vec![LinTerm {
            alg,
            trans: Some(Value::Factored(Box::new(pair))),
        }],
        valid,
    };
    out.drop_zero_terms(line, m)?;
    Ok(out)
}

fn merge_exp_mono(
    prev: Option<Exp>,
    e: &Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Exp>> {
    match prev {
        None => Ok(Some(e.duplicate(m)?)),
        Some(p) => combine_monomial_mul_div(Op::Multiply, p, e.duplicate(m)?, line, m),
    }
}

fn is_log_rat(v: &Value) -> bool {
    matches!(v, Value::Log(l) if matches!(l.as_ref(), Log::Rat(_)))
}

fn finish_factored_lift(
    mut alg: Value,
    mut exp_mono: Option<Exp>,
    extra: (Option<&Value>, Option<&Value>),
    den: &[(Value, bool)],
    valid: Vec<bool>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LinCombo>> {
    for (d, _) in den {
        alg = alg_binary(Op::Divide, &alg, d, line, m)?;
    }
    if let (Some(l1), Some(l2)) = extra {
        return exp_mono
            .is_none()
            .then(|| finish_factored_pair(alg, l1, l2, valid, line, m))
            .transpose();
    }
    if let Some(em) = &mut exp_mono {
        let c = em.num.first().cloned().unwrap_or_else(Q::zero);
        if c != Q::one() {
            alg = alg_scale(&alg, &c, line, m)?;
            em.num = vec![Q::one()];
        }
    }
    let Some(terms) = build_factored_terms(alg, exp_mono, extra.0, line, m)? else {
        return Ok(None);
    };
    let mut out = LinCombo { terms, valid };
    out.drop_zero_terms(line, m)?;
    Ok(Some(out))
}

pub(super) fn lift_factored(
    f: &Factored,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LinCombo>> {
    let den_ok = f
        .den
        .iter()
        .all(|(d, even)| !*even && matches!(d, Value::Scalar(s) if s.form == Form::PLAIN));
    if !f.exact || !f.guards.is_empty() || f.num.iter().any(|(_, even)| *even) || !den_ok {
        return Ok(None);
    }
    let valid = f.defined_mask(line, m)?;
    if f.sign == 0 || valid.iter().all(|v| !*v) {
        return Ok(Some(LinCombo {
            terms: Vec::new(),
            valid,
        }));
    }
    let mut alg = const_alg(Q::from_pair(i64::from(f.sign), 1, m.bits())?, line);
    let (mut exp_mono, mut extra_trans, mut second_log) = (None::<Exp>, None, None);
    for (part, _) in &f.num {
        if is_tower_algebraic(part) {
            alg = alg_binary(Op::Multiply, &alg, part, line, m)?;
        } else if let Value::Exp(e) = part
            && e.is_monomial()
        {
            let Some(next) = merge_exp_mono(exp_mono, e, line, m)? else {
                return Ok(None);
            };
            exp_mono = Some(next);
        } else if extra_trans.is_none()
            && (matches!(part, Value::Exp(_) | Value::SurdExp(_) | Value::VarExp(_))
                || is_log_rat(part)
                || is_opaque_algebraic(part))
        {
            extra_trans = Some(part);
        } else if second_log.is_none()
            && exp_mono.is_none()
            && extra_trans.is_some_and(is_log_rat)
            && is_log_rat(part)
        {
            second_log = Some(part);
        } else {
            return Ok(None);
        }
    }
    finish_factored_lift(
        alg,
        exp_mono,
        (extra_trans, second_log),
        &f.den,
        valid,
        line,
        m,
    )
}

pub(in crate::real::expression) fn trans_proportional_ratio(
    t1: &Option<Value>,
    t2: &Option<Value>,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Q>> {
    match (t1, t2) {
        (None, None) => Ok(Some(Q::one())),
        (Some(Value::Exp(e1)), Some(Value::Exp(e2))) if e1.is_monomial() && e2.is_monomial() => {
            let Some(r) =
                combine_monomial_mul_div(Op::Divide, e2.duplicate(m)?, e1.duplicate(m)?, line, m)?
            else {
                return Ok(None);
            };
            if r.scale_base == Q::one()
                && r.ratio_base == Q::one()
                && r.num.len() == 1
                && r.den.len() == 1
                && !r.den[0].is_zero()
                && r.guards.is_empty()
                && mask_covers(valid, &r.valid)
            {
                let c = r.num[0].checked_div(&r.den[0], m.bits())?;
                return Ok((!c.is_zero()).then_some(c));
            }
            Ok(None)
        }
        (Some(Value::Log(l1)), Some(Value::Log(l2)))
            if matches!(l1.as_ref(), Log::Rat(_)) && matches!(l2.as_ref(), Log::Rat(_)) =>
        {
            log_proportional_ratio(l1, l2, valid, line, m)
        }
        (Some(Value::VarExp(v1)), Some(Value::VarExp(v2))) => {
            let same = is_same_value(&v1.base, &v2.base, line, m)?
                && is_same_value(&v1.exp, &v2.exp, line, m)?
                && mask_covers(valid, &v1.valid)
                && mask_covers(valid, &v2.valid);
            Ok(same.then(Q::one))
        }
        (Some(a), Some(b)) if super::super::Scalar::same_opaque(a, b, valid) => Ok(Some(Q::one())),
        _ => Ok(None),
    }
}

fn log_proportional_ratio(
    l1: &Log,
    l2: &Log,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Q>> {
    let v1 = Value::Log(Box::new(l1.duplicate(m)?));
    let v2 = Value::Log(Box::new(l2.duplicate(m)?));
    let Ok(Some(q_rat)) = LogRat::combine_value(Op::Divide, &v2, &v1, line, m) else {
        return Ok(None);
    };
    if q_rat.num.len() != 1 || q_rat.den.len() != 1 || q_rat.den[0].is_zero() {
        return Ok(None);
    }
    let c = q_rat.num[0].checked_div(&q_rat.den[0], m.bits())?;
    if c.is_zero() {
        return Ok(None);
    }
    let scaled_v1 = Log::binary(
        Op::Multiply,
        &const_alg(c.clone(), line),
        Some(&v1),
        line,
        m,
    )?;
    let Ok(Some(diff)) = LogRat::combine_value(Op::Subtract, &v2, &scaled_v1, line, m) else {
        return Ok(None);
    };
    if !diff.num.is_empty()
        || diff.den.len() != 1
        || diff.den[0].is_zero()
        || !diff.guards.is_empty()
    {
        return Ok(None);
    }
    let diff_def = diff.defined_mask(line, m)?;
    Ok(mask_covers(valid, &diff_def).then_some(c))
}
