//! Exact addition/subtraction for `Factored` exponential monomials in `math-cert`:
//! same-exponent factoring `(A1 ± c*A2)*e1` and constant rational-power ratios
//! such as `sqrt(3)*4^x <= sqrt(2)*9^x` or `2^x = sqrt(8)`.
use super::super::super::arithmetic::reduce;
use super::super::{Form, Meter, Op, Q, Result, SignDomain, Value};
use super::Exp;
use super::alg::{
    alg_add_const, alg_binary, alg_defined_mask, alg_scale, const_alg, copy_alg, intersect_valid,
    is_algebraic, is_tower_algebraic, zero_alg,
};
use super::combine::combine_monomial_mul_div;
use super::factored::{Factored, MAX_FACTORED_LEN};
use super::poly::{MAX_ALIGN_SCALE, exact_log_int, rat_pow_checked};
use malachite_base::num::arithmetic::traits::Gcd;

struct AlgExpMonomial {
    sign: i8,
    alg: Vec<Value>,
    exp: Exp,
    valid: Vec<bool>,
}

fn unit_exp_one(line: &dyn SignDomain) -> Exp {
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

fn factored_as_monomial(
    f: &Factored,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<AlgExpMonomial>> {
    if !f.exact
        || f.sign == 0
        || !f.den.is_empty()
        || !f.guards.is_empty()
        || f.num.iter().any(|(_, even)| *even)
    {
        return Ok(None);
    }
    let mut alg = Vec::new();
    let mut exp_acc: Option<Exp> = None;
    let mut valid = f.valid.clone();
    for (item, _) in &f.num {
        if is_algebraic(item) {
            alg.push(copy_alg(item, m)?);
        } else if let Value::Exp(e) = item
            && e.is_monomial()
        {
            let e_def = alg_defined_mask(&e.scale_exp, line, m)?;
            valid = intersect_valid(&valid, &e_def, m)?;
            valid = intersect_valid(&valid, &e.valid, m)?;
            exp_acc = match exp_acc {
                None => Some(e.duplicate(m)?),
                Some(prev) => {
                    let Some(merged) =
                        combine_monomial_mul_div(Op::Multiply, prev, e.duplicate(m)?, line, m)?
                    else {
                        return Ok(None);
                    };
                    Some(merged)
                }
            };
        } else {
            return Ok(None);
        }
    }
    let mut unit = match exp_acc {
        Some(u) => {
            valid = intersect_valid(&valid, &u.valid, m)?;
            u
        }
        None => unit_exp_one(line),
    };
    let c = unit.num.first().cloned().unwrap_or_else(Q::zero);
    if c != Q::one() {
        alg.push(const_alg(c, line));
    }
    unit.num = vec![Q::one()];
    unit.den = vec![Q::one()];
    Ok(Some(AlgExpMonomial {
        sign: f.sign,
        alg,
        exp: unit,
        valid,
    }))
}

fn as_alg_exp_monomial(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<AlgExpMonomial>> {
    if is_algebraic(v) {
        return Ok(Some(AlgExpMonomial {
            sign: 1,
            alg: vec![copy_alg(v, m)?],
            exp: unit_exp_one(line),
            valid: vec![true; line.len()],
        }));
    }
    if let Value::Exp(e) = v {
        if !e.is_monomial() {
            return Ok(None);
        }
        let c = e.num.first().cloned().unwrap_or_else(Q::zero);
        let mut unit = e.duplicate(m)?;
        let valid = unit.valid.clone();
        unit.num = vec![Q::one()];
        unit.den = vec![Q::one()];
        let alg = if c == Q::one() {
            Vec::new()
        } else {
            vec![const_alg(c, line)]
        };
        return Ok(Some(AlgExpMonomial {
            sign: 1,
            alg,
            exp: unit,
            valid,
        }));
    }
    let Value::Factored(f) = v else {
        return Ok(None);
    };
    factored_as_monomial(f, line, m)
}

fn fold_alg_factors(
    sign: i8,
    factors: &[Value],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    let mut acc = const_alg(Q::from_pair(i64::from(sign), 1, m.bits())?, line);
    for f in factors {
        acc = alg_binary(Op::Multiply, &acc, f, line, m)?;
    }
    Ok(acc)
}

fn try_add_same_exp(
    op: Op,
    mut m1: AlgExpMonomial,
    m2: AlgExpMonomial,
    ratio: Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Factored>> {
    if !m1.alg.iter().chain(&m2.alg).all(is_tower_algebraic) {
        return Ok(None);
    }
    let a1 = fold_alg_factors(m1.sign, &m1.alg, line, m)?;
    let a2 = fold_alg_factors(m2.sign, &m2.alg, line, m)?;
    let c = ratio.num.first().cloned().unwrap_or_else(Q::zero);
    let r_def = alg_defined_mask(&ratio.scale_exp, line, m)?;
    let e1_def = alg_defined_mask(&m1.exp.scale_exp, line, m)?;
    let e2_def = alg_defined_mask(&m2.exp.scale_exp, line, m)?;
    let mut valid = intersect_valid(&intersect_valid(&m1.valid, &m2.valid, m)?, &ratio.valid, m)?;
    for mask in [&r_def, &e1_def, &e2_def] {
        valid = intersect_valid(&valid, mask, m)?;
    }
    for f in m1.alg.iter().chain(&m2.alg) {
        let f_def = alg_defined_mask(f, line, m)?;
        valid = intersect_valid(&valid, &f_def, m)?;
    }
    let a2_scaled = alg_scale(&a2, &c, line, m)?;
    let sum_alg = alg_binary(op, &a1, &a2_scaled, line, m)?;
    let mut num = vec![(sum_alg, false)];
    if m1.exp.scale_base != Q::one() {
        m1.exp.valid.fill(true);
        num.push((Value::Exp(Box::new(m1.exp)), false));
    }
    Ok(Some(Factored {
        sign: 1,
        num,
        den: Vec::new(),
        guards: Vec::new(),
        valid,
        exact: true,
    }))
}

type ScalarPower = (i8, Q, u32, u32);
type ConstPowerMask = (i8, Q, u32, Vec<bool>);

fn same_base_const_power(
    sb: &super::super::same_base::SameBase,
    m: &mut Meter<'_>,
) -> Result<Option<ScalarPower>> {
    if sb.base_num.is_empty()
        || sb.base_den.is_empty()
        || sb.index == 0
        || sb.index > MAX_ALIGN_SCALE
    {
        return Ok(None);
    }
    let (p, q) = reduce(&sb.base_num, &sb.base_den, m)?;
    if p.len() != 1 || q.len() != 1 {
        return Ok(None);
    }
    let b_val = p[0].checked_div(&q[0], m.bits())?;
    if b_val.is_zero() {
        return Ok(None);
    }
    let br = if b_val.sign_i8() > 0 {
        sb.pos.as_ref()
    } else {
        sb.neg.as_ref()
    };
    let Some((coeff, exp)) = br.and_then(super::super::same_base::Branch::as_monomial) else {
        return Ok(None);
    };
    if coeff.is_zero() || exp.unsigned_abs() > MAX_ALIGN_SCALE * 2 {
        return Ok(None);
    }
    let (Some(c_pow), Some(b_pow)) = (
        rat_pow_checked(&coeff.abs(), i64::from(sb.index), m)?,
        rat_pow_checked(&b_val.abs(), i64::from(exp), m)?,
    ) else {
        return Ok(None);
    };
    let rad = c_pow.checked_mul(&b_pow, m.bits())?;
    Ok(Some((coeff.sign_i8(), rad, 1, sb.index)))
}

pub(in crate::real::expression) fn scalar_const_power(
    v: &Value,
    m: &mut Meter<'_>,
) -> Result<Option<ScalarPower>> {
    if let Value::SameBase(sb) = v {
        return same_base_const_power(sb, m);
    }
    let Value::Scalar(s) = v else {
        return Ok(None);
    };
    if s.q.is_empty() || s.p.is_empty() {
        return Ok(None);
    }
    let (p, q) = reduce(&s.p, &s.q, m)?;
    if p.len() != 1 || q.len() != 1 {
        return Ok(None);
    }
    let c = p[0].checked_div(&q[0], m.bits())?;
    if c.is_zero() {
        return Ok(None);
    }
    if s.form == Form::PLAIN {
        return Ok(Some((c.sign_i8(), c.abs(), 1, 1)));
    }
    let Some(sg) = (if c.sign_i8() > 0 {
        s.form.above
    } else {
        s.form.below
    }) else {
        return Ok(None);
    };
    Ok(Some((sg, c.abs(), s.form.num, s.form.den)))
}

fn extract_const_power(
    sign: i8,
    factors: &[Value],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<ConstPowerMask>> {
    let mut acc_sign = sign;
    let mut acc_rad = Q::one();
    let mut acc_den = 1u32;
    let mut acc_mask = vec![true; line.len()];
    for f in factors {
        let Some((f_sign, f_base, f_num, f_den)) = scalar_const_power(f, m)? else {
            return Ok(None);
        };
        let Some(new_den) = (acc_den / acc_den.gcd(f_den)).checked_mul(f_den) else {
            return Ok(None);
        };
        if new_den > MAX_ALIGN_SCALE {
            return Ok(None);
        }
        let Some(mul_f) = u64::from(f_num).checked_mul(u64::from(new_den / f_den)) else {
            return Ok(None);
        };
        if mul_f > u64::from(MAX_ALIGN_SCALE) * 2 {
            return Ok(None);
        }
        let (Some(a_pow), Some(f_pow)) = (
            rat_pow_checked(&acc_rad, i64::from(new_den / acc_den), m)?,
            rat_pow_checked(&f_base, mul_f as i64, m)?,
        ) else {
            return Ok(None);
        };
        acc_rad = a_pow.checked_mul(&f_pow, m.bits())?;
        acc_den = new_den;
        acc_sign *= f_sign;
        let f_mask = alg_defined_mask(f, line, m)?;
        acc_mask = intersect_valid(&acc_mask, &f_mask, m)?;
    }
    Ok(Some((acc_sign, acc_rad, acc_den, acc_mask)))
}

fn ratio_power_shift(
    c_r: &Q,
    r1: &Q,
    d1: u32,
    r2: &Q,
    d2: u32,
    base: &Q,
    m: &mut Meter<'_>,
) -> Result<Option<Q>> {
    let Some(d) = (d1 / d1.gcd(d2)).checked_mul(d2) else {
        return Ok(None);
    };
    if d > MAX_ALIGN_SCALE {
        return Ok(None);
    }
    let (Some(c_pow), Some(r2_pow), Some(r1_pow)) = (
        rat_pow_checked(c_r, i64::from(d), m)?,
        rat_pow_checked(r2, i64::from(d / d2), m)?,
        rat_pow_checked(r1, i64::from(d / d1), m)?,
    ) else {
        return Ok(None);
    };
    let rad_ratio = c_pow
        .checked_mul(&r2_pow, m.bits())?
        .checked_div(&r1_pow, m.bits())?;
    let Some(k_r) = exact_log_int(&rad_ratio, base, m)? else {
        return Ok(None);
    };
    let g = k_r.unsigned_abs().gcd(u64::from(d));
    let g_i64 = i64::try_from(g).unwrap_or(1);
    Ok(Some(Q::from_pair(
        k_r / g_i64,
        i64::from(d) / g_i64,
        m.bits(),
    )?))
}

fn try_add_const_power_ratio(
    op: Op,
    mut m1: AlgExpMonomial,
    m2: AlgExpMonomial,
    ratio: Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Factored>> {
    let c_r = ratio.num.first().cloned().unwrap_or_else(Q::zero);
    if c_r.sign_i8() <= 0 {
        return Ok(None);
    }
    let (Some((s1, r1, d1, mask1)), Some((s2, r2, d2, mask2))) = (
        extract_const_power(m1.sign, &m1.alg, line, m)?,
        extract_const_power(m2.sign, &m2.alg, line, m)?,
    ) else {
        return Ok(None);
    };
    let Some(shift) = ratio_power_shift(&c_r, &r1, d1, &r2, d2, &ratio.scale_base, m)? else {
        return Ok(None);
    };
    let rel_sign = s1 * s2;
    let coef_t = if op == Op::Subtract {
        -rel_sign
    } else {
        rel_sign
    };
    let shifted_exp = alg_add_const(&ratio.scale_exp, &shift, line, m)?;
    let factor_exp = Exp {
        scale_base: Q::one(),
        scale_exp: Box::new(zero_alg(line)),
        ratio_base: ratio.scale_base,
        ratio_exp: Box::new(shifted_exp),
        num: vec![Q::one(), Q::from_pair(i64::from(coef_t), 1, m.bits())?],
        den: vec![Q::one()],
        guards: Vec::new(),
        valid: vec![true; line.len()],
    }
    .normalize(line, m)?;
    let r_def = alg_defined_mask(&ratio.scale_exp, line, m)?;
    let e2_def = alg_defined_mask(&m2.exp.scale_exp, line, m)?;
    let mut valid = intersect_valid(&m1.valid, &m2.valid, m)?;
    for mask in [&mask1, &mask2, &ratio.valid, &r_def, &e2_def] {
        valid = intersect_valid(&valid, mask, m)?;
    }
    let mut out_num: Vec<(Value, bool)> = m1.alg.into_iter().map(|v| (v, false)).collect();
    if m1.exp.scale_base != Q::one() {
        m1.exp.valid.fill(true);
        out_num.push((Value::Exp(Box::new(m1.exp)), false));
    } else {
        let e1_def = alg_defined_mask(&m1.exp.scale_exp, line, m)?;
        valid = intersect_valid(&valid, &e1_def, m)?;
    }
    out_num.push((Value::Exp(Box::new(factor_exp)), false));
    if out_num.len() > MAX_FACTORED_LEN {
        return Ok(None);
    }
    Ok(Some(Factored {
        sign: m1.sign,
        num: out_num,
        den: Vec::new(),
        guards: Vec::new(),
        valid,
        exact: true,
    }))
}

pub(super) fn try_add_sub(
    op: Op,
    lhs: &Value,
    rhs: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Factored>> {
    let (Some(m1), Some(m2)) = (
        as_alg_exp_monomial(lhs, line, m)?,
        as_alg_exp_monomial(rhs, line, m)?,
    ) else {
        return Ok(None);
    };
    if m1.exp.scale_base == Q::one() && m2.exp.scale_base == Q::one() {
        return Ok(None);
    }
    let Some(ratio) = combine_monomial_mul_div(
        Op::Divide,
        m2.exp.duplicate(m)?,
        m1.exp.duplicate(m)?,
        line,
        m,
    )?
    else {
        return Ok(None);
    };
    if !ratio.is_monomial() {
        return Ok(None);
    }
    if ratio.scale_base == Q::one() {
        return try_add_same_exp(op, m1, m2, ratio, line, m);
    }
    try_add_const_power_ratio(op, m1, m2, ratio, line, m)
}
