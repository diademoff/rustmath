//! Exact addition/subtraction for `Factored` exponential monomials in `math-algebra`:
//! same-exponent factoring `(A1 ± c*A2)*e1` and constant rational-power ratios
//! such as `sqrt(3)*4^x <= sqrt(2)*9^x` or `2^x = sqrt(8)`.
use super::super::{Budget, Cover, Form, Item, Poly, Q, Result};
use super::Exp;
use super::alg::{
    alg_add_const, alg_binary, alg_domain_cuts, alg_scale, const_alg, copy_alg, is_algebraic,
    is_tower_algebraic, zero_alg,
};
use super::combine::combine_monomial_mul_div;
use super::factored::{Factored, MAX_FACTORED_LEN};
use super::poly::{MAX_ALIGN_SCALE, exact_log_int, rat_pow_checked};
use malachite::base::num::arithmetic::traits::Gcd;
use math_kernel::op;

struct AlgExpMonomial {
    sign: i8,
    alg: Vec<Item>,
    exp: Exp,
    invalid: bool,
}

fn unit_exp_one() -> Exp {
    Exp {
        scale_base: Q::one(),
        scale_exp: Box::new(zero_alg()),
        ratio_base: Q::one(),
        ratio_exp: Box::new(zero_alg()),
        num: Poly::one(),
        den: Poly::one(),
        guards: Vec::new(),
        invalid: false,
    }
}

fn factored_as_monomial(
    cover: &mut Cover,
    f: &Factored,
    b: &mut Budget,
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
    let mut invalid = f.invalid;
    for (part, _) in &f.num {
        if is_algebraic(part) {
            alg.push(copy_alg(part, b)?);
        } else if let Item::Exp(e) = part
            && e.is_monomial()
        {
            alg_domain_cuts(cover, &e.scale_exp, b)?;
            invalid |= e.invalid;
            exp_acc = match exp_acc {
                None => Some(e.duplicate(b)?),
                Some(prev) => {
                    let Some(merged) =
                        combine_monomial_mul_div(cover, op::MUL, prev, e.duplicate(b)?, b)?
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
            invalid |= u.invalid;
            u
        }
        None => unit_exp_one(),
    };
    let c = unit.num.coefficient(0);
    if !c.is_one() {
        alg.push(const_alg(c));
    }
    unit.num = Poly::one();
    unit.den = Poly::one();
    Ok(Some(AlgExpMonomial {
        sign: f.sign,
        alg,
        exp: unit,
        invalid,
    }))
}

fn as_alg_exp_monomial(
    cover: &mut Cover,
    item: &Item,
    b: &mut Budget,
) -> Result<Option<AlgExpMonomial>> {
    if is_algebraic(item) {
        return Ok(Some(AlgExpMonomial {
            sign: 1,
            alg: vec![copy_alg(item, b)?],
            exp: unit_exp_one(),
            invalid: false,
        }));
    }
    if let Item::Exp(e) = item {
        if !e.is_monomial() {
            return Ok(None);
        }
        let c = e.num.coefficient(0);
        let mut unit = e.duplicate(b)?;
        let invalid = unit.invalid;
        unit.num = Poly::one();
        unit.den = Poly::one();
        let alg = if c.is_one() {
            Vec::new()
        } else {
            vec![const_alg(c)]
        };
        return Ok(Some(AlgExpMonomial {
            sign: 1,
            alg,
            exp: unit,
            invalid,
        }));
    }
    let Item::Factored(f) = item else {
        return Ok(None);
    };
    factored_as_monomial(cover, f, b)
}

fn fold_alg_factors(cover: &mut Cover, sign: i8, factors: &[Item], b: &mut Budget) -> Result<Item> {
    let mut acc = const_alg(Q::from(i64::from(sign)));
    for f in factors {
        acc = alg_binary(cover, op::MUL, &acc, f, b)?;
    }
    Ok(acc)
}

fn try_add_same_exp(
    cover: &mut Cover,
    name: &str,
    mut m1: AlgExpMonomial,
    m2: AlgExpMonomial,
    ratio: Exp,
    b: &mut Budget,
) -> Result<Option<Factored>> {
    if !m1.alg.iter().chain(&m2.alg).all(is_tower_algebraic) {
        return Ok(None);
    }
    let a1 = fold_alg_factors(cover, m1.sign, &m1.alg, b)?;
    let a2 = fold_alg_factors(cover, m2.sign, &m2.alg, b)?;
    for f in m1.alg.iter().chain(&m2.alg) {
        alg_domain_cuts(cover, f, b)?;
    }
    alg_domain_cuts(cover, &m1.exp.scale_exp, b)?;
    alg_domain_cuts(cover, &m2.exp.scale_exp, b)?;
    alg_domain_cuts(cover, &ratio.scale_exp, b)?;
    let c = ratio.num.coefficient(0);
    let a2_scaled = alg_scale(cover, &a2, &c, b)?;
    let sum_alg = alg_binary(cover, name, &a1, &a2_scaled, b)?;
    let mut num = vec![(sum_alg, false)];
    if !m1.exp.scale_base.is_one() {
        m1.exp.invalid = false;
        num.push((Item::Exp(Box::new(m1.exp)), false));
    }
    Ok(Some(Factored {
        sign: 1,
        num,
        den: Vec::new(),
        guards: Vec::new(),
        invalid: m1.invalid || m2.invalid || ratio.invalid,
        exact: true,
    }))
}

type ScalarPower = (i8, Q, u32, u32);

fn same_base_const_power(
    sb: &super::super::same_base::SameBase,
    b: &mut Budget,
) -> Result<Option<ScalarPower>> {
    if sb.base.nowhere()
        || !sb.base.numerator().is_constant()
        || !sb.base.denominator().is_constant()
        || sb.index == 0
        || sb.index > MAX_ALIGN_SCALE
    {
        return Ok(None);
    }
    let d = sb.base.denominator().coefficient(0);
    if d.is_zero() {
        return Ok(None);
    }
    let b_val = sb.base.numerator().coefficient(0).div(&d, b)?;
    if b_val.is_zero() {
        return Ok(None);
    }
    let br = if b_val.sign().is_gt() {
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
        rat_pow_checked(&coeff.abs(), i64::from(sb.index), b)?,
        rat_pow_checked(&b_val.abs(), i64::from(exp), b)?,
    ) else {
        return Ok(None);
    };
    let rad = c_pow.mul(&b_pow, b)?;
    let sign = if coeff.sign().is_lt() { -1 } else { 1 };
    Ok(Some((sign, rad, 1, sb.index)))
}

pub(in crate::lower) fn scalar_const_power(
    item: &Item,
    b: &mut Budget,
) -> Result<Option<ScalarPower>> {
    if let Item::SameBase(sb) = item {
        return same_base_const_power(sb, b);
    }
    let Item::Value(form, f) = item else {
        return Ok(None);
    };
    if f.nowhere() || !f.numerator().is_constant() || !f.denominator().is_constant() {
        return Ok(None);
    }
    let d = f.denominator().coefficient(0);
    if d.is_zero() {
        return Ok(None);
    }
    let c = f.numerator().coefficient(0).div(&d, b)?;
    if c.is_zero() {
        return Ok(None);
    }
    if *form == Form::PLAIN {
        return Ok(Some((if c.sign().is_lt() { -1 } else { 1 }, c.abs(), 1, 1)));
    }
    let sg = if c.sign().is_gt() {
        form.signs[1]
    } else {
        form.signs[0]
    };
    if sg == 0 {
        return Ok(None);
    }
    Ok(Some((sg, c.abs(), form.a, form.b)))
}

fn extract_const_power(sign: i8, factors: &[Item], b: &mut Budget) -> Result<Option<(i8, Q, u32)>> {
    let mut acc_sign = sign;
    let mut acc_rad = Q::one();
    let mut acc_den = 1u32;
    for part in factors {
        let Some((f_sign, f_base, f_num, f_den)) = scalar_const_power(part, b)? else {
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
            rat_pow_checked(&acc_rad, i64::from(new_den / acc_den), b)?,
            rat_pow_checked(&f_base, mul_f as i64, b)?,
        ) else {
            return Ok(None);
        };
        acc_rad = a_pow.mul(&f_pow, b)?;
        acc_den = new_den;
        acc_sign *= f_sign;
    }
    Ok(Some((acc_sign, acc_rad, acc_den)))
}

fn ratio_power_shift(
    c_r: &Q,
    r1: &Q,
    d1: u32,
    r2: &Q,
    d2: u32,
    base: &Q,
    b: &mut Budget,
) -> Result<Option<Q>> {
    let Some(d) = (d1 / d1.gcd(d2)).checked_mul(d2) else {
        return Ok(None);
    };
    if d > MAX_ALIGN_SCALE {
        return Ok(None);
    }
    let (Some(c_pow), Some(r2_pow), Some(r1_pow)) = (
        rat_pow_checked(c_r, i64::from(d), b)?,
        rat_pow_checked(r2, i64::from(d / d2), b)?,
        rat_pow_checked(r1, i64::from(d / d1), b)?,
    ) else {
        return Ok(None);
    };
    let rad_ratio = c_pow.mul(&r2_pow, b)?.div(&r1_pow, b)?;
    let Some(k_r) = exact_log_int(&rad_ratio, base, b)? else {
        return Ok(None);
    };
    Ok(Some(Q::ratio(k_r, i64::from(d))?))
}

fn try_add_const_power_ratio(
    cover: &mut Cover,
    name: &str,
    mut m1: AlgExpMonomial,
    m2: AlgExpMonomial,
    ratio: Exp,
    b: &mut Budget,
) -> Result<Option<Factored>> {
    let c_r = ratio.num.coefficient(0);
    if !c_r.sign().is_gt() {
        return Ok(None);
    }
    let (Some((s1, r1, d1)), Some((s2, r2, d2))) = (
        extract_const_power(m1.sign, &m1.alg, b)?,
        extract_const_power(m2.sign, &m2.alg, b)?,
    ) else {
        return Ok(None);
    };
    let Some(shift) = ratio_power_shift(&c_r, &r1, d1, &r2, d2, &ratio.scale_base, b)? else {
        return Ok(None);
    };
    let rel_sign = s1 * s2;
    let coef_t = if name == op::SUB { -rel_sign } else { rel_sign };
    let shifted_exp = alg_add_const(cover, &ratio.scale_exp, &shift, b)?;
    let factor_exp = Exp {
        scale_base: Q::one(),
        scale_exp: Box::new(zero_alg()),
        ratio_base: ratio.scale_base,
        ratio_exp: Box::new(shifted_exp),
        num: Poly::from_coefficients(vec![Q::one(), Q::from(i64::from(coef_t))]),
        den: Poly::one(),
        guards: Vec::new(),
        invalid: false,
    }
    .normalize(cover, b)?;
    for f in &m2.alg {
        alg_domain_cuts(cover, f, b)?;
    }
    alg_domain_cuts(cover, &m2.exp.scale_exp, b)?;
    alg_domain_cuts(cover, &ratio.scale_exp, b)?;
    let mut out_num: Vec<(Item, bool)> = m1.alg.into_iter().map(|v| (v, false)).collect();
    if !m1.exp.scale_base.is_one() {
        m1.exp.invalid = false;
        out_num.push((Item::Exp(Box::new(m1.exp)), false));
    } else {
        alg_domain_cuts(cover, &m1.exp.scale_exp, b)?;
    }
    out_num.push((Item::Exp(Box::new(factor_exp)), false));
    if out_num.len() > MAX_FACTORED_LEN {
        return Ok(None);
    }
    Ok(Some(Factored {
        sign: m1.sign,
        num: out_num,
        den: Vec::new(),
        guards: Vec::new(),
        invalid: m1.invalid || m2.invalid || ratio.invalid,
        exact: true,
    }))
}

pub(super) fn try_add_sub(
    cover: &mut Cover,
    name: &str,
    lhs: &Item,
    rhs: &Item,
    b: &mut Budget,
) -> Result<Option<Factored>> {
    let (Some(m1), Some(m2)) = (
        as_alg_exp_monomial(cover, lhs, b)?,
        as_alg_exp_monomial(cover, rhs, b)?,
    ) else {
        return Ok(None);
    };
    if m1.exp.scale_base.is_one() && m2.exp.scale_base.is_one() {
        return Ok(None);
    }
    let Some(ratio) = combine_monomial_mul_div(
        cover,
        op::DIV,
        m2.exp.duplicate(b)?,
        m1.exp.duplicate(b)?,
        b,
    )?
    else {
        return Ok(None);
    };
    if !ratio.is_monomial() {
        return Ok(None);
    }
    if ratio.scale_base.is_one() {
        return try_add_same_exp(cover, name, m1, m2, ratio, b);
    }
    try_add_const_power_ratio(cover, name, m1, m2, ratio, b)
}
