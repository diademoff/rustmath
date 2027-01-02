//! Exact change of variable for rational exponentials. No input
//! order, proposed coefficient, or proposed factorization is trusted.
use super::super::{CertError, Meter, Q, Result, SignDomain, Value};
use super::Exp;
use super::alg::{affine_relation, alg_add_const, alg_constant_value, alg_scale, copy_alg};
use super::lin_combo::LinCombo;
use super::lin_lift::unit_exp_one;
use super::poly::{
    MAX_ALIGN_SCALE, MAX_EXP_DEG, MAX_SHIFT, exact_log_int, primitive_base, rat_pow_checked,
};
use malachite_base::num::arithmetic::traits::Gcd;

pub(super) struct Family {
    pub(super) t: Value,
    pub(super) terms: Vec<(Q, Q)>,
}

// Find one origin satisfying every shift before any exponentiation.
// For e_i = a_i*f + b_i and t = (f+h)/d we need both a_i*d and
// b_i - a_i*h integral. Reduced slope denominators fix h modulo d.
fn origin(relations: &[(Q, Q)], d: i64, m: &mut Meter<'_>) -> Result<Option<i64>> {
    m.pay(2 * d as usize * relations.len(), 0)?;
    let bits = m.bits();
    'candidate: for h in -(d - 1) / 2..=d / 2 {
        let q = Q::from_pair(h, 1, bits)?;
        for (a, b) in relations {
            let rem = b.checked_sub(&a.checked_mul(&q, bits)?, bits)?;
            if !matches!(rem.exponent(), Ok((j, 1)) if j.unsigned_abs() <= MAX_SHIFT as u64) {
                continue 'candidate;
            }
        }
        return Ok(Some(h));
    }
    Ok(None)
}

impl Family {
    pub(super) fn align(
        input: &[(Q, Option<&Exp>)],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        let Some((first, f)) = input
            .iter()
            .enumerate()
            .find_map(|(i, (_, e))| e.map(|e| (i, &*e.scale_exp)))
        else {
            return Ok(None);
        };
        m.pay(input.len() * 4, input.len() * 2 * size_of::<(Q, Q)>())?;
        let bits = m.bits();
        let mut relations = Vec::with_capacity(input.len());
        let mut d = 1u32;
        for (i, (_, e)) in input.iter().enumerate() {
            let pair = match e {
                None => (Q::zero(), Q::zero()),
                Some(_) if i == first => (Q::one(), Q::zero()),
                Some(e) => {
                    let Some(pair) = affine_relation(f, &e.scale_exp, line, m)? else {
                        return Ok(None);
                    };
                    pair
                }
            };
            let (_, den) = pair.0.exponent()?;
            d = d / d.gcd(den) * den;
            if d > MAX_ALIGN_SCALE {
                return Ok(None);
            }
            relations.push(pair);
        }
        let d = i64::from(d);
        let Some(h) = origin(&relations, d, m)? else {
            return Ok(None);
        };
        let h = Q::from_pair(h, 1, bits)?;
        let scale = Q::from_pair(d, 1, bits)?;
        let unit = Q::one();
        let mut terms = Vec::with_capacity(input.len());
        for ((weight, e), (a, b)) in input.iter().zip(relations) {
            let base = e.map_or(&unit, |e| &e.scale_base);
            if base.sign_i8() <= 0 {
                return Err(CertError::UnsupportedOperator);
            }
            let (k, 1) = a.checked_mul(&scale, bits)?.exponent()? else {
                return Ok(None);
            };
            let (j, 1) = b.checked_sub(&a.checked_mul(&h, bits)?, bits)?.exponent()? else {
                return Ok(None);
            };
            let (Some(r), Some(w)) = (rat_pow_checked(base, k, m)?, rat_pow_checked(base, j, m)?)
            else {
                return Ok(None);
            };
            terms.push((r, weight.checked_mul(&w, bits)?));
        }
        let shifted = alg_add_const(f, &h, line, m)?;
        let t = alg_scale(&shifted, &Q::from_pair(1, d, bits)?, line, m)?;
        Ok(Some(Self { terms, t }))
    }

    pub(super) fn polynomial(
        &self,
        valid: Vec<bool>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Exp>> {
        let Some(lo) = self.terms.iter().map(|(r, _)| r).min() else {
            return Ok(None);
        };
        let hi = self.terms.iter().map(|(r, _)| r).max().unwrap_or(lo);
        let bits = m.bits();
        let mut e = unit_exp_one(line);
        e.valid = valid;
        e.scale_base = lo.clone();
        *e.scale_exp = copy_alg(&self.t, m)?;
        if !e.normalize_scale(line, m)? {
            return Ok(None);
        }
        let (r, span) = primitive_base(&hi.checked_div(lo, bits)?, m)?.unwrap_or((Q::one(), 0));
        m.pay(self.terms.len(), self.terms.len() * size_of::<u64>())?;
        let mut indices = Vec::with_capacity(self.terms.len());
        let mut step = span.unsigned_abs();
        for (base, _) in &self.terms {
            let ratio = base.checked_div(lo, bits)?;
            let Some(k) = exact_log_int(&ratio, &r, m)? else {
                return Ok(None);
            };
            if !(0..=span).contains(&k) {
                return Ok(None);
            }
            step = step.gcd(k.unsigned_abs());
            indices.push(k.unsigned_abs());
        }
        let stride = step.max(1);
        let degree = span.unsigned_abs() / stride;
        if degree > MAX_EXP_DEG as u64 {
            return Ok(None);
        }
        m.coefficients(degree as usize + 1)?;
        let mut p = vec![Q::zero(); degree as usize + 1];
        for (k, (_, c)) in indices.into_iter().zip(&self.terms) {
            let slot = &mut p[(k / stride) as usize];
            *slot = slot.checked_add(c, bits)?;
        }
        if span > 0 {
            e.ratio_base = r;
            *e.ratio_exp = alg_scale(&self.t, &Q::from_pair(stride as i64, 1, bits)?, line, m)?;
        }
        e.num = crate::poly_q::trim_zeros(p);
        Ok(Some(e.normalize(line, m)?))
    }
}

pub(super) fn common_sign(a: i8, b: i8) -> Option<i8> {
    match (a, b) {
        (0, x) | (x, 0) => Some(x),
        _ if a == b => Some(a),
        _ => None,
    }
}

// Abel summation. For strictly decreasing positive weights the sum
// is a positive combination of prefix sums. Group equal bases first.
fn prefixes<'a>(rows: impl Iterator<Item = &'a Q>, m: &mut Meter<'_>) -> Result<(Option<i8>, i8)> {
    let mut total = Q::zero();
    let mut sign = Some(0);
    for c in rows {
        total = total.checked_add(c, m.bits())?;
        sign = sign.and_then(|z| common_sign(z, total.sign_i8()));
    }
    Ok((sign, total.sign_i8()))
}

// The factor b_min^h is positive. At a verified zero h, the reversed
// partial sums are negatives of the forward sums, so one pass suffices.
fn translated_order(
    terms: &[(Q, Q)],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, i8, i8)>> {
    let Some((min, _)) = terms.first() else {
        return Ok(None);
    };
    m.pay(terms.len(), terms.len() * size_of::<Q>())?;
    let mut weights = Vec::with_capacity(terms.len());
    'levels: for h in line.levels() {
        let (p, q) = h.exponent()?;
        weights.clear();
        for (base, c) in terms {
            let ratio = base.checked_div(min, m.bits())?;
            m.pay((ratio.width() as usize + 1) * q as usize, 0)?;
            let Some(root) = ratio.root_magnitude(q) else {
                continue 'levels;
            };
            let Some(power) = rat_pow_checked(&root, p, m)? else {
                continue 'levels;
            };
            weights.push(c.checked_mul(&power, m.bits())?);
        }
        if let (Some(s), total) = prefixes(weights.iter(), m)?
            && s != 0
            && (total == 0 || prefixes(weights.iter().rev(), m)?.0 == Some(s))
        {
            return Ok(Some((h.clone(), s, total)));
        }
    }
    Ok(None)
}

impl Family {
    fn from_sum(lc: &LinCombo, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Option<Self>> {
        let mut input = Vec::with_capacity(lc.terms.len());
        for term in &lc.terms {
            let Some(mut c) = alg_constant_value(&term.alg, line, m)? else {
                return Ok(None);
            };
            let atom = match &term.trans {
                None => None,
                Some(Value::Exp(e)) if e.is_monomial() && e.den.len() == 1 => {
                    let n = e.num.first().cloned().unwrap_or_else(Q::zero);
                    c = c
                        .checked_mul(&n, m.bits())?
                        .checked_div(&e.den[0], m.bits())?;
                    Some(e.as_ref())
                }
                _ => return Ok(None),
            };
            input.push((c, atom));
        }
        Family::align(&input, line, m)
    }

    fn ordered_signs(
        &mut self,
        valid: &[bool],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        self.terms.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        m.pay(self.terms.len(), self.terms.len() * size_of::<(Q, Q)>())?;
        let mut groups = Vec::with_capacity(self.terms.len());
        for rows in self.terms.chunk_by(|a, b| a.0 == b.0) {
            let c = rows
                .iter()
                .try_fold(Q::zero(), |z, (_, c)| z.checked_add(c, m.bits()))?;
            if !c.is_zero() {
                groups.push((rows[0].0.clone(), c));
            }
        }
        let (mut neg, mut center) = prefixes(groups.iter().map(|(_, c)| c), m)?;
        let (mut pos, _) = prefixes(groups.iter().rev().map(|(_, c)| c), m)?;
        if neg == Some(center) && pos == neg {
            return Ok(valid.iter().map(|ok| ok.then_some(center)).collect());
        }
        let mut signs = if (neg.is_none() || pos.is_none())
            && center != 0
            && let Some((h, s, total)) = translated_order(&groups, line, m)?
        {
            if total != 0 {
                return Ok(valid.iter().map(|ok| ok.then_some(total)).collect());
            }
            neg = Some(s);
            pos = Some(-s);
            center = 0;
            alg_add_const(&self.t, &h.neg(), line, m)?.signs(line, m)?
        } else {
            self.t.signs(line, m)?
        };
        for (s, &ok) in signs.iter_mut().zip(valid) {
            *s = if ok {
                Some(
                    match *s {
                        Some(-1) => neg,
                        Some(0) => Some(center),
                        Some(1) => pos,
                        _ => return Err(CertError::CompletenessUnproved),
                    }
                    .ok_or(CertError::TranscendentalSignUnproved)?,
                )
            } else {
                None
            };
        }
        Ok(signs)
    }
}

pub(super) fn signs(
    lc: &LinCombo,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<Option<i8>>> {
    let n = lc.terms.len();
    m.pay(
        n * (line.len() + n),
        line.len() * size_of::<Option<i8>>() + n * size_of::<(Q, Option<&Exp>)>(),
    )?;
    if let Some(mut group) = Family::from_sum(lc, line, m)? {
        let Some(e) = group.polynomial(lc.valid.clone(), line, m)? else {
            return group.ordered_signs(&lc.valid, line, m);
        };
        let signs = e.signs(line, m)?;
        if signs.len() != lc.valid.len()
            || signs
                .iter()
                .zip(&lc.valid)
                .any(|(s, ok)| s.is_some() != *ok)
        {
            return Err(CertError::CompletenessUnproved);
        }
        return Ok(signs);
    }
    super::shifted_sum::signs(lc, line, m)
}
