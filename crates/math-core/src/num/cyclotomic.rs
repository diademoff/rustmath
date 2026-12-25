//! Sparse Laurent polynomials in z = exp(ix) with coefficients in Z[exp(iπ/12)].
//! Checked operations bound both frequency support and coefficient size.

use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Default)]
pub(crate) struct Coeff([i128; 8]);

impl Coeff {
    fn insert(&mut self, phase: i64, value: i128) -> Option<()> {
        // Φ24(t) = t^8 - t^4 + 1 and t^12 = -1.
        let k = phase.rem_euclid(24);
        let v = if k >= 12 { value.checked_neg()? } else { value };
        let j = (k % 12) as usize;
        if j < 8 {
            self.0[j] = self.0[j].checked_add(v)?;
        } else {
            self.0[j - 4] = self.0[j - 4].checked_add(v)?;
            self.0[j - 8] = self.0[j - 8].checked_sub(v)?;
        }
        Some(())
    }
    fn terms(&self) -> impl Iterator<Item = (i64, i128)> + '_ {
        self.0
            .iter()
            .enumerate()
            .filter(|(_, v)| **v != 0)
            .map(|(i, v)| (i as i64, *v))
    }
    // A single basis term has exact modulus equal to its unsigned coefficient.
    pub fn monomial_norm(self) -> Option<u128> {
        let mut terms = self.terms();
        let size = terms.next()?.1.unsigned_abs();
        terms.next().is_none().then_some(size)
    }
    /// Exact integer value when the cyclotomic coefficient lies in `Z`.
    pub fn as_int(self) -> Option<i128> {
        self.0[1..].iter().all(|&v| v == 0).then_some(self.0[0])
    }
    /// Triangle-inequality upper bound on `|c|` in `Z[exp(i*pi/12)]`.
    pub fn l1_norm(self) -> Option<u128> {
        let mut total = 0u128;
        for (_, v) in self.terms() {
            total = total.checked_add(v.unsigned_abs())?;
        }
        Some(total)
    }
    pub fn unit(phase: i64, scale: i128) -> Option<Self> {
        let mut c = Self::default();
        c.insert(phase, scale)?;
        Some(c)
    }
    pub fn plus(mut self, b: Self) -> Option<Self> {
        for (i, v) in b.terms() {
            self.insert(i, v)?
        }
        Some(self)
    }
    pub fn times(self, b: Self) -> Option<Self> {
        let mut out = Self::default();
        for (i, a) in self.terms() {
            for (j, v) in b.terms() {
                out.insert(i + j, a.checked_mul(v)?)?
            }
        }
        Some(out)
    }
    /// Complex conjugate in `Z[exp(i*pi/12)]` mapping `zeta_24^j -> zeta_24^{-j}`.
    pub fn conj(self) -> Option<Self> {
        let mut out = Self::default();
        for (i, v) in self.terms() {
            out.insert(-i, v)?;
        }
        Some(out)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Poly(pub BTreeMap<i64, Coeff>);
impl Poly {
    pub fn term(freq: i64, phase: i64, scale: i128) -> Option<Self> {
        let mut p = Self::default();
        p.insert(freq, Coeff::unit(phase, scale)?)?;
        Some(p)
    }
    pub fn scalar(n: i128) -> Option<Self> {
        Self::term(0, 0, n)
    }
    pub fn insert(&mut self, k: i64, c: Coeff) -> Option<()> {
        if !(-144..=144).contains(&k) {
            return None;
        }
        let value = self.0.get(&k).copied().unwrap_or_default().plus(c)?;
        if value == Coeff::default() {
            self.0.remove(&k);
        } else {
            self.0.insert(k, value);
        }
        Some(())
    }
    pub fn add(mut self, b: &Self) -> Option<Self> {
        for (&k, &c) in &b.0 {
            self.insert(k, c)?
        }
        Some(self)
    }
    pub fn mul(&self, b: &Self) -> Option<Self> {
        let mut out = Self::default();
        for (&k, &c) in &self.0 {
            for (&j, &d) in &b.0 {
                out.insert(k + j, c.times(d)?)?
            }
        }
        Some(out)
    }
    // A Laurent monomial is nonzero everywhere on the unit circle.
    pub fn shifted(&self) -> Option<Self> {
        let start = *self.0.keys().next()?;
        let mut out = Self::default();
        for (&k, &c) in &self.0 {
            out.insert(k - start, c)?
        }
        Some(out)
    }
    /// True when `|p(z)| > 0` for all `|z| = 1` via strict monomial-norm dominance.
    pub fn excludes_unit_roots(&self) -> Option<bool> {
        if self.0.is_empty() {
            return Some(false);
        }
        if self.0.len() == 1 {
            return Some(true);
        }
        let mut sum_upper = 0u128;
        for c in self.0.values() {
            sum_upper = sum_upper.checked_add(c.l1_norm()?)?;
        }
        for c in self.0.values() {
            if let Some(exact) = c.monomial_norm()
                && let Some(rest) = sum_upper.checked_sub(exact)
                && exact > rest
            {
                return Some(true);
            }
        }
        if palindromic_chebyshev_nonzero(self) {
            return Some(true);
        }
        // For complex-coefficient Laurent polynomials, H(z) = p(z) * p^*(z) equals |p(z)|^2 on
        // |z|=1. If H(z) is diagonally dominant, or if S(z) = H(z)*H(z^{-1}) is real palindromic
        // and Sturm-certified root-free on [-1, 1], then p has no unit-circle roots.
        if self.0.len() <= 24
            && let Some(h) = self.hermitian_sq()
        {
            if h.monomial_norm_dominates() == Some(true) || palindromic_chebyshev_nonzero(&h) {
                return Some(true);
            }
            if h.0.len() <= 16
                && let Some(s) = h.mul(&h.reversed()?)
                && (s.monomial_norm_dominates() == Some(true) || palindromic_chebyshev_nonzero(&s))
            {
                return Some(true);
            }
        }
        Some(false)
    }
    fn monomial_norm_dominates(&self) -> Option<bool> {
        let mut sum_upper = 0u128;
        for c in self.0.values() {
            sum_upper = sum_upper.checked_add(c.l1_norm()?)?;
        }
        for c in self.0.values() {
            if let Some(exact) = c.monomial_norm()
                && let Some(rest) = sum_upper.checked_sub(exact)
                && exact > rest
            {
                return Some(true);
            }
        }
        Some(false)
    }
    fn reversed(&self) -> Option<Self> {
        let mut out = Self::default();
        for (&k, &c) in &self.0 {
            out.insert(-k, c)?;
        }
        Some(out)
    }
    /// Exact evaluation at `z = exp(i * phase_j * pi / 12)`.
    pub fn eval_unit(&self, phase_j: i64) -> Option<Coeff> {
        let mut acc = Coeff::default();
        for (&k, &c) in &self.0 {
            let rot = Coeff::unit(k.checked_mul(phase_j)?, 1)?;
            acc = acc.plus(c.times(rot)?)?;
        }
        Some(acc)
    }
    /// Computes `p(z) * p^*(z)` where `p^*(z) = sum conj(c_k) z^{-k}` (equals `|p(z)|^2` on `|z|=1`).
    pub fn hermitian_sq(&self) -> Option<Self> {
        let mut conj_p = Self::default();
        for (&k, &c) in &self.0 {
            conj_p.insert(-k, c.conj()?)?;
        }
        self.mul(&conj_p)
    }
    /// Exact division by `z^m - exp(i*j*pi/12)`, verified by multiplying back.
    pub fn divide_binomial(&self, m: i64, j: i64) -> Option<Self> {
        let degree = *self.0.keys().next_back()?;
        if m <= 0 || degree < m {
            return None;
        }
        let inverse = Coeff::unit(-j, 1)?;
        let mut q = Self::default();
        for k in 0..=degree - m {
            let lower = q.0.get(&(k - m)).copied().unwrap_or_default();
            let term = self.0.get(&k).copied().unwrap_or_default();
            q.insert(
                k,
                lower
                    .plus(term.times(Coeff::unit(0, -1)?)?)?
                    .times(inverse)?,
            )?;
        }
        let factor = Self::term(m, 0, 1)?.add(&Self::term(0, j, -1)?)?;
        (q.mul(&factor)? == *self).then_some(q)
    }
}

/// Proves a Laurent polynomial `p(z)` has no roots on `|z| = 1` when, up to a unit
/// cyclotomic factor `zeta_24^r` (and optional `z -> i*z` quarter-turn), it is an
/// integer palindromic polynomial `Q(cos(g*theta))` with `Q(t) != 0` on `[-1, 1]`
/// certified by exact Sturm counting.
fn palindromic_chebyshev_nonzero(p: &Poly) -> bool {
    let (Some(&lo), Some(&hi)) = (p.0.keys().next(), p.0.keys().next_back()) else {
        return false;
    };
    let span = hi - lo;
    if span <= 0 || span % 2 != 0 {
        return false;
    }
    let mid = lo + span / 2;
    let first = match p.0.get(&lo).copied() {
        Some(c) => c,
        None => return false,
    };
    for q_turn in 0..12_i64 {
        for rot in 0..12_i64 {
            let Some(unit) = Coeff::unit(rot, 1) else {
                continue;
            };
            let Some(scaled_first) = first
                .times(unit)
                .and_then(|c| Coeff::unit(q_turn * (lo - mid), 1).and_then(|u| c.times(u)))
            else {
                continue;
            };
            if scaled_first.as_int().is_none() {
                continue;
            }
            if check_palindromic_rotated(p, mid, span, unit, q_turn) {
                return true;
            }
        }
    }
    false
}

fn check_palindromic_rotated(p: &Poly, mid: i64, span: i64, unit: Coeff, q_turn: i64) -> bool {
    let mut step = 0_i64;
    let mut int_terms: Vec<(i64, i128)> = Vec::new();
    let get_int = |k: i64| -> Option<i128> {
        let c = *p.0.get(&k)?;
        let turn = Coeff::unit(q_turn * (k - mid), 1)?;
        c.times(unit)?.times(turn)?.as_int()
    };
    for &k in p.0.keys() {
        let Some(v) = get_int(k) else {
            return false;
        };
        let off = k - mid;
        let mirror = mid - off;
        if get_int(mirror) != Some(v) {
            return false;
        }
        if off > 0 {
            step = gcd_i64(step, off);
        }
        if off >= 0 {
            int_terms.push((off, v));
        }
    }
    if step == 0 || (span / 2) / step > 12 {
        return false;
    }
    let m_max = ((span / 2) / step) as usize;
    let Some(q) = build_chebyshev_poly(&int_terms, step, m_max) else {
        return false;
    };
    let minus_one = crate::num::Rat::from_i64(-1);
    let plus_one = crate::num::Rat::one();
    let (Some(v_lo), Some(v_hi)) = (eval_poly(&q, &minus_one), eval_poly(&q, &plus_one)) else {
        return false;
    };
    !v_lo.is_zero() && !v_hi.is_zero() && sturm_count_open_unit(&q) == Some(0)
}

fn build_chebyshev_poly(
    int_terms: &[(i64, i128)],
    step: i64,
    m_max: usize,
) -> Option<Vec<crate::num::Rat>> {
    let cheb = chebyshev_table(m_max);
    let mut q = vec![crate::num::Rat::zero(); m_max + 1];
    for &(off, v) in int_terms {
        let idx = (off / step) as usize;
        let scale = if off == 0 { v } else { v.checked_mul(2)? };
        let s_rat = rat_from_i128(scale).ok()?;
        for (deg, c_val) in cheb[idx].iter().enumerate() {
            q[deg] = q[deg].checked_add(&s_rat.checked_mul(c_val).ok()?).ok()?;
        }
    }
    trim_poly(&mut q);
    (!q.is_empty()).then_some(q)
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.abs()
}

fn rat_from_i128(v: i128) -> Result<crate::num::Rat, crate::num::NumError> {
    let i = crate::num::Int::parse_decimal(&v.to_string())?;
    Ok(crate::num::Rat::from_int(i))
}

fn chebyshev_table(max_m: usize) -> Vec<Vec<crate::num::Rat>> {
    use crate::num::Rat;
    let mut table = Vec::with_capacity(max_m + 1);
    table.push(vec![Rat::one()]);
    if max_m >= 1 {
        table.push(vec![Rat::zero(), Rat::one()]);
    }
    let two = Rat::from_i64(2);
    for m in 2..=max_m {
        let mut next = vec![Rat::zero(); m + 1];
        for (i, c) in table[m - 1].iter().enumerate() {
            if let Ok(v) = c.checked_mul(&two) {
                next[i + 1] = v;
            }
        }
        for (i, c) in table[m - 2].iter().enumerate() {
            if let Ok(v) = next[i].checked_sub(c) {
                next[i] = v;
            }
        }
        table.push(next);
    }
    table
}

fn trim_poly(p: &mut Vec<crate::num::Rat>) {
    while p.last().is_some_and(crate::num::Rat::is_zero) {
        p.pop();
    }
}

fn eval_poly(p: &[crate::num::Rat], x: &crate::num::Rat) -> Option<crate::num::Rat> {
    let mut acc = crate::num::Rat::zero();
    for c in p.iter().rev() {
        acc = acc.checked_mul(x).ok()?.checked_add(c).ok()?;
    }
    Some(acc)
}

fn deriv_poly(p: &[crate::num::Rat]) -> Option<Vec<crate::num::Rat>> {
    if p.len() <= 1 {
        return Some(Vec::new());
    }
    let mut out = Vec::with_capacity(p.len() - 1);
    for (i, c) in p.iter().enumerate().skip(1) {
        let idx = i64::try_from(i).ok()?;
        out.push(c.checked_mul(&crate::num::Rat::from_i64(idx)).ok()?);
    }
    trim_poly(&mut out);
    Some(out)
}

fn rem_poly(a: &[crate::num::Rat], b: &[crate::num::Rat]) -> Option<Vec<crate::num::Rat>> {
    if b.is_empty() {
        return None;
    }
    let mut r = a.to_vec();
    trim_poly(&mut r);
    let b_deg = b.len() - 1;
    let b_lead = b[b_deg].clone();
    while r.len() >= b.len() {
        let shift = r.len() - b.len();
        let factor = r.last()?.checked_div(&b_lead).ok()?;
        for (i, bc) in b.iter().enumerate() {
            let prod = factor.checked_mul(bc).ok()?;
            r[shift + i] = r[shift + i].checked_sub(&prod).ok()?;
        }
        trim_poly(&mut r);
    }
    Some(r)
}

fn gcd_poly(
    mut a: Vec<crate::num::Rat>,
    mut b: Vec<crate::num::Rat>,
) -> Option<Vec<crate::num::Rat>> {
    while !b.is_empty() {
        let r = rem_poly(&a, &b)?;
        a = b;
        b = r;
    }
    Some(a)
}

fn div_exact_poly(a: &[crate::num::Rat], b: &[crate::num::Rat]) -> Option<Vec<crate::num::Rat>> {
    let mut r = a.to_vec();
    trim_poly(&mut r);
    if b.is_empty() || r.len() < b.len() {
        return None;
    }
    let b_lead = b.last()?;
    let mut q = vec![crate::num::Rat::zero(); r.len() - b.len() + 1];
    while r.len() >= b.len() {
        let shift = r.len() - b.len();
        let factor = r.last()?.checked_div(b_lead).ok()?;
        q[shift] = factor.clone();
        for (i, bc) in b.iter().enumerate() {
            let prod = factor.checked_mul(bc).ok()?;
            r[shift + i] = r[shift + i].checked_sub(&prod).ok()?;
        }
        trim_poly(&mut r);
    }
    r.is_empty().then_some(q)
}

fn sturm_count_open_unit(q: &[crate::num::Rat]) -> Option<usize> {
    if q.len() <= 1 {
        return Some(0);
    }
    let d = deriv_poly(q)?;
    let g = gcd_poly(q.to_vec(), d)?;
    let sqfree = if g.len() > 1 {
        div_exact_poly(q, &g)?
    } else {
        q.to_vec()
    };
    let mut chain = vec![sqfree.clone(), deriv_poly(&sqfree)?];
    while let Some(last) = chain.last() {
        if last.len() <= 1 {
            break;
        }
        let prev = &chain[chain.len() - 2];
        let mut r = rem_poly(prev, last)?;
        for c in &mut r {
            *c = c.neg_val();
        }
        if r.is_empty() {
            break;
        }
        chain.push(r);
    }
    let minus_one = crate::num::Rat::from_i64(-1);
    let plus_one = crate::num::Rat::one();
    let v_lo = sign_variations(&chain, &minus_one)?;
    let v_hi = sign_variations(&chain, &plus_one)?;
    v_lo.checked_sub(v_hi)
}

fn sign_variations(chain: &[Vec<crate::num::Rat>], x: &crate::num::Rat) -> Option<usize> {
    let mut prev_pos: Option<bool> = None;
    let mut count = 0usize;
    for p in chain {
        let v = eval_poly(p, x)?;
        if v.is_zero() {
            continue;
        }
        let pos = v.is_positive();
        if prev_pos.is_some_and(|p| p != pos) {
            count += 1;
        }
        prev_pos = Some(pos);
    }
    Some(count)
}
