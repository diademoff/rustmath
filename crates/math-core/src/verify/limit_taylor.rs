//! Independent exact-rational formal Laurent series limit verifier for `verify`.
//!
//! Tracks exact truncation order `coeffs.len()` on every operation and fails
//! closed (`None`) whenever cancellation exhausts known terms — never uses floats
//! and never claims a zero limit without an exact non-cancelling certificate.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::{Int, Rat};

use super::{exact_eval, trig_equiv};

const PREC: usize = 10;
const MAX_DEPTH: usize = 32;

/// Truncated formal Laurent series `sum_{i=0}^{coeffs.len()-1} coeffs[i] * t^(shift + i) + O(t^(shift + coeffs.len()))`.
///
/// Exact zero (`0`) is represented by `exact_zero == true`. Any non-exact series
/// with `coeffs.is_empty()` represents an exhausted precision budget (fail closed).
#[derive(Clone)]
struct Laurent {
    shift: i32,
    coeffs: Vec<Rat>,
    exact_zero: bool,
}

impl Laurent {
    fn zero() -> Self {
        Self {
            shift: 0,
            coeffs: Vec::new(),
            exact_zero: true,
        }
    }

    fn constant(val: Rat) -> Self {
        if val.is_zero() {
            return Self::zero();
        }
        let mut coeffs = vec![Rat::zero(); PREC];
        coeffs[0] = val;
        Self {
            shift: 0,
            coeffs,
            exact_zero: false,
        }
    }

    fn var_t() -> Self {
        let mut coeffs = vec![Rat::zero(); PREC];
        coeffs[0] = Rat::one();
        Self {
            shift: 1,
            coeffs,
            exact_zero: false,
        }
    }

    fn normalize(mut self) -> Option<Self> {
        if self.exact_zero {
            return Some(self);
        }
        let lead = self.coeffs.iter().position(|c| !c.is_zero())?;
        if lead > 0 {
            self.coeffs.drain(0..lead);
            self.shift = self.shift.checked_add(i32::try_from(lead).ok()?)?;
        }
        self.coeffs.truncate(PREC);
        Some(self)
    }

    fn add(&self, other: &Self) -> Option<Self> {
        if self.exact_zero {
            return Some(other.clone());
        }
        if other.exact_zero {
            return Some(self.clone());
        }
        let shift = self.shift.min(other.shift);
        let end_a = self
            .shift
            .checked_add(i32::try_from(self.coeffs.len()).ok()?)?;
        let end_b = other
            .shift
            .checked_add(i32::try_from(other.coeffs.len()).ok()?)?;
        let end = end_a.min(end_b);
        if end <= shift {
            return None;
        }
        let len = usize::try_from(end.checked_sub(shift)?).ok()?.min(PREC);
        let mut coeffs = vec![Rat::zero(); len];
        for (i, slot) in coeffs.iter_mut().enumerate() {
            let exp = shift.checked_add(i32::try_from(i).ok()?)?;
            let a = self.coeff_at(exp);
            let b = other.coeff_at(exp);
            *slot = a.checked_add(&b).ok()?;
        }
        Self {
            shift,
            coeffs,
            exact_zero: false,
        }
        .normalize()
    }

    fn coeff_at(&self, exp: i32) -> Rat {
        if self.exact_zero || exp < self.shift {
            return Rat::zero();
        }
        usize::try_from(exp - self.shift)
            .ok()
            .and_then(|idx| self.coeffs.get(idx))
            .cloned()
            .unwrap_or_else(Rat::zero)
    }

    fn scale(&self, factor: &Rat) -> Option<Self> {
        if self.exact_zero || factor.is_zero() {
            return Some(Self::zero());
        }
        let coeffs: Option<Vec<Rat>> = self
            .coeffs
            .iter()
            .map(|c| c.checked_mul(factor).ok())
            .collect();
        Some(Self {
            shift: self.shift,
            coeffs: coeffs?,
            exact_zero: false,
        })
    }

    fn mul(&self, other: &Self) -> Option<Self> {
        if self.exact_zero || other.exact_zero {
            return Some(Self::zero());
        }
        let len = self.coeffs.len().min(other.coeffs.len()).min(PREC);
        if len == 0 {
            return None;
        }
        let shift = self.shift.checked_add(other.shift)?;
        let mut coeffs = vec![Rat::zero(); len];
        for i in 0..len {
            let mut sum = Rat::zero();
            for j in 0..=i {
                let prod = self.coeffs[j].checked_mul(&other.coeffs[i - j]).ok()?;
                sum = sum.checked_add(&prod).ok()?;
            }
            coeffs[i] = sum;
        }
        Self {
            shift,
            coeffs,
            exact_zero: false,
        }
        .normalize()
    }

    fn inv(&self) -> Option<Self> {
        if self.exact_zero || self.coeffs.is_empty() || self.coeffs[0].is_zero() {
            return None;
        }
        let len = self.coeffs.len().min(PREC);
        let inv0 = self.coeffs[0].checked_recip().ok()?;
        let mut out = vec![Rat::zero(); len];
        out[0] = inv0.clone();
        for k in 1..len {
            let mut sum = Rat::zero();
            for j in 1..=k {
                let prod = self.coeffs[j].checked_mul(&out[k - j]).ok()?;
                sum = sum.checked_add(&prod).ok()?;
            }
            out[k] = sum.neg_val().checked_mul(&inv0).ok()?;
        }
        Self {
            shift: self.shift.checked_neg()?,
            coeffs: out,
            exact_zero: false,
        }
        .normalize()
    }

    fn pow_int(&self, exp: i64) -> Option<Self> {
        if exp == 0 {
            return (!self.exact_zero).then(|| Self::constant(Rat::one()));
        }
        if exp.unsigned_abs() > 16 {
            return None;
        }
        let mut base = if exp < 0 { self.inv()? } else { self.clone() };
        let mut res = Self::constant(Rat::one());
        let mut n = exp.unsigned_abs();
        while n > 0 {
            if n & 1 == 1 {
                res = res.mul(&base)?;
            }
            n >>= 1;
            if n > 0 {
                base = base.mul(&base)?;
            }
        }
        Some(res)
    }

    fn compose_maclaurin(&self, mac: &[Rat]) -> Option<Self> {
        if self.exact_zero {
            return Some(Self::constant(
                mac.first().cloned().unwrap_or_else(Rat::zero),
            ));
        }
        if self.shift < 1 {
            return None;
        }
        let max_terms = mac.len().min(PREC);
        let mut total = Self::constant(mac[0].clone());
        let mut power = Self::constant(Rat::one());
        for coeff in mac.iter().take(max_terms).skip(1) {
            power = power.mul(self)?;
            if !coeff.is_zero() {
                total = total.add(&power.scale(coeff)?)?;
            }
        }
        Some(total)
    }
}

/// Proves a finite limit at a rational point or `±∞` via exact formal Laurent expansion.
pub(super) fn laurent_limit_matches(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    claimed: &Expr,
) -> bool {
    let Some(x_series) = x_at_point(point) else {
        return false;
    };
    if !point.is_pos_infinity()
        && !point.is_neg_infinity()
        && let Expr::Pow(base, exp) = body
        && let Some(val) = exp_indeterminate_limit(base, exp, var, &x_series)
    {
        return trig_equiv::equivalent(&val, claimed);
    }
    let Some(series) = eval_laurent(body, var, &x_series, 0) else {
        return false;
    };
    let value = if series.exact_zero || series.shift > 0 {
        Expr::int(0)
    } else if series.shift == 0 {
        rat_expr(&series.coeffs[0])
    } else {
        return false;
    };
    trig_equiv::equivalent(&value, claimed)
}

fn x_at_point(point: &Expr) -> Option<Laurent> {
    if point.is_pos_infinity() {
        return Laurent::var_t().inv();
    }
    if point.is_neg_infinity() {
        return Laurent::var_t().inv()?.scale(&Rat::from_i64(-1));
    }
    let a = exact_eval::constant_rational(point)?;
    Laurent::constant(a).add(&Laurent::var_t())
}

fn exp_indeterminate_limit(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    x_series: &Laurent,
) -> Option<Expr> {
    let f = eval_laurent(base, var, x_series, 0)?;
    if f.exact_zero || f.shift != 0 || f.coeffs.first() != Some(&Rat::one()) {
        return None;
    }
    let u = f.add(&Laurent::constant(Rat::from_i64(-1)))?;
    let ln_f = ln_one_plus(&u)?;
    let g = eval_laurent(exp, var, x_series, 0)?;
    let prod = g.mul(&ln_f)?;
    if prod.exact_zero || prod.shift > 0 {
        return Some(Expr::int(1));
    }
    (prod.shift == 0).then(|| Expr::pow(Expr::Const(MathConst::E), rat_expr(&prod.coeffs[0])))
}

fn eval_laurent(expr: &Expr, var: &SymbolId, x_series: &Laurent, depth: usize) -> Option<Laurent> {
    if depth > MAX_DEPTH {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Some(Laurent::constant(Rat::from_int(v.clone()))),
        Expr::Rat(r) => Some(Laurent::constant(r.clone())),
        Expr::Symbol(s) if s == var => Some(x_series.clone()),
        Expr::Add(items) => {
            let mut acc = Laurent::zero();
            for item in items {
                acc = acc.add(&eval_laurent(item, var, x_series, next)?)?;
            }
            Some(acc)
        }
        Expr::Mul(items) => {
            let mut acc = Laurent::constant(Rat::one());
            for item in items {
                acc = acc.mul(&eval_laurent(item, var, x_series, next)?)?;
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => eval_pow_laurent(base, exp, var, x_series, next),
        Expr::Func(kind, args) if args.len() == 1 => {
            let arg = eval_laurent(&args[0], var, x_series, next)?;
            eval_func_laurent(*kind, &arg)
        }
        _ => None,
    }
}

fn eval_pow_laurent(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    x_series: &Laurent,
    depth: usize,
) -> Option<Laurent> {
    if matches!(base, Expr::Const(MathConst::E)) {
        let u = eval_laurent(exp, var, x_series, depth)?;
        return u.compose_maclaurin(&exp_mac()?);
    }
    let r = exact_eval::constant_rational(exp)?;
    let b = eval_laurent(base, var, x_series, depth)?;
    if r.is_integer() {
        return b.pow_int(r.numer().to_i64()?);
    }
    if b.exact_zero || b.shift != 0 || b.coeffs.first() != Some(&Rat::one()) {
        return None;
    }
    let u = b.add(&Laurent::constant(Rat::from_i64(-1)))?;
    binomial_series(&r, &u)
}

fn eval_func_laurent(kind: FuncKind, arg: &Laurent) -> Option<Laurent> {
    match kind {
        FuncKind::Sin => arg.compose_maclaurin(&sin_mac()?),
        FuncKind::Cos => arg.compose_maclaurin(&cos_mac()?),
        FuncKind::Tan => {
            let s = arg.compose_maclaurin(&sin_mac()?)?;
            let c = arg.compose_maclaurin(&cos_mac()?)?;
            s.mul(&c.inv()?)
        }
        FuncKind::Cot => {
            let s = arg.compose_maclaurin(&sin_mac()?)?;
            let c = arg.compose_maclaurin(&cos_mac()?)?;
            c.mul(&s.inv()?)
        }
        FuncKind::Sec => arg.compose_maclaurin(&cos_mac()?)?.inv(),
        FuncKind::Csc => arg.compose_maclaurin(&sin_mac()?)?.inv(),
        FuncKind::Sinh => arg.compose_maclaurin(&sinh_mac()?),
        FuncKind::Cosh => arg.compose_maclaurin(&cosh_mac()?),
        FuncKind::Tanh => {
            let s = arg.compose_maclaurin(&sinh_mac()?)?;
            let c = arg.compose_maclaurin(&cosh_mac()?)?;
            s.mul(&c.inv()?)
        }
        FuncKind::Atan => arg.compose_maclaurin(&atan_mac()?),
        FuncKind::Ln => {
            if arg.exact_zero || arg.shift != 0 || arg.coeffs.first() != Some(&Rat::one()) {
                return None;
            }
            let u = arg.add(&Laurent::constant(Rat::from_i64(-1)))?;
            ln_one_plus(&u)
        }
        FuncKind::Sqrt => {
            if arg.exact_zero || arg.shift != 0 || arg.coeffs.first() != Some(&Rat::one()) {
                return None;
            }
            let u = arg.add(&Laurent::constant(Rat::from_i64(-1)))?;
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            binomial_series(&half, &u)
        }
        _ => None,
    }
}

fn ln_one_plus(u: &Laurent) -> Option<Laurent> {
    let mut mac = vec![Rat::zero(); PREC];
    for (k, slot) in mac.iter_mut().enumerate().skip(1) {
        let sign = if k % 2 == 1 { 1i64 } else { -1i64 };
        *slot = Rat::new(Int::from_i64(sign), Int::from_i64(i64::try_from(k).ok()?)).ok()?;
    }
    u.compose_maclaurin(&mac)
}

fn binomial_series(alpha: &Rat, u: &Laurent) -> Option<Laurent> {
    let mut mac = Vec::with_capacity(PREC);
    let mut coeff = Rat::one();
    mac.push(coeff.clone());
    for k in 1..PREC {
        let k_i = i64::try_from(k).ok()?;
        let num = alpha.checked_sub(&Rat::from_i64(k_i - 1)).ok()?;
        coeff = coeff
            .checked_mul(&num)
            .ok()?
            .checked_div(&Rat::from_i64(k_i))
            .ok()?;
        mac.push(coeff.clone());
    }
    u.compose_maclaurin(&mac)
}

fn exp_mac() -> Option<Vec<Rat>> {
    let mut out = Vec::with_capacity(PREC);
    let mut fact = Int::one();
    out.push(Rat::one());
    for k in 1..PREC {
        fact = fact
            .checked_mul(&Int::from_i64(i64::try_from(k).ok()?))
            .ok()?;
        out.push(Rat::new(Int::one(), fact.clone()).ok()?);
    }
    Some(out)
}

fn sin_mac() -> Option<Vec<Rat>> {
    let exp = exp_mac()?;
    Some(
        exp.into_iter()
            .enumerate()
            .map(|(k, c)| {
                if k % 2 == 0 {
                    Rat::zero()
                } else if (k / 2) % 2 == 1 {
                    c.neg_val()
                } else {
                    c
                }
            })
            .collect(),
    )
}

fn cos_mac() -> Option<Vec<Rat>> {
    let exp = exp_mac()?;
    Some(
        exp.into_iter()
            .enumerate()
            .map(|(k, c)| {
                if k % 2 == 1 {
                    Rat::zero()
                } else if (k / 2) % 2 == 1 {
                    c.neg_val()
                } else {
                    c
                }
            })
            .collect(),
    )
}

fn sinh_mac() -> Option<Vec<Rat>> {
    let exp = exp_mac()?;
    Some(
        exp.into_iter()
            .enumerate()
            .map(|(k, c)| if k % 2 == 0 { Rat::zero() } else { c })
            .collect(),
    )
}

fn cosh_mac() -> Option<Vec<Rat>> {
    let exp = exp_mac()?;
    Some(
        exp.into_iter()
            .enumerate()
            .map(|(k, c)| if k % 2 == 1 { Rat::zero() } else { c })
            .collect(),
    )
}

fn atan_mac() -> Option<Vec<Rat>> {
    let mut out = vec![Rat::zero(); PREC];
    for (k, slot) in out.iter_mut().enumerate() {
        if k % 2 == 1 {
            let sign = if (k / 2) % 2 == 1 { -1i64 } else { 1i64 };
            *slot = Rat::new(Int::from_i64(sign), Int::from_i64(i64::try_from(k).ok()?)).ok()?;
        }
    }
    Some(out)
}

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}
