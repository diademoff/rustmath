//! Exact rational formal Laurent series evaluator for the limit engine.
//!
//! Handles poles (`cot`, `sec`, `csc`, `1/x^k`), finite `1^inf` indeterminate
//! powers `f(x)^g(x)` via `exp(g * ln(f))`, and `x -> +-inf` via `x = +-1/t`.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, LimitDir, MathConst, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::{Int, Rat};

use super::limits_helpers::{LimitValue, rat_expr};

const PREC: usize = 10;
const MAX_DEPTH: usize = 32;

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

    fn add(&self, other: &Self) -> Option<Self> {
        if self.exact_zero {
            return Some(other.clone());
        }
        if other.exact_zero {
            return Some(self.clone());
        }
        let shift = self.shift.min(other.shift);
        let end = self
            .shift
            .checked_add(i32::try_from(self.coeffs.len()).ok()?)?
            .min(
                other
                    .shift
                    .checked_add(i32::try_from(other.coeffs.len()).ok()?)?,
            );
        let len = usize::try_from(end.checked_sub(shift)?).ok()?.min(PREC);
        if len == 0 {
            return None;
        }
        let mut coeffs = vec![Rat::zero(); len];
        for (i, slot) in coeffs.iter_mut().enumerate() {
            let exp = shift.checked_add(i32::try_from(i).ok()?)?;
            *slot = self.coeff_at(exp).checked_add(&other.coeff_at(exp)).ok()?;
        }
        Self {
            shift,
            coeffs,
            exact_zero: false,
        }
        .normalize()
    }

    fn scale(&self, factor: &Rat) -> Option<Self> {
        if self.exact_zero || factor.is_zero() {
            return Some(Self::zero());
        }
        let coeffs = self
            .coeffs
            .iter()
            .map(|c| c.checked_mul(factor).ok())
            .collect::<Option<_>>()?;
        Some(Self {
            shift: self.shift,
            coeffs,
            exact_zero: false,
        })
    }

    fn mul(&self, other: &Self) -> Option<Self> {
        if self.exact_zero || other.exact_zero {
            return Some(Self::zero());
        }
        let len = self.coeffs.len().min(other.coeffs.len()).min(PREC);
        let mut coeffs = vec![Rat::zero(); len];
        for (i, a) in self
            .coeffs
            .iter()
            .take(len)
            .enumerate()
            .filter(|(_, a)| !a.is_zero())
        {
            for (j, b) in other
                .coeffs
                .iter()
                .take(len - i)
                .enumerate()
                .filter(|(_, b)| !b.is_zero())
            {
                let prod = a.checked_mul(b).ok()?;
                coeffs[i + j] = coeffs[i + j].checked_add(&prod).ok()?;
            }
        }
        Self {
            shift: self.shift.checked_add(other.shift)?,
            coeffs,
            exact_zero: false,
        }
        .normalize()
    }

    fn inv(&self) -> Option<Self> {
        if self.exact_zero || self.coeffs.is_empty() {
            return None;
        }
        let len = self.coeffs.len();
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
        Some(Self {
            shift: self.shift.checked_neg()?,
            coeffs: out,
            exact_zero: false,
        })
    }

    fn pow_int(&self, exp: i64) -> Option<Self> {
        if exp == 0 {
            return Some(Self::constant(Rat::one()));
        }
        if exp.unsigned_abs() > 16 {
            return None;
        }
        let (mut base, mut power) = if exp < 0 {
            (self.inv()?, exp.unsigned_abs())
        } else {
            (self.clone(), exp.unsigned_abs())
        };
        let mut res = Self::constant(Rat::one());
        while power > 0 {
            if power & 1 == 1 {
                res = res.mul(&base)?;
            }
            power >>= 1;
            if power > 0 {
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

/// Evaluates a finite or infinite limit via exact formal Laurent series.
pub(crate) fn laurent_limit(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Option<LimitValue> {
    let x_series = x_at_point(point)?;
    let finite_point = !point.is_pos_infinity() && !point.is_neg_infinity();
    if finite_point
        && let Expr::Pow(base, exp) = body
        && let Some(val) = exp_indeterminate(base, exp, var, &x_series)
    {
        return Some(val);
    }
    let series = eval_laurent(body, var, &x_series, 0)?;
    if series.exact_zero || series.shift > 0 {
        return Some(LimitValue::Finite(Expr::int(0)));
    }
    if series.shift == 0 {
        return Some(LimitValue::Finite(rat_expr(&series.coeffs[0])));
    }
    if !finite_point {
        return None;
    }
    let positive = !series.coeffs[0].is_negative();
    let odd = series.shift.unsigned_abs() % 2 == 1;
    let inf = |pos| {
        if pos {
            LimitValue::PosInfinity
        } else {
            LimitValue::NegInfinity
        }
    };
    Some(match dir {
        LimitDir::Right => inf(positive),
        LimitDir::Left => inf(positive != odd),
        LimitDir::Both if odd => LimitValue::DoesNotExist,
        LimitDir::Both => inf(positive),
    })
}

/// True when `base(var) -> 1` as `var -> point` at a finite rational point.
pub(crate) fn base_tends_to_one_finite(base: &Expr, var: &SymbolId, point: &Expr) -> bool {
    if point.is_pos_infinity() || point.is_neg_infinity() {
        return false;
    }
    let Some(x_series) = x_at_point(point) else {
        return false;
    };
    let Some(f) = eval_laurent(base, var, &x_series, 0) else {
        return false;
    };
    !f.exact_zero && f.shift == 0 && f.coeffs.first() == Some(&Rat::one())
}

fn x_at_point(point: &Expr) -> Option<Laurent> {
    if point.is_pos_infinity() {
        return Laurent::var_t().inv();
    }
    if point.is_neg_infinity() {
        return Laurent::var_t().inv()?.scale(&Rat::from_i64(-1));
    }
    let a = const_rat(point)?;
    Laurent::constant(a).add(&Laurent::var_t())
}

fn const_rat(expr: &Expr) -> Option<Rat> {
    as_rat(expr).or_else(|| canon(expr).ok().and_then(|e| as_rat(&e)))
}

fn exp_indeterminate(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    x_series: &Laurent,
) -> Option<LimitValue> {
    let f = eval_laurent(base, var, x_series, 0)?;
    if f.exact_zero || f.shift != 0 || f.coeffs.first() != Some(&Rat::one()) {
        return None;
    }
    let u = f.add(&Laurent::constant(Rat::from_i64(-1)))?;
    let ln_f = ln_one_plus(&u)?;
    let g = eval_laurent(exp, var, x_series, 0)?;
    let prod = g.mul(&ln_f)?;
    if prod.exact_zero || prod.shift > 0 {
        return Some(LimitValue::Finite(Expr::int(1)));
    }
    if prod.shift != 0 {
        return None;
    }
    let val = canon(&Expr::pow(
        Expr::Const(MathConst::E),
        rat_expr(&prod.coeffs[0]),
    ))
    .ok()?;
    Some(LimitValue::Finite(val))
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
        Expr::Add(items) => items.iter().try_fold(Laurent::zero(), |a, i| {
            a.add(&eval_laurent(i, var, x_series, next)?)
        }),
        Expr::Mul(items) => items
            .iter()
            .try_fold(Laurent::constant(Rat::one()), |a, i| {
                a.mul(&eval_laurent(i, var, x_series, next)?)
            }),
        Expr::Pow(base, exp) => eval_pow_laurent(base, exp, var, x_series, next),
        Expr::Func(kind, args) if args.len() == 1 => {
            eval_func_laurent(*kind, &eval_laurent(&args[0], var, x_series, next)?)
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
    let r = const_rat(exp)?;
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
        FuncKind::Sin => arg.compose_maclaurin(&parity_mac(true, true)?),
        FuncKind::Cos => arg.compose_maclaurin(&parity_mac(false, true)?),
        FuncKind::Tan => arg
            .compose_maclaurin(&parity_mac(true, true)?)?
            .mul(&arg.compose_maclaurin(&parity_mac(false, true)?)?.inv()?),
        FuncKind::Cot => arg
            .compose_maclaurin(&parity_mac(false, true)?)?
            .mul(&arg.compose_maclaurin(&parity_mac(true, true)?)?.inv()?),
        FuncKind::Sec => arg.compose_maclaurin(&parity_mac(false, true)?)?.inv(),
        FuncKind::Csc => arg.compose_maclaurin(&parity_mac(true, true)?)?.inv(),
        FuncKind::Sinh => arg.compose_maclaurin(&parity_mac(true, false)?),
        FuncKind::Cosh => arg.compose_maclaurin(&parity_mac(false, false)?),
        FuncKind::Tanh => arg
            .compose_maclaurin(&parity_mac(true, false)?)?
            .mul(&arg.compose_maclaurin(&parity_mac(false, false)?)?.inv()?),
        FuncKind::Atan => arg.compose_maclaurin(&atan_mac()?),
        FuncKind::Ln => {
            if arg.exact_zero || arg.shift != 0 || arg.coeffs.first() != Some(&Rat::one()) {
                return None;
            }
            ln_one_plus(&arg.add(&Laurent::constant(Rat::from_i64(-1)))?)
        }
        FuncKind::Sqrt => sqrt_laurent(arg),
        _ => None,
    }
}

fn sqrt_laurent(arg: &Laurent) -> Option<Laurent> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    if arg.exact_zero || arg.shift != 0 {
        return None;
    }
    let c0 = arg.coeffs[0].clone();
    let root = c0.checked_exact_sqrt().ok()??;
    let scaled = arg.scale(&c0.checked_recip().ok()?)?;
    let u = scaled.add(&Laurent::constant(Rat::from_i64(-1)))?;
    binomial_series(&half, &u)?.scale(&root)
}

fn ln_one_plus(u: &Laurent) -> Option<Laurent> {
    let mut mac = Vec::with_capacity(PREC);
    mac.push(Rat::zero());
    for k in 1..PREC {
        let sign = if k % 2 == 1 { 1i64 } else { -1i64 };
        mac.push(Rat::new(Int::from_i64(sign), Int::from_i64(i64::try_from(k).ok()?)).ok()?);
    }
    u.compose_maclaurin(&mac)
}

fn binomial_series(r: &Rat, u: &Laurent) -> Option<Laurent> {
    let mut mac = Vec::with_capacity(PREC);
    let mut coeff = Rat::one();
    mac.push(coeff.clone());
    for k in 1..PREC {
        let k_i = i64::try_from(k).ok()?;
        let num = r.checked_sub(&Rat::from_i64(k_i - 1)).ok()?;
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

fn parity_mac(odd: bool, alternating: bool) -> Option<Vec<Rat>> {
    Some(
        exp_mac()?
            .into_iter()
            .enumerate()
            .map(|(k, c)| {
                if (k % 2 == 1) != odd {
                    Rat::zero()
                } else if alternating && (k / 2) % 2 == 1 {
                    c.neg_val()
                } else {
                    c
                }
            })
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
