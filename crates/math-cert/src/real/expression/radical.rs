//! Recover signs and partial domains in a tower of real square roots.
use super::super::arithmetic::reduce;
use super::tower::{self, DEPTH, Element, HEIGHT, Level, product, signs, sum};
use super::{CertError, Form, Meter, Op, Q, Result, Scalar, SignDomain, Value};

#[derive(Debug, PartialEq, Eq)]
pub(in crate::real) struct Radical {
    pub(super) levels: Vec<Level>,
    pub(super) p: Element,
    pub(super) q: Element,
    // Sign of the denominator, or zero when any source operand is undefined.
    pub(super) scale: Vec<i8>,
}

impl Radical {
    pub(super) fn from_scalar(
        x: &Scalar,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let source = line.signs(&x.q, m)?;
        let (p, q) = if x.q.is_empty() {
            (vec![], vec![Q::one()])
        } else if x.q == [Q::one()] {
            (x.numerator_copy(m)?, vec![Q::one()])
        } else {
            super::super::arithmetic::reduce(&x.p, &x.q, m)?
        };
        let mut scale = line.signs(&q, m)?;
        for ((s, original), &valid) in scale.iter_mut().zip(source).zip(&x.valid) {
            if !valid || original == 0 {
                *s = 0;
            }
        }
        let mut out = Self {
            p: if p.is_empty() { vec![] } else { vec![p] },
            q: vec![q],
            scale,
            levels: vec![],
        };
        if x.form == Form::PLAIN {
            return Ok(out);
        }
        let sign = match (x.form.below, x.form.above) {
            (Some(l), Some(r)) if l == r => {
                out.attach(true, line, m)?;
                l
            }
            (Some(l), None) => {
                out.negate(m)?;
                l
            }
            (None, Some(r)) => r,
            (None, None) => 1,
            _ => return Err(CertError::UnsupportedOperator),
        };
        out.raise(i64::from(x.form.num), x.form.den, line, m)?;
        if sign < 0 {
            out.negate(m)?;
        }
        Ok(out)
    }

    pub(super) fn subst_affine(
        &mut self,
        p: i64,
        k: i64,
        q: u32,
        m: &mut Meter<'_>,
    ) -> Result<bool> {
        if !tower::subst_affine(&mut self.p, p, k, q, m)?
            || !tower::subst_affine(&mut self.q, p, k, q, m)?
        {
            return Ok(false);
        }
        for l in &mut self.levels {
            if !tower::subst_affine(&mut l.square, p, k, q, m)?
                || !tower::subst_affine(&mut l.scale, p, k, q, m)?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn mask_all(&mut self, mask: &[bool]) {
        for (s, &ok) in self.scale.iter_mut().zip(mask) {
            *s *= i8::from(ok);
        }
        for level in &mut self.levels {
            for (b, &ok) in level.branch.iter_mut().zip(mask) {
                *b *= i8::from(ok);
            }
        }
    }

    pub(super) fn constant_rational(&self, m: &mut Meter<'_>) -> Result<Option<Q>> {
        if self.p.is_empty() {
            return Ok(Some(Q::zero()));
        }
        if self.p.len() == 1 && self.q.len() == 1 && !self.q[0].is_empty() {
            if self.p[0].is_empty() {
                return Ok(Some(Q::zero()));
            }
            let (rp, rq) = reduce(&self.p[0], &self.q[0], m)?;
            if rp.len() <= 1 && rq.len() == 1 {
                let num = rp.first().cloned().unwrap_or_else(Q::zero);
                return Ok(Some(num.checked_div(&rq[0], m.bits())?));
            }
        }
        Ok(None)
    }

    pub(super) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        let count = self.levels.len();
        m.pay(count + 1, 128 + count * size_of::<Level>())?;
        let mut levels = Vec::with_capacity(count);
        for l in &self.levels {
            m.pay(l.branch.len(), l.branch.len())?;
            levels.push(Level {
                square: tower::copy(&l.square, m)?,
                scale: tower::copy(&l.scale, m)?,
                branch: l.branch.clone(),
                zero_possible: l.zero_possible,
            });
        }
        m.pay(self.scale.len(), self.scale.len())?;
        Ok(Self {
            levels,
            p: tower::copy(&self.p, m)?,
            q: tower::copy(&self.q, m)?,
            scale: self.scale.clone(),
        })
    }

    fn bind(&mut self, level: Level, m: &mut Meter<'_>) -> Result<usize> {
        let k = self.levels.len();
        m.pay((k + 1) * (level.square.len() + level.scale.len()), 0)?;
        if let Some(i) = self.levels.iter().position(|v| {
            v.square == level.square
                && v.scale == level.scale
                && v.zero_possible == level.zero_possible
        }) {
            return Ok(i);
        }
        if k >= HEIGHT {
            return Err(DEPTH);
        }
        m.pay(1, 2 * size_of::<Level>())?;
        self.levels.push(level);
        Ok(k)
    }

    pub(super) fn negate(&mut self, m: &mut Meter<'_>) -> Result<()> {
        self.p = sum(&[], &self.p, true, m)?;
        Ok(())
    }

    /// The numerator of a principal root of P/Q has the denominator's
    /// sign when P/Q is positive. Retain the zero branch separately.
    pub(super) fn attach(
        &mut self,
        abs: bool,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        self.attach_with_mode(abs, false, line, m)
    }

    pub(super) fn attach_with_mode(
        &mut self,
        abs: bool,
        relaxed_abs: bool,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        let (branch, zero_possible) = match signs(&self.p, &self.levels, line, m) {
            Ok(mut branch) => {
                for (s, d) in branch.iter_mut().zip(&mut self.scale) {
                    if !abs && *s * *d < 0 {
                        *d = 0;
                    }
                    if *s != 0 {
                        *s = *d;
                    }
                }
                (branch, false)
            }
            Err(
                CertError::UnsupportedOperator
                | CertError::CompletenessUnproved
                | CertError::TranscendentalSignUnproved,
            ) if abs && relaxed_abs => (self.scale.clone(), true),
            Err(e) => return Err(e),
        };
        let square = product(
            &self.p,
            if abs { &self.p } else { &self.q },
            &self.levels,
            m,
        )?;
        let scale = tower::copy(&self.q, m)?;
        let index = self.bind(
            Level {
                square,
                scale,
                branch,
                zero_possible,
            },
            m,
        )?;
        self.p = tower::generator(index, m)?;
        Ok(())
    }

    fn reciprocal(&mut self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<()> {
        for (d, s) in self
            .scale
            .iter_mut()
            .zip(signs(&self.p, &self.levels, line, m)?)
        {
            if *d != 0 {
                *d = s;
            }
        }
        std::mem::swap(&mut self.p, &mut self.q);
        Ok(())
    }

    pub(super) fn raise(
        &mut self,
        p: i64,
        q: u32,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        if !q.is_power_of_two() {
            return Err(CertError::UnsupportedOperator);
        }
        if p <= 0 {
            self.reciprocal(line, m)?;
        }
        for _ in 0..q.trailing_zeros() {
            self.attach(false, line, m)?;
        }
        let n = u32::try_from(p.unsigned_abs()).map_err(|_| DEPTH)?;
        if n != 1 {
            self.p = tower::power(std::mem::take(&mut self.p), n, &self.levels, m)?;
            self.q = tower::power(std::mem::take(&mut self.q), n, &self.levels, m)?;
            if n.is_multiple_of(2) {
                self.scale.iter_mut().for_each(|s| *s = s.abs());
            }
        }
        Ok(())
    }

    /// Shared squares alone do not ensure the same sign. The defining
    /// denominator must agree as well.
    pub(super) fn binary(
        &mut self,
        op: Op,
        mut r: Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        if op == Op::Divide {
            r.reciprocal(line, m)?;
        }
        let mut indices = [0; HEIGHT];
        let count = r.levels.len();
        for (i, level) in r.levels.into_iter().enumerate() {
            let square = tower::rename(level.square, &indices[..i], m)?;
            let scale = tower::rename(level.scale, &indices[..i], m)?;
            indices[i] = self.bind(
                Level {
                    square,
                    scale,
                    branch: level.branch,
                    zero_possible: level.zero_possible,
                },
                m,
            )?;
            if indices[..i].contains(&indices[i]) {
                return Err(CertError::NonCanonicalWitness);
            }
        }
        r.p = tower::rename(r.p, &indices[..count], m)?;
        r.q = tower::rename(r.q, &indices[..count], m)?;
        let levels = &self.levels;
        self.p = match op {
            Op::Add | Op::Subtract => {
                let a = product(&self.p, &r.q, levels, m)?;
                let b = product(&self.q, &r.p, levels, m)?;
                sum(&a, &b, op == Op::Subtract, m)?
            }
            Op::Multiply | Op::Divide => product(&self.p, &r.p, levels, m)?,
            _ => return Err(CertError::UnsupportedOperator),
        };
        self.q = product(&self.q, &r.q, levels, m)?;
        for (d, t) in self.scale.iter_mut().zip(r.scale) {
            *d *= t;
        }
        Ok(())
    }

    pub(super) fn signed(&self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Vec<i8>> {
        let mut out = signs(&self.p, &self.levels, line, m)?;
        for (s, d) in out.iter_mut().zip(&self.scale) {
            *s *= d;
        }
        Ok(out)
    }

    pub(super) fn from_base_root(
        base_num: &[Q],
        base_den: &[Q],
        valid: Vec<bool>,
        k: u32,
        mode: i8,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let mut scale = line.signs(base_den, m)?;
        for (s, &ok) in scale.iter_mut().zip(&valid) {
            *s *= i8::from(ok);
        }
        let mut out = Self {
            p: if base_num.is_empty() {
                vec![]
            } else {
                vec![base_num.to_vec()]
            },
            q: vec![base_den.to_vec()],
            scale,
            levels: vec![],
        };
        if mode == 0 {
            out.attach(true, line, m)?;
        } else if mode < 0 {
            out.negate(m)?;
        }
        out.raise(1, k, line, m)?;
        Ok(out)
    }

    pub(super) fn eval_rational(
        &self,
        num: &[Q],
        den: &[Q],
        guards: &[super::P],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let base_mask: Vec<i8> = self.scale.iter().map(|&s| i8::from(s != 0)).collect();
        let eval_poly = |poly: &[Q], m: &mut Meter<'_>| -> Result<Self> {
            let mut acc = Self {
                p: vec![],
                q: vec![vec![Q::one()]],
                scale: base_mask.clone(),
                levels: vec![],
            };
            for coeff in poly.iter().rev() {
                acc.binary(Op::Multiply, self.duplicate(m)?, line, m)?;
                if !coeff.is_zero() {
                    let term = Self {
                        p: vec![vec![coeff.clone()]],
                        q: vec![vec![Q::one()]],
                        scale: vec![1; line.len()],
                        levels: vec![],
                    };
                    acc.binary(Op::Add, term, line, m)?;
                }
            }
            Ok(acc)
        };
        let mut guard_ok = vec![true; line.len()];
        for g in guards {
            let gv = eval_poly(g, m)?;
            let gs = gv.signed(line, m)?;
            for (ok, (&s, &sc)) in guard_ok.iter_mut().zip(gs.iter().zip(&gv.scale)) {
                *ok &= sc != 0 && s != 0;
            }
        }
        let mut n = eval_poly(num, m)?;
        let d = eval_poly(den, m)?;
        n.binary(Op::Divide, d, line, m)?;
        n.mask_all(&guard_ok);
        Ok(n)
    }
}

impl Value {
    pub(super) fn extended(&self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Radical> {
        match self {
            Value::Scalar(s) => Radical::from_scalar(s, line, m),
            Value::SameBase(x) => x.to_radical(line, m),
            Value::Radical(x) => x.duplicate(m),
            _ => Err(CertError::UnsupportedOperator),
        }
    }

    fn arithmetic_power(
        x: &Self,
        p: i64,
        q: u32,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        if let Value::Scalar(s) = x {
            return Ok(Value::Scalar(s.power(p, q, line, m)?));
        }
        if let Value::SameBase(sb) = x
            && let Some(out) = sb.duplicate(m)?.power(p, q, m)?
        {
            return Ok(Value::SameBase(Box::new(out)));
        }
        let mut a = x.extended(line, m)?;
        a.raise(p, q, line, m)?;
        Ok(Value::Radical(Box::new(a)))
    }

    pub(super) fn arithmetic(
        op: Op,
        args: &[&Self],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        use Value::{Radical as R, SameBase as SB, Scalar as S};
        if let Some(v) = super::exp::alg::try_arithmetic(op, args, line, m)? {
            return Ok(v);
        }
        let mut a = match (op, args) {
            (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [S(x), S(y)])
                if x.form == Form::PLAIN && y.form == Form::PLAIN =>
            {
                return Ok(S(x.binary(op, y, line, m)?));
            }
            (Op::Negate | Op::Abs, [S(x)]) => return Ok(S(x.unary(op, m)?)),
            (Op::Negate, [SB(x)]) => return Ok(SB(Box::new(x.duplicate(m)?.negate()))),
            (Op::Abs, [SB(x)]) => {
                if let Some(out) = x.duplicate(m)?.abs(m)? {
                    return Ok(SB(Box::new(out)));
                }
                x.to_radical(line, m)?
            }
            (Op::Sqrt, [S(x)]) => return Ok(S(x.power(1, 2, line, m)?)),
            (Op::Sqrt, [SB(x)]) => {
                if let Some(out) = x.duplicate(m)?.power(1, 2, m)? {
                    return Ok(SB(Box::new(out)));
                }
                x.to_radical(line, m)?
            }
            (Op::Root, [S(n), x]) => {
                let (p, q) = n.constant(m)?.exponent()?;
                if q != 1 || p <= 0 {
                    return Err(CertError::UnsupportedOperator);
                }
                let index = u32::try_from(p).map_err(|_| DEPTH)?;
                return Self::arithmetic_power(x, 1, index, line, m);
            }
            (Op::Power, [x, S(n)]) => {
                let (p, q) = n.constant(m)?.exponent()?;
                return Self::arithmetic_power(x, p, q, line, m);
            }
            (Op::Negate | Op::Abs | Op::Sqrt, [R(x)]) => x.duplicate(m)?,
            (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [x, y]) => {
                if let Some(out) = super::same_base::try_binary(op, x, y, line, m)? {
                    return Ok(SB(Box::new(out)));
                }
                if let Some(out) = super::exp::alg::try_opaque_binary(op, x, y, line, m)? {
                    return Ok(out);
                }
                let mut a = x.extended(line, m)?;
                a.binary(op, y.extended(line, m)?, line, m)?;
                a
            }
            _ => return Err(CertError::UnsupportedOperator),
        };
        match op {
            Op::Negate => a.negate(m)?,
            Op::Abs | Op::Sqrt => a.attach(op == Op::Abs, line, m)?,
            _ => {}
        }
        Ok(R(Box::new(a)))
    }
}
