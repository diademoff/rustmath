//! Independent evaluation of the submitted program. Numerators stay
//! unreduced. Definedness travels alongside them even for zero powers.

mod domain;
mod exp;
pub(super) use exp::Candidate;
mod fraction;
mod levels;
mod logarithm;
pub(super) use levels::coordinates;
mod radical;
mod same_base;
pub(super) use same_base::Images;
mod scalar;
mod tower;
mod trans_rad;
mod trans_rad_ops;

use super::{
    Meter, Op, Program, Result, State, Term,
    arithmetic::{P, constant, decimal},
    basis::SignDomain,
    section::Axis,
};
use crate::{CertError, ExactRat as Q};
use State::{False, True, Undefined};

mod power;
use power::Form;

#[derive(Clone, Debug)]
pub(super) struct Scalar {
    p: P,
    q: P,
    valid: Vec<bool>,
    form: Form,
}

impl Scalar {
    pub(super) fn require_defined(
        &self,
        valid: &mut [bool],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        self.plain()?;
        m.pay(valid.len(), 0)?;
        for (ok, v) in valid.iter_mut().zip(&self.valid) {
            *ok &= *v;
        }
        restrict(valid, &line.signs(&self.q, m)?);
        Ok(())
    }

    pub(super) fn into_polynomial(self, m: &mut Meter<'_>) -> Result<P> {
        self.plain()?;
        m.pay(self.valid.len(), 0)?;
        if self.q.len() != 1 || self.valid.iter().any(|v| !*v) {
            return Err(CertError::UnsupportedOperator);
        }
        if self.q[0] == Q::one() {
            Ok(self.p)
        } else {
            Ok(m.divide(&self.p, &self.q)?.0)
        }
    }

    pub(super) fn parts(&self) -> (&P, &P) {
        (&self.p, &self.q)
    }
}

fn restrict(valid: &mut [bool], signs: &[i8]) {
    for (v, s) in valid.iter_mut().zip(signs) {
        *v &= *s != 0;
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct OrderingCell {
    pub left: bool,
    pub right: bool,
    pub difference: i8,
}

impl OrderingCell {
    fn test(self, op: Op) -> Result<State> {
        if !self.left || !self.right {
            return Ok(Undefined);
        }
        let yes = match op {
            Op::Equal => self.difference == 0,
            Op::NotEqual => self.difference != 0,
            Op::Less => self.difference < 0,
            Op::LessEqual => self.difference <= 0,
            Op::Greater => self.difference > 0,
            Op::GreaterEqual => self.difference >= 0,
            _ => return Err(CertError::UnsupportedOperator),
        };
        Ok(if yes { True } else { False })
    }
}

#[derive(Debug)]
pub(super) enum Value {
    Scalar(Scalar),
    SameBase(Box<same_base::SameBase>),
    Radical(Box<radical::Radical>),
    Exp(Box<exp::Exp>),
    SurdExp(Box<exp::SurdExp>),
    VarExp(Box<exp::VarExp>),
    Factored(Box<exp::Factored>),
    LinCombo(Box<exp::LinCombo>),
    TransRad(Box<trans_rad::TransRad>),
    Log(Box<logarithm::Log>),
    Predicate(Vec<State>),
    Reals,
}

fn not(v: State) -> State {
    match v {
        True => False,
        False => True,
        _ => Undefined,
    }
}
fn and(l: State, r: State) -> State {
    match (l, r) {
        (False, _) | (_, False) => False,
        (True, True) => True,
        _ => Undefined,
    }
}
fn logic(op: Op, l: State, r: State) -> State {
    match op {
        Op::And => and(l, r),
        Op::Or => not(and(not(l), not(r))),
        Op::Implies => not(and(l, not(r))),
        Op::Equivalent if l == Undefined || r == Undefined => Undefined,
        Op::Equivalent => {
            if l == r {
                True
            } else {
                False
            }
        }
        _ => Undefined,
    }
}

use domain::{element_reals, require};

fn apply(op: Op, args: &[&Value], line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Value> {
    use Value::{Predicate as B, Reals};
    let result = match (op, args) {
        (Op::Ln, [x]) => logarithm::Log::read(x, None, line, m)?,
        (Op::Log, [b, x]) => logarithm::Log::read(x, Some(b), line, m)?,
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [a, d])
            if matches!(a, Value::TransRad(_)) || matches!(d, Value::TransRad(_)) =>
        {
            trans_rad::TransRad::combine(op, a, d, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [a, d])
            if matches!(a, Value::LinCombo(_)) || matches!(d, Value::LinCombo(_)) =>
        {
            exp::LinCombo::combine(op, a, d, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [a, d])
            if matches!(a, Value::VarExp(_)) || matches!(d, Value::VarExp(_)) =>
        {
            exp::VarExp::combine(op, a, d, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [a, d])
            if matches!(a, Value::Log(_)) || matches!(d, Value::Log(_)) =>
        {
            logarithm::Log::binary(op, a, Some(d), line, m)?
        }
        (Op::Negate, [a @ Value::Log(_)]) => logarithm::Log::binary(op, a, None, line, m)?,
        (Op::Element, [x, Reals]) => element_reals(x, line, m)?,
        (Op::Require, [value, rest @ ..]) if !rest.is_empty() => require(value, rest, line, m)?,
        (
            Op::Equal | Op::NotEqual | Op::Less | Op::LessEqual | Op::Greater | Op::GreaterEqual,
            [x, y],
        ) => B(x
            .compare(y, line, m)?
            .into_iter()
            .map(|value| value.test(op))
            .collect::<Result<_>>()?),
        (Op::Not, [B(v)]) => B(v.iter().copied().map(not).collect()),
        (Op::And | Op::Or | Op::Implies | Op::Equivalent, [B(a), B(d)]) => {
            B(a.iter().zip(d).map(|(x, y)| logic(op, *x, *y)).collect())
        }
        (Op::System, rows) if !rows.is_empty() => {
            let mut cells = vec![True; line.len()];
            for row in rows {
                let B(t) = row else {
                    return Err(CertError::UnsupportedOperator);
                };
                m.pay(t.len(), 0)?;
                for (s, r) in cells.iter_mut().zip(t) {
                    *s = and(*s, *r);
                }
            }
            B(cells)
        }
        _ => return Value::arithmetic(op, args, line, m),
    };
    Ok(result)
}

pub(super) fn read(
    program: &Program,
    var: &Axis<'_>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
    differentiate: bool,
) -> Result<Value> {
    let root = evaluate(program, var, line, m, differentiate)?;
    finish_program(root, differentiate, m)
}

/// A rational function with its original definedness, before reduction.
/// A radical at an intermediate node would require more domain reasoning.
pub(super) fn rational_parts(
    program: &Program,
    var: &Axis<'_>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<(P, P, Vec<bool>)> {
    let Value::Scalar(s) = evaluate(program, var, line, m, true)? else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    s.plain()?;
    Ok((s.p, s.q, s.valid))
}

fn evaluate(
    program: &Program,
    var: &Axis<'_>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
    open_domain: bool,
) -> Result<Value> {
    program.evaluate(m, |t, operands, m| {
        node(t, operands, var, line, m, open_domain)
    })
}

/// All real programs use the same domain and operation rules, including
/// the right sides of a triangular system evaluated in dependency order.
pub(super) fn node(
    t: &Term,
    operands: &[&Value],
    var: &Axis<'_>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
    open_domain: bool,
) -> Result<Value> {
    m.pay(line.len(), line.len().saturating_mul(2))?;
    let v = match t {
        Term::Variable { name } => Value::Scalar(var.coordinate(name, line, m)?),
        Term::Reals => Value::Reals,
        Term::Number { decimal: text } => {
            Value::Scalar(Scalar::new(constant(decimal(text, m)?), line))
        }
        Term::Apply { op, .. } => apply(*op, operands, line, m)?,
    };
    // A squared radical could otherwise masquerade as an ordinary
    // quotient with a closed endpoint. This rule assumes an open domain.
    if open_domain
        && (matches!(
            &v,
            Value::Radical(_)
                | Value::SameBase(_)
                | Value::Exp(_)
                | Value::SurdExp(_)
                | Value::VarExp(_)
                | Value::Factored(_)
                | Value::LinCombo(_)
                | Value::TransRad(_)
                | Value::Log(_)
        ) || matches!(&v,Value::Scalar(s) if s.form.partial()))
    {
        return Err(CertError::UnsupportedOperator);
    }
    Ok(v)
}

fn finish_program(root: Value, differentiate: bool, m: &mut Meter<'_>) -> Result<Value> {
    if !differentiate {
        return Ok(root);
    }
    let Value::Scalar(x) = root else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    Ok(Value::Scalar(x.derivative(m)?))
}

impl Value {
    // A simplified difference supplies only signs. Each original operand
    // supplies its own domain, including holes lost during cancellation.
    fn compare_difference(
        &self,
        r: &Value,
        signs: &[Option<i8>],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let lhs = exp::alg::value_defined(self, line, m)?;
        let rhs = exp::alg::value_defined(r, line, m)?;
        if [lhs.len(), rhs.len(), signs.len()]
            .iter()
            .any(|&n| n != line.len())
        {
            return Err(CertError::CompletenessUnproved);
        }
        m.pay(line.len(), line.len().saturating_mul(8))?;
        lhs.into_iter()
            .zip(rhs)
            .zip(signs)
            .map(|((left, right), sign)| {
                let difference = if left && right {
                    sign.ok_or(CertError::CompletenessUnproved)?
                } else {
                    0
                };
                Ok(OrderingCell {
                    left,
                    right,
                    difference,
                })
            })
            .collect()
    }

    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        match self {
            Value::Scalar(s) => s.signs(line, m),
            Value::SameBase(x) => x.signs(line, m),
            Value::Exp(x) => x.signs(line, m),
            Value::SurdExp(x) => x.signs(line, m),
            Value::VarExp(x) => x.signs(m),
            Value::Factored(x) => x.signs(line, m),
            Value::LinCombo(x) => x.signs(line, m),
            Value::TransRad(x) => x.signs(line, m),
            Value::Log(x) => x.signs(line, m),
            Value::Radical(x) => Ok(x
                .signed(line, m)?
                .into_iter()
                .zip(&x.scale)
                .map(|(s, &d)| (d != 0).then_some(s))
                .collect()),
            _ => Err(CertError::ProblemConclusionMismatch),
        }
    }

    fn compare_algebraic(
        &self,
        r: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let plain_const = |v: &Value| matches!(v, Value::Scalar(s) if s.form == Form::PLAIN && s.p.len() <= 1 && s.q.len() == 1);
        let can_lin = !plain_const(self)
            && !plain_const(r)
            && (exp::alg::is_opaque_algebraic(self) || exp::alg::is_opaque_algebraic(r));
        if let (Value::Scalar(a), Value::Scalar(b)) = (self, r) {
            return match a.compare(b, line, m) {
                Ok(cells) => Ok(cells),
                Err(CertError::UnsupportedOperator) if can_lin => {
                    exp::LinCombo::compare_values(self, r, line, m)
                }
                Err(e) => Err(e),
            };
        }
        if (matches!(self, Value::SameBase(_)) || matches!(r, Value::SameBase(_)))
            && let Some(cells) = same_base::SameBase::compare_values(self, r, line, m)?
        {
            return Ok(cells);
        }
        if can_lin {
            return exp::LinCombo::compare_values(self, r, line, m);
        }
        let (mut a, b) = (self.extended(line, m)?, r.extended(line, m)?);
        m.pay(line.len(), line.len().saturating_mul(16))?;
        let mut out: Vec<_> = a
            .scale
            .iter()
            .zip(&b.scale)
            .map(|(&l, &r)| OrderingCell {
                left: l != 0,
                right: r != 0,
                difference: 0,
            })
            .collect();
        if out.iter().any(|c| c.left && c.right) {
            a.binary(Op::Subtract, b, line, m)?;
            for (cell, diff) in out.iter_mut().zip(a.signed(line, m)?) {
                cell.difference = diff;
            }
        }
        Ok(out)
    }

    pub(in crate::real) fn compare(
        &self,
        r: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        if let Some(cells) = exp::VarExp::try_compare(self, r, line, m)? {
            return Ok(cells);
        }
        if matches!(self, Value::LinCombo(_)) || matches!(r, Value::LinCombo(_)) {
            return exp::LinCombo::compare_values(self, r, line, m);
        }
        if matches!(self, Value::Factored(_)) || matches!(r, Value::Factored(_)) {
            return exp::Factored::compare_values(self, r, line, m);
        }
        if let Some(cells) = trans_rad::TransRad::try_compare(self, r, line, m)? {
            return Ok(cells);
        }
        if matches!(self, Value::Log(_)) || matches!(r, Value::Log(_)) {
            return logarithm::Log::compare(self, r, line, m);
        }
        if matches!(self, Value::SurdExp(_)) || matches!(r, Value::SurdExp(_)) {
            return exp::SurdExp::compare_values(self, r, line, m);
        }
        if matches!(self, Value::Exp(_)) || matches!(r, Value::Exp(_)) {
            return exp::Exp::compare_values(self, r, line, m);
        }
        self.compare_algebraic(r, line, m)
    }
}
