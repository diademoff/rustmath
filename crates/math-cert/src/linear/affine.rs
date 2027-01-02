//! Evaluate the original program in the affine fragment. Coefficients are
//! constant first. The last nonzero variable is the end of each vector.

use super::{CertError, Meter, Op, Q, Request, Result, Row, Term, arithmetic, program, storage};

enum Value {
    Scalar(Vec<Q>),
    Equation(Row),
    List(Row),
    Rows(Vec<Row>),
}

pub(super) fn rows(request: &Request, m: &mut Meter<'_>) -> Result<Vec<Row>> {
    let n = request.variables.len();
    let names = request.indices(m)?;
    let augmented = matches!(
        request.input.terms.last(),
        Some(Term::Apply { op: Op::Matrix, .. })
    );
    let v = request.input.evaluate(m, |t, args, m| match t {
        Term::Number { decimal } => {
            storage(1, m)?;
            Ok(Value::Scalar(vec![program::decimal(decimal, m)?]))
        }
        Term::Variable { name } if !augmented => {
            m.pay(name.len(), 0)?;
            let index = *names
                .get(name.as_str())
                .ok_or(CertError::InvalidTargetArity)?;
            storage(index + 1, m)?;
            let mut x = vec![Q::zero(); index + 1];
            x[index] = Q::one();
            Ok(Value::Scalar(x))
        }
        Term::Apply { op, .. } => apply(*op, args, n, m),
        _ => Err(CertError::UnsupportedOperator),
    })?;
    match v {
        Value::Equation(row) => Ok(vec![row]),
        Value::Rows(rows) => Ok(rows),
        _ => Err(CertError::UnsupportedOperator),
    }
}

/// Evaluate a closed rational matrix program (no variables, uniform rectangular rows).
pub(super) fn matrix(program: &super::Program, m: &mut Meter<'_>) -> Result<Vec<Row>> {
    let v = program.evaluate(m, |t, args, m| match t {
        Term::Number { decimal } => {
            storage(1, m)?;
            Ok(Value::Scalar(vec![program::decimal(decimal, m)?]))
        }
        Term::Apply { op, .. } => apply_closed(*op, args, m),
        _ => Err(CertError::UnsupportedOperator),
    })?;
    let Value::Rows(rows) = v else {
        return Err(CertError::UnsupportedOperator);
    };
    let cols = rows
        .first()
        .map(|r| r.len())
        .filter(|&c| c > 0)
        .ok_or(CertError::UnsupportedOperator)?;
    if rows.iter().any(|r| r.len() != cols) {
        return Err(CertError::UnsupportedOperator);
    }
    Ok(rows)
}

fn apply_closed(op: Op, args: &[&Value], m: &mut Meter<'_>) -> Result<Value> {
    use Value::{List, Rows, Scalar};
    match (op, args) {
        (Op::List, _) if !args.is_empty() => {
            storage(args.len(), m)?;
            let mut row = Vec::with_capacity(args.len());
            for arg in args {
                match arg {
                    Scalar(x) if x.len() == 1 => {
                        arithmetic(&x[0], &x[0], m)?;
                        row.push(x[0].clone());
                    }
                    _ => return Err(CertError::UnsupportedOperator),
                }
            }
            Ok(List(row.into()))
        }
        (Op::Matrix, _) if !args.is_empty() => {
            m.pay(args.len(), args.len().saturating_mul(size_of::<Row>()))?;
            let mut rows = Vec::with_capacity(args.len());
            for arg in args {
                let List(row) = arg else {
                    return Err(CertError::UnsupportedOperator);
                };
                rows.push(row.clone());
            }
            Ok(Rows(rows))
        }
        (Op::Negate | Op::Add | Op::Subtract | Op::Multiply | Op::Divide, _) => {
            apply(op, args, 0, m)
        }
        _ => Err(CertError::UnsupportedOperator),
    }
}

fn apply(op: Op, args: &[&Value], n: usize, m: &mut Meter<'_>) -> Result<Value> {
    use Value::{Equation, List, Rows, Scalar};
    match (op, args) {
        (Op::Equal, [Scalar(x), Scalar(y)]) => {
            let mut v = combine(x, y, true, m)?;
            storage(2 * (n + 1), m)?;
            v.resize(n + 1, Q::zero());
            v[0] = v[0].neg();
            v.rotate_left(1);
            Ok(Equation(v.into()))
        }
        (Op::List, _) if args.len() == n + 1 => {
            storage(2 * (n + 1), m)?;
            let mut row = Vec::with_capacity(n + 1);
            for arg in args {
                match arg {
                    Scalar(x) if x.len() == 1 => {
                        arithmetic(&x[0], &x[0], m)?;
                        row.push(x[0].clone());
                    }
                    _ => return Err(CertError::UnsupportedOperator),
                }
            }
            Ok(List(row.into()))
        }
        (Op::System | Op::Matrix, _) if !args.is_empty() => {
            m.pay(args.len(), args.len().saturating_mul(size_of::<Row>()))?;
            let mut rows = Vec::with_capacity(args.len());
            for arg in args {
                match (op, arg) {
                    (Op::System, Equation(row)) | (Op::Matrix, List(row)) => rows.push(row.clone()),
                    _ => return Err(CertError::UnsupportedOperator),
                }
            }
            Ok(Rows(rows))
        }
        (Op::Require, [Scalar(x), rest @ ..])
            if !rest.is_empty() && rest.iter().all(|v| matches!(v, Scalar(_))) =>
        {
            Ok(Scalar(scale(x, &Q::one(), false, m)?))
        }
        (Op::Negate, [Scalar(x)]) => Ok(Scalar(scale(x, &Q::one().neg(), false, m)?)),
        (Op::Add | Op::Subtract, [Scalar(x), Scalar(y)]) => {
            Ok(Scalar(combine(x, y, op == Op::Subtract, m)?))
        }
        (Op::Multiply, [Scalar(x), Scalar(y)]) if x.len() == 1 => {
            Ok(Scalar(scale(y, &x[0], false, m)?))
        }
        (Op::Multiply | Op::Divide, [Scalar(x), Scalar(y)]) if y.len() == 1 => {
            Ok(Scalar(scale(x, &y[0], op == Op::Divide, m)?))
        }
        _ => Err(CertError::UnsupportedOperator),
    }
}

fn trim(mut v: Vec<Q>) -> Vec<Q> {
    while v.len() > 1 && v.last().is_some_and(Q::is_zero) {
        v.pop();
    }
    v
}

fn scale(x: &[Q], y: &Q, divide: bool, m: &mut Meter<'_>) -> Result<Vec<Q>> {
    storage(x.len(), m)?;
    let mut v = Vec::with_capacity(x.len());
    for a in x {
        arithmetic(a, y, m)?;
        v.push(if divide {
            a.checked_div(y, m.bits())?
        } else {
            a.checked_mul(y, m.bits())?
        });
    }
    Ok(trim(v))
}

fn combine(x: &[Q], y: &[Q], subtract: bool, m: &mut Meter<'_>) -> Result<Vec<Q>> {
    let n = x.len().max(y.len());
    storage(n, m)?;
    let mut v = Vec::with_capacity(n);
    let zero = Q::zero();
    for i in 0..n {
        let a = x.get(i).unwrap_or(&zero);
        let b = y.get(i).unwrap_or(&zero);
        arithmetic(a, b, m)?;
        v.push(if subtract {
            a.checked_sub(b, m.bits())?
        } else {
            a.checked_add(b, m.bits())?
        });
    }
    Ok(trim(v))
}
