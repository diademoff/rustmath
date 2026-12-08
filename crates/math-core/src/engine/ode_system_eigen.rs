//! Eigen-decomposition solution families for 2x2 linear ODE systems.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::ode;
use super::ode_system::SystemProblem;

const C1: &str = "C1";
const C2: &str = "C2";

pub(super) fn eigen_solution(
    problem: &SystemProblem,
) -> Result<(BTreeMap<SymbolId, Expr>, Vec<SymbolId>), Unsupported> {
    let [a, b, c, d] = problem.matrix.clone();
    let trace = a.checked_add(&d).map_err(num_error)?;
    let det = a
        .checked_mul(&d)
        .and_then(|ad| b.checked_mul(&c).and_then(|bc| ad.checked_sub(&bc)))
        .map_err(num_error)?;
    let disc = trace
        .checked_mul(&trace)
        .and_then(|square| {
            det.checked_mul(&Rat::from_i64(4))
                .and_then(|four| square.checked_sub(&four))
        })
        .map_err(num_error)?;
    let t = Expr::Symbol(problem.independent.clone());
    let (x, y) = if disc.is_negative() {
        complex_case(&a, &b, &trace, &disc, t)?
    } else if disc.is_zero() {
        repeated_case(&a, &b, &c, &trace, t)?
    } else {
        distinct_case(&a, &b, &c, &d, &trace, &disc, t)?
    };
    let mut map = BTreeMap::new();
    map.insert(problem.dependent[0].clone(), canon(&x)?);
    map.insert(problem.dependent[1].clone(), canon(&y)?);
    Ok((map, vec![SymbolId::new(C1), SymbolId::new(C2)]))
}

fn symbols() -> (Expr, Expr) {
    (
        Expr::Symbol(SymbolId::new(C1)),
        Expr::Symbol(SymbolId::new(C2)),
    )
}

fn complex_case(
    a: &Rat,
    b: &Rat,
    trace: &Rat,
    disc: &Rat,
    t: Expr,
) -> Result<(Expr, Expr), Unsupported> {
    let (c1, c2) = symbols();
    let two = Rat::from_i64(2);
    let alpha = trace.checked_div(&two).map_err(num_error)?;
    let beta = Expr::mul(vec![
        ode::number(&two.checked_recip().map_err(num_error)?),
        super::ode_ivp::sqrt_expr(&disc.neg_val())?,
    ]);
    let m = ode::number(&alpha.checked_sub(a).map_err(num_error)?);
    let cos = Expr::func(
        FuncKind::Cos,
        vec![Expr::mul(vec![beta.clone(), t.clone()])],
    );
    let sin = Expr::func(
        FuncKind::Sin,
        vec![Expr::mul(vec![beta.clone(), t.clone()])],
    );
    let envelope = envelope(&alpha, &t);
    let x = Expr::mul(vec![
        envelope.clone(),
        Expr::mul(vec![
            ode::number(b),
            Expr::add(vec![
                Expr::mul(vec![c1.clone(), cos.clone()]),
                Expr::mul(vec![c2.clone(), sin.clone()]),
            ]),
        ]),
    ]);
    let y = Expr::mul(vec![
        envelope,
        Expr::add(vec![
            Expr::mul(vec![
                c1,
                Expr::add(vec![
                    Expr::mul(vec![m.clone(), cos.clone()]),
                    Expr::mul(vec![Expr::int(-1), beta.clone(), sin.clone()]),
                ]),
            ]),
            Expr::mul(vec![
                c2,
                Expr::add(vec![Expr::mul(vec![m, sin]), Expr::mul(vec![beta, cos])]),
            ]),
        ]),
    ]);
    Ok((x, y))
}

fn repeated_case(
    a: &Rat,
    b: &Rat,
    c: &Rat,
    trace: &Rat,
    t: Expr,
) -> Result<(Expr, Expr), Unsupported> {
    let (c1, c2) = symbols();
    let lambda = trace.checked_div(&Rat::from_i64(2)).map_err(num_error)?;
    let envelope = envelope(&lambda, &t);
    let (x, y) = if b.is_zero() && c.is_zero() {
        (
            Expr::mul(vec![c1, envelope.clone()]),
            Expr::mul(vec![c2, envelope]),
        )
    } else if b.is_zero() {
        let inverse_c = c.checked_recip().map_err(num_error)?;
        (
            Expr::mul(vec![ode::number(&inverse_c), c2.clone(), envelope.clone()]),
            Expr::mul(vec![envelope, Expr::add(vec![c1, Expr::mul(vec![c2, t])])]),
        )
    } else {
        let m = lambda.checked_sub(a).map_err(num_error)?;
        (
            Expr::mul(vec![
                envelope.clone(),
                Expr::mul(vec![
                    ode::number(b),
                    Expr::add(vec![c1.clone(), Expr::mul(vec![c2.clone(), t.clone()])]),
                ]),
            ]),
            Expr::mul(vec![
                envelope,
                Expr::add(vec![
                    Expr::mul(vec![ode::number(&m.neg_val()), c1]),
                    Expr::add(vec![
                        c2.clone(),
                        Expr::mul(vec![Expr::int(-1), c2, ode::number(&m), t.clone()]),
                    ]),
                ]),
            ]),
        )
    };
    Ok((x, y))
}

fn distinct_case(
    a: &Rat,
    b: &Rat,
    c: &Rat,
    d: &Rat,
    trace: &Rat,
    disc: &Rat,
    t: Expr,
) -> Result<(Expr, Expr), Unsupported> {
    let (c1, c2) = symbols();
    let two = Rat::from_i64(2);
    let root = disc_sqrt(disc)?;
    let r1 = trace
        .checked_add(&root)
        .and_then(|value| value.checked_div(&two))
        .map_err(num_error)?;
    let r2 = trace
        .checked_sub(&root)
        .and_then(|value| value.checked_div(&two))
        .map_err(num_error)?;
    let first = eigen_vector(a, b, c, d, &r1);
    let second = eigen_vector(a, b, c, d, &r2);
    let e1 = envelope(&r1, &t);
    let e2 = envelope(&r2, &t);
    let x = Expr::add(vec![
        Expr::mul(vec![c1.clone(), first.0, e1.clone()]),
        Expr::mul(vec![c2.clone(), second.0, e2.clone()]),
    ]);
    let y = Expr::add(vec![
        Expr::mul(vec![c1, first.1, e1]),
        Expr::mul(vec![c2, second.1, e2]),
    ]);
    Ok((x, y))
}

fn disc_sqrt(disc: &Rat) -> Result<Rat, Unsupported> {
    disc.checked_exact_sqrt()
        .map_err(num_error)?
        .ok_or(Unsupported::OutOfScope("ode_system_irrational"))
}

fn num_error(error: crate::num::NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}

fn eigen_vector(a: &Rat, b: &Rat, c: &Rat, d: &Rat, lambda: &Rat) -> (Expr, Expr) {
    if !b.is_zero() {
        (
            ode::number(b),
            ode::number(&lambda.checked_sub(a).unwrap_or_else(|_| Rat::zero())),
        )
    } else if a == lambda {
        let vertical = d.checked_sub(a).unwrap_or_else(|_| Rat::one());
        (ode::number(&vertical), ode::number(&c.neg_val()))
    } else {
        (Expr::int(0), Expr::int(1))
    }
}

fn envelope(root: &Rat, t: &Expr) -> Expr {
    Expr::pow(
        Expr::constant(MathConst::E),
        Expr::mul(vec![ode::number(root), t.clone()]),
    )
}
