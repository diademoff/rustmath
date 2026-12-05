//! Kernel bridge between the integration engines and the plan runner.

use crate::ast::{Expr, FuncKind, MethodId, Obligation, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::integrate;
use super::kernels::{KernelOutcome, outcome};

/// Runs one integration method on an indefinite-integral node.
pub(crate) fn step(
    method: MethodId,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target.cloned() else {
        return Ok(None);
    };
    let Expr::Integral {
        bounds: None, body, ..
    } = current
    else {
        return Ok(None);
    };
    match integrate::solve(method, body, &var, 0)? {
        Some((antiderivative, _)) => {
            let antiderivative = crate::canon::canon(&drop_positive_abs(&antiderivative, &var))?;
            let answer = integrate::antiderivative_answer(antiderivative.clone(), var.clone());
            let args = super::steps_m3_integral::method_shapes(method, body, &var);
            Ok(Some(outcome(
                antiderivative,
                Obligation::AntiderivativeCheck,
                Some(answer),
                args,
            )))
        }
        None => Err(Unsupported::OutOfScope("non_elementary_integral")),
    }
}

/// Rewrites `ln|g|` to `ln(g)` when `g` is a strictly positive polynomial on R.
pub(crate) fn drop_positive_abs(expr: &Expr, var: &SymbolId) -> Expr {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            let argument = &args[0];
            if let Expr::Func(FuncKind::Abs, inner) = argument
                && let [value] = inner.as_slice()
                && positive_polynomial(value, var)
            {
                return Expr::ln(drop_positive_abs(value, var));
            }
            Expr::ln(drop_positive_abs(argument, var))
        }
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| drop_positive_abs(item, var))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| drop_positive_abs(item, var))
                .collect(),
        ),
        Expr::Pow(base, exponent) => Expr::pow(
            drop_positive_abs(base, var),
            drop_positive_abs(exponent, var),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|arg| drop_positive_abs(arg, var)).collect(),
        ),
        other => other.clone(),
    }
}

fn positive_polynomial(expr: &Expr, var: &SymbolId) -> bool {
    let Ok(Some(poly)) = UniPoly::from_expr(expr, var) else {
        return false;
    };
    match poly.degree() {
        Some(0) => poly.coeff(0).is_positive(),
        Some(2) => {
            let a = poly.coeff(2);
            let b = poly.coeff(1);
            let c = poly.coeff(0);
            if !a.is_positive() {
                return false;
            }
            b.checked_mul(&b)
                .and_then(|square| {
                    a.checked_mul(&c)
                        .and_then(|product| product.checked_mul(&Rat::from_i64(4)))
                        .and_then(|four| square.checked_sub(&four))
                })
                .is_ok_and(|discriminant| discriminant.is_negative())
        }
        _ => false,
    }
}
