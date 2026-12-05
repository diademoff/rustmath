//! Symbolic endpoint limits for improper integrals.

use crate::ast::{
    Answer, DivergenceKind, Expr, FuncKind, LimitDir, Obligation, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::canon_expand;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, outcome};
use super::limits;
use super::limits_helpers;

fn finite(expr: &Expr) -> bool {
    !expr.is_pos_infinity() && !expr.is_neg_infinity()
}

#[derive(Clone, Debug)]
pub(super) enum Endpoint {
    Finite(Expr),
    PosInfinity,
    NegInfinity,
    DoesNotExist,
}

pub(super) fn endpoint_dir(point: &Expr, lower: bool) -> LimitDir {
    if finite(point) {
        if lower {
            LimitDir::Right
        } else {
            LimitDir::Left
        }
    } else {
        LimitDir::Both
    }
}

pub(super) fn combine(
    current: &Expr,
    high: Endpoint,
    low: Endpoint,
    primitive: Expr,
) -> Result<KernelOutcome, Unsupported> {
    match (high, low) {
        (Endpoint::Finite(high), Endpoint::Finite(low)) => {
            let value = canon_expand(&Expr::add(vec![high, Expr::mul(vec![Expr::int(-1), low])]))?;
            Ok(outcome(
                value.clone(),
                Obligation::DefiniteIntegralCheck,
                Some(Answer::Expr(value)),
                vec![primitive],
            ))
        }
        (high, low) => {
            let kind = divergence_kind(&high, &low);
            let after = match kind {
                DivergenceKind::PosInfinity => Expr::infinity(),
                DivergenceKind::NegInfinity => Expr::neg_infinity(),
                DivergenceKind::DoesNotExist => current.clone(),
            };
            Ok(outcome(
                after,
                Obligation::DefiniteIntegralCheck,
                Some(Answer::Diverges { kind }),
                vec![primitive],
            ))
        }
    }
}

fn divergence_kind(high: &Endpoint, low: &Endpoint) -> DivergenceKind {
    use DivergenceKind::{DoesNotExist, NegInfinity, PosInfinity};
    use Endpoint::{Finite, NegInfinity as Neg, PosInfinity as Pos};
    match (high, low) {
        (Pos, Finite(_) | Neg) | (Finite(_), Neg) => PosInfinity,
        (Neg, Finite(_) | Pos) | (Finite(_), Pos) => NegInfinity,
        _ => DoesNotExist,
    }
}

pub(super) fn endpoint_limit(
    primitive: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Result<Option<Endpoint>, Unsupported> {
    let node = Expr::limit(primitive.clone(), Some(var.clone()), point.clone(), dir);
    for name in [
        "limit_direct",
        "limit_algebraic",
        "limit_lhopital",
        "limit_taylor",
    ] {
        if let Some(result) = limits::solve(name, &node, Some(var))?
            && let Some(answer) = result.answer
            && let Some(endpoint) = from_answer(answer)
        {
            return Ok(Some(endpoint));
        }
    }
    if !primitive.free_symbols().contains(var) {
        return Ok(Some(Endpoint::Finite(canon(primitive)?)));
    }
    if let Some(value) = log_endpoint(primitive, var, point, dir)? {
        return Ok(Some(value));
    }
    if let Some(value) = zero_log_product(primitive, var, point) {
        return Ok(Some(value));
    }
    structural_limit(primitive, var, point, dir)
}

fn structural_limit(
    primitive: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Result<Option<Endpoint>, Unsupported> {
    if let Expr::Func(FuncKind::Sqrt, args) = primitive
        && let Some(argument) = args.first()
        && let Some(value) = endpoint_limit(argument, var, point, dir)?
    {
        return Ok(Some(match value {
            Endpoint::Finite(inner) => {
                Endpoint::Finite(canon(&Expr::func(FuncKind::Sqrt, vec![inner]))?)
            }
            Endpoint::PosInfinity => Endpoint::PosInfinity,
            other => other,
        }));
    }
    if let Expr::Func(FuncKind::Abs, args) = primitive
        && let Some(argument) = args.first()
        && let Some(value) = endpoint_limit(argument, var, point, dir)?
    {
        return Ok(Some(match value {
            Endpoint::Finite(inner) => {
                Endpoint::Finite(canon(&Expr::func(FuncKind::Abs, vec![inner]))?)
            }
            Endpoint::PosInfinity | Endpoint::NegInfinity => Endpoint::PosInfinity,
            Endpoint::DoesNotExist => Endpoint::DoesNotExist,
        }));
    }
    if let Expr::Mul(items) = primitive {
        return finite_product(items, var, point, dir);
    }
    if let Expr::Add(items) = primitive {
        let mut total = Vec::new();
        let (mut has_pos, mut has_neg) = (false, false);
        for item in items {
            let Some(value) = endpoint_limit(item, var, point, dir)? else {
                return Ok(None);
            };
            match value {
                Endpoint::Finite(value) => total.push(value),
                Endpoint::PosInfinity => has_pos = true,
                Endpoint::NegInfinity => has_neg = true,
                Endpoint::DoesNotExist => return Ok(Some(Endpoint::DoesNotExist)),
            }
        }
        return Ok(match (has_pos, has_neg) {
            (true, true) => None,
            (true, false) => Some(Endpoint::PosInfinity),
            (false, true) => Some(Endpoint::NegInfinity),
            (false, false) => Some(Endpoint::Finite(canon(&Expr::add(total))?)),
        });
    }
    Ok(None)
}

fn finite_product(
    items: &[Expr],
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Result<Option<Endpoint>, Unsupported> {
    let mut product = Vec::new();
    let mut inf_sign: Option<i8> = None;
    for item in items {
        let Some(value) = endpoint_limit(item, var, point, dir)? else {
            return Ok(None);
        };
        match value {
            Endpoint::Finite(value) => product.push(value),
            Endpoint::PosInfinity => inf_sign = Some(inf_sign.unwrap_or(1)),
            Endpoint::NegInfinity => inf_sign = Some(-inf_sign.unwrap_or(1)),
            Endpoint::DoesNotExist => return Ok(Some(Endpoint::DoesNotExist)),
        }
    }
    if let Some(mut sign) = inf_sign {
        for factor in &product {
            if is_zero(factor) {
                return Ok(None);
            }
            let Some(approx) = super::area::approximate(factor) else {
                return Ok(None);
            };
            if approx == 0.0 {
                return Ok(None);
            }
            if approx < 0.0 {
                sign = -sign;
            }
        }
        return Ok(Some(if sign >= 0 {
            Endpoint::PosInfinity
        } else {
            Endpoint::NegInfinity
        }));
    }
    Ok(Some(Endpoint::Finite(canon(&Expr::mul(product))?)))
}

fn from_answer(answer: Answer) -> Option<Endpoint> {
    match answer {
        Answer::Expr(value) if value.is_pos_infinity() => Some(Endpoint::PosInfinity),
        Answer::Expr(value) if value.is_neg_infinity() => Some(Endpoint::NegInfinity),
        Answer::Expr(value) => Some(Endpoint::Finite(value)),
        Answer::Diverges { kind } => Some(match kind {
            DivergenceKind::PosInfinity => Endpoint::PosInfinity,
            DivergenceKind::NegInfinity => Endpoint::NegInfinity,
            DivergenceKind::DoesNotExist => Endpoint::DoesNotExist,
        }),
        _ => None,
    }
}

fn log_endpoint(
    primitive: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Result<Option<Endpoint>, Unsupported> {
    let Expr::Func(FuncKind::Ln, args) = primitive else {
        return Ok(None);
    };
    let (argument, has_abs) = match args.as_slice() {
        [Expr::Func(FuncKind::Abs, inner)] => (inner.first(), true),
        [argument] => (Some(argument), false),
        _ => (None, false),
    };
    let Some(argument) = argument else {
        return Ok(None);
    };
    if !finite(point) {
        let Ok(Some(poly)) = UniPoly::from_expr(argument, var) else {
            return Ok(None);
        };
        let Some(degree) = poly.degree() else {
            return Ok(None);
        };
        if degree == 0 {
            let coeff = poly.coeff(0);
            let positive = if has_abs {
                !coeff.is_zero()
            } else {
                coeff.is_positive()
            };
            let magnitude = if has_abs && coeff.is_negative() {
                coeff.neg_val()
            } else {
                coeff
            };
            return Ok(Some(if positive {
                Endpoint::Finite(canon(&Expr::ln(rat_to_expr(&magnitude)))?)
            } else {
                Endpoint::DoesNotExist
            }));
        }
        if has_abs {
            return Ok(Some(Endpoint::PosInfinity));
        }
        let neg_odd = point.is_neg_infinity() && degree % 2 == 1;
        let positive = poly.coeff(degree).is_positive() ^ neg_odd;
        return Ok(positive.then_some(Endpoint::PosInfinity));
    }
    match endpoint_limit(argument, var, point, dir)? {
        Some(Endpoint::Finite(value)) if is_zero(&value) => Ok(Some(Endpoint::NegInfinity)),
        Some(Endpoint::Finite(value)) => Ok(Some(Endpoint::Finite(canon(&Expr::ln(value))?))),
        Some(Endpoint::PosInfinity) => Ok(Some(Endpoint::PosInfinity)),
        _ => Ok(None),
    }
}

fn zero_log_product(primitive: &Expr, var: &SymbolId, point: &Expr) -> Option<Endpoint> {
    if !zero_at(&Expr::Symbol(var.clone()), var, point) {
        return None;
    }
    let Expr::Mul(items) = primitive else {
        return None;
    };
    let mut power = Rat::zero();
    let mut logs = 0usize;
    for item in items {
        match item {
            Expr::Func(FuncKind::Ln, args)
                if args.first().is_some_and(|arg| zero_at(arg, var, point)) =>
            {
                logs += 1;
            }
            Expr::Symbol(name) if name == var => power = power.checked_add(&Rat::one()).ok()?,
            Expr::Pow(base, exponent) if base.as_ref() == &Expr::Symbol(var.clone()) => {
                power = power.checked_add(&as_rat(exponent)?).ok()?;
            }
            _ => return None,
        }
    }
    (logs > 0 && power.is_positive()).then_some(Endpoint::Finite(Expr::int(0)))
}

pub(super) fn zero_at(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let substituted = limits_helpers::substitute(expr, var, point);
    canon(&substituted).is_ok_and(|value| is_zero(&value))
}

fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.to_i64() == Some(0))
        || matches!(expr, Expr::Rat(value) if value.is_zero())
}
