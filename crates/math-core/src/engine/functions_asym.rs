//! Function asymptotes, poles and domain-break collection.

use crate::ast::{Asymptote, AsymptoteKind, Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::poly::rational::extract_rational;

use super::functions::{is_negative_exponent, roots_from_poly, zeros};
use super::functions_extrema::verifier_constant_shape;

fn vertical_asymptote(var: &SymbolId, root: &Expr) -> Asymptote {
    Asymptote {
        kind: AsymptoteKind::Vertical,
        expr: Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root.clone()),
    }
}

fn line_answer(value: Expr) -> Expr {
    Expr::rel(RelOp::Eq, Expr::sym("y"), value)
}

pub(super) fn asymptotes(
    function: &Expr,
    var: &SymbolId,
) -> Result<(Vec<Asymptote>, Vec<QuadSurd>), Unsupported> {
    let mut list = Vec::new();
    let mut poles = Vec::new();
    let form = extract_rational(function, var)?;
    if let Some(form) = &form
        && form.denom.degree().is_some_and(|degree| degree > 0)
    {
        for root in roots_from_poly(&form.denom)? {
            if let Some(value) = QuadSurd::try_from_expr(&root).ok().flatten() {
                poles.push(value);
            }
            list.push(vertical_asymptote(var, &root));
        }
        let (quotient, _) = form.numer.checked_div_rem(&form.denom)?;
        match quotient.degree() {
            None => list.push(Asymptote {
                kind: AsymptoteKind::Horizontal,
                expr: line_answer(Expr::int(0)),
            }),
            Some(0) => list.push(Asymptote {
                kind: AsymptoteKind::Horizontal,
                expr: line_answer(quotient.to_expr(var)),
            }),
            Some(1) => list.push(Asymptote {
                kind: AsymptoteKind::Oblique,
                expr: line_answer(quotient.to_expr(var)),
            }),
            _ => {}
        }
    }
    if form.is_none() {
        collect_power_poles(function, function, var, &mut poles, &mut list)?;
    }
    collect_log_poles(function, var, &mut poles, &mut list)?;
    list.sort();
    list.dedup();
    poles.sort();
    poles.dedup();
    Ok((list, poles))
}

fn collect_power_poles(
    expr: &Expr,
    function: &Expr,
    var: &SymbolId,
    poles: &mut Vec<QuadSurd>,
    list: &mut Vec<Asymptote>,
) -> Result<(), Unsupported> {
    match expr {
        Expr::Pow(base, exponent) => {
            if is_negative_exponent(exponent) {
                for root in zeros(base, var)? {
                    if !verifier_constant_shape(&super::ode::substitute(function, var, &root)) {
                        continue;
                    }
                    if let Some(value) = QuadSurd::try_from_expr(&root).ok().flatten() {
                        poles.push(value);
                    }
                    list.push(vertical_asymptote(var, &root));
                }
            }
            collect_power_poles(base, function, var, poles, list)?;
            collect_power_poles(exponent, function, var, poles, list)?;
        }
        Expr::Func(_, args) | Expr::Add(args) | Expr::Mul(args) | Expr::System(args) => {
            for arg in args {
                collect_power_poles(arg, function, var, poles, list)?;
            }
        }
        Expr::Rel(_, left, right) => {
            collect_power_poles(left, function, var, poles, list)?;
            collect_power_poles(right, function, var, poles, list)?;
        }
        _ => {}
    }
    Ok(())
}

fn collect_log_poles(
    expr: &Expr,
    var: &SymbolId,
    poles: &mut Vec<QuadSurd>,
    list: &mut Vec<Asymptote>,
) -> Result<(), Unsupported> {
    match expr {
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            for root in zeros(&args[0], var)? {
                if let Some(value) = QuadSurd::try_from_expr(&root).ok().flatten() {
                    poles.push(value);
                }
                list.push(vertical_asymptote(var, &root));
            }
            collect_log_poles(&args[0], var, poles, list)?;
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            for root in zeros(&args[0], var)? {
                if let Some(value) = QuadSurd::try_from_expr(&root).ok().flatten() {
                    poles.push(value);
                }
                list.push(vertical_asymptote(var, &root));
            }
        }
        Expr::Func(_, args) | Expr::Add(args) | Expr::Mul(args) | Expr::System(args) => {
            for arg in args {
                collect_log_poles(arg, var, poles, list)?;
            }
        }
        Expr::Pow(base, exponent) => {
            collect_log_poles(base, var, poles, list)?;
            collect_log_poles(exponent, var, poles, list)?;
        }
        Expr::Rel(_, left, right) => {
            collect_log_poles(left, var, poles, list)?;
            collect_log_poles(right, var, poles, list)?;
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn collect_breaks(
    expr: &Expr,
    var: &SymbolId,
    out: &mut Vec<QuadSurd>,
) -> Result<(), Unsupported> {
    match expr {
        Expr::Pow(base, exponent) => {
            if matches!(exponent.as_ref(), Expr::Int(value) if value.is_negative()) {
                push_roots(&zeros(base, var)?, out);
            }
            collect_breaks(base, var, out)?;
            collect_breaks(exponent, var, out)?;
        }
        Expr::Func(FuncKind::Sqrt | FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            push_roots(&zeros(&args[0], var)?, out);
            collect_breaks(&args[0], var, out)?;
        }
        Expr::Func(_, args) | Expr::Add(args) | Expr::Mul(args) | Expr::System(args) => {
            for arg in args {
                collect_breaks(arg, var, out)?;
            }
        }
        Expr::Rel(_, left, right) => {
            collect_breaks(left, var, out)?;
            collect_breaks(right, var, out)?;
        }
        _ => {}
    }
    Ok(())
}

fn push_roots(roots: &[Expr], out: &mut Vec<QuadSurd>) {
    for root in roots {
        if let Ok(Some(value)) = QuadSurd::try_from_expr(root) {
            out.push(value);
        }
    }
}

pub(super) fn feature_values(points: &[Expr]) -> Vec<QuadSurd> {
    let mut values = Vec::new();
    for point in points {
        if let Ok(Some(value)) = QuadSurd::try_from_expr(point) {
            values.push(value);
        }
    }
    values
}
