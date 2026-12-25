//! Trigonometric evaluation and symbolic differentiation kernels.

use crate::ast::{Constraint, Expr, FuncKind, MathConst, Unsupported};
use crate::canon::canon;

use super::kernels::KernelOutcome;

/// Evaluates an exact closed trigonometric expression.
///
/// Rejects singular poles (`trig_singular_point`) before delegating symbolic
/// identities and exact values to [`super::m3_trig`].
pub(crate) fn trig_evaluate(
    current: &Expr,
    _problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let canonical = canon(current)?;
    if contains_singular(&canonical)? {
        return Err(Unsupported::OutOfScope("trig_singular_point"));
    }
    super::m3_trig::evaluate(current, canonical)
}

/// Computes the derivative recorded in `current = Deriv { body, var, order }`.
pub(crate) fn differentiate(
    rule_id: &str,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = current
        && name.as_str() == "eval_at"
    {
        return point(args);
    }
    let Expr::Deriv { body, var, order } = current else {
        return Ok(None);
    };
    let Some(var) = var else {
        return Ok(None);
    };
    if matches!(
        body.as_ref(),
        Expr::Rel(_, _, _) | Expr::Func(FuncKind::Grad | FuncKind::Taylor, _)
    ) {
        return Ok(None);
    }
    if *order >= 1 && matches!(body.as_ref(), Expr::Integral { .. }) {
        return super::deriv_leibniz::differentiate_order(body, var, *order);
    }
    if rule_id == "deriv_higher_order" && *order <= 1 {
        return Ok(None);
    }
    if rule_id == "deriv_basic" && needs_composite_rule(body, var) {
        return Ok(None);
    }
    Ok(Some(super::m3_deriv::build(body, var, *order)?))
}
fn build_higher_point_steps(
    body: &Expr,
    x: &crate::ast::SymbolId,
    v: &Expr,
    a: &Expr,
    order: u8,
) -> Result<(Vec<super::kernels::KernelStep>, Expr), Unsupported> {
    use super::m4_ode_support::kernel;
    use crate::ast::{Obligation, SymbolId};
    let rule = if order > 1 {
        "deriv_higher"
    } else {
        "deriv_table"
    };
    let mut steps = Vec::new();
    let mut d = body.clone();
    let stepwise = order >= 3;
    for remaining in (1..=order).rev() {
        d = canon(&super::deriv_rules::differentiate(&d, x)?.0)?;
        if stepwise || remaining == 1 {
            let next_inner = if remaining > 1 {
                Expr::Deriv {
                    body: Box::new(d.clone()),
                    var: Some(x.clone()),
                    order: remaining - 1,
                }
            } else {
                d.clone()
            };
            let at = Expr::func_call(
                SymbolId::new("eval_at"),
                0,
                vec![next_inner, v.clone(), a.clone()],
            );
            steps.push(kernel(rule, at, Obligation::DerivativeCheck));
        }
    }
    Ok((steps, d))
}

fn point(args: &[Expr]) -> Result<Option<KernelOutcome>, Unsupported> {
    use super::{limits_helpers::substitute, m4_complex_steps::assemble, m4_ode_support::kernel};
    use crate::ast::{Answer, MAX_DERIV_ORDER, Obligation};
    let [first, v, a] = args else {
        return Ok(None);
    };
    let Expr::Symbol(sym_x) = v else {
        return Ok(None);
    };
    let Expr::Deriv {
        body,
        var: Some(x),
        order,
    } = first
    else {
        let raw = substitute(first, sym_x, a);
        let value = canon(&raw)?;
        let step = |rule, e| kernel(rule, e, Obligation::DerivativeCheck);
        let mut steps = vec![step("deriv_eval_terms", raw.clone())];
        if raw != value && !crate::verify::is_no_op(&raw, &value) {
            steps.push(step("deriv_simplify", value.clone()));
        }
        return Ok(assemble(steps, Some(Answer::Expr(value))));
    };
    if *order == 0
        || *order > MAX_DERIV_ORDER
        || body.free_symbols().iter().any(|z| z != x)
        || !smooth(&substitute(body, x, a))
    {
        return Err(Unsupported::OutOfScope("derivative_not_regular_at_point"));
    }
    let step = |rule, e| kernel(rule, e, Obligation::DerivativeCheck);
    let (mut steps, d) = build_higher_point_steps(body, x, v, a, *order)?;
    let raw = substitute(&d, x, a);
    let value = canon(&raw)?;
    if raw != value {
        steps.push(step("deriv_eval_terms", raw))
    }
    steps.push(step("deriv_simplify", value.clone()));
    Ok(assemble(steps, Some(Answer::Expr(value))))
}
fn smooth_pos(e: &Expr) -> bool {
    use crate::canon::surd::QuadSurd;
    let c = canon(e).unwrap_or_else(|_| e.clone());
    if QuadSurd::try_from_expr(&c)
        .ok()
        .flatten()
        .and_then(|v| v.sign_real().ok())
        .is_some_and(|s| s.is_gt())
    {
        return true;
    }
    match &c {
        Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Add(v) | Expr::Mul(v) => !v.is_empty() && v.iter().all(smooth_pos),
        Expr::Pow(b, k) => {
            smooth_pos(b)
                || (smooth_nonzero(b)
                    && matches!(k.as_ref(), Expr::Int(i) if i.to_i64().is_some_and(|n| n != 0 && n % 2 == 0)))
        }
        Expr::Func(FuncKind::Sqrt, v) => matches!(v.as_slice(), [a] if smooth_pos(a)),
        Expr::Func(FuncKind::Cosh, v) => matches!(v.as_slice(), [a] if smooth(a)),
        _ => false,
    }
}
fn smooth_nonzero(e: &Expr) -> bool {
    use crate::canon::surd::QuadSurd;
    let c = canon(e).unwrap_or_else(|_| e.clone());
    if QuadSurd::try_from_expr(&c)
        .ok()
        .flatten()
        .is_some_and(|v| !v.is_zero())
    {
        return true;
    }
    match &c {
        Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Mul(v) => !v.is_empty() && v.iter().all(smooth_nonzero),
        Expr::Pow(b, _) => smooth_nonzero(b),
        _ => smooth_pos(&c),
    }
}
fn smooth(e: &Expr) -> bool {
    match e {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Add(v) | Expr::Mul(v) => v.iter().all(smooth),
        Expr::Pow(b, k) => {
            if matches!(b.as_ref(), Expr::Const(MathConst::E | MathConst::Pi)) || smooth_pos(b) {
                return smooth(b) && smooth(k);
            }
            matches!(k.as_ref(), Expr::Int(i) if i.is_positive() || smooth_nonzero(b)) && smooth(b)
        }
        Expr::Func(FuncKind::Sqrt, v) => matches!(v.as_slice(), [a] if smooth(a) && smooth_pos(a)),
        Expr::Func(FuncKind::Root, v) => {
            matches!(v.as_slice(), [deg, a]
                if matches!(deg, Expr::Int(d) if d.to_i64().is_some_and(|n| n >= 2))
                    && smooth(a)
                    && smooth_pos(a))
        }
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Atan
            | FuncKind::Asinh,
            v,
        ) => matches!(v.as_slice(), [a] if smooth(a)),
        Expr::Func(FuncKind::Tan | FuncKind::Sec, v) => {
            matches!(v.as_slice(), [a] if smooth(a) && !is_pole(FuncKind::Tan, a).unwrap_or(true))
        }
        Expr::Func(FuncKind::Cot | FuncKind::Csc, v) => {
            matches!(v.as_slice(), [a] if smooth(a) && !is_pole(FuncKind::Cot, a).unwrap_or(true))
        }
        Expr::Func(FuncKind::Ln, v) => matches!(v.as_slice(), [a] if smooth(a) && smooth_pos(a)),
        Expr::Func(FuncKind::Asin | FuncKind::Acos | FuncKind::Atanh, v) => {
            matches!(v.as_slice(), [a] if smooth(a) && smooth_pos(&Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), Expr::pow(a.clone(), Expr::int(2))]),
            ])))
        }
        Expr::Func(FuncKind::Acosh, v) => {
            matches!(v.as_slice(), [a] if smooth(a) && smooth_pos(&Expr::add(vec![
                a.clone(),
                Expr::int(-1),
            ])))
        }
        _ => false,
    }
}

/// True when `body` requires product, quotient, or chain rule rather than basic rules.
fn needs_composite_rule(expr: &Expr, var: &crate::ast::SymbolId) -> bool {
    match expr {
        Expr::Add(items) => items.iter().any(|item| needs_composite_rule(item, var)),
        Expr::Mul(items) => {
            let var_factors = items
                .iter()
                .filter(|item| item.free_symbols().contains(var))
                .count();
            var_factors >= 2 || items.iter().any(|item| needs_composite_rule(item, var))
        }
        Expr::Pow(base, exponent) => {
            exponent.free_symbols().contains(var)
                || (base.free_symbols().contains(var)
                    && !matches!(base.as_ref(), Expr::Symbol(s) if s == var))
        }
        Expr::Func(_, args) => args.iter().any(|arg| {
            arg.free_symbols().contains(var) && !matches!(arg, Expr::Symbol(s) if s == var)
        }),
        _ => false,
    }
}

fn contains_singular(expr: &Expr) -> Result<bool, Unsupported> {
    match expr {
        Expr::Func(kind, args) if args.len() == 1 => {
            Ok(is_pole(*kind, &args[0])? || contains_singular(&args[0])?)
        }
        Expr::Func(_, args) => any_singular(args),
        Expr::Pow(base, exponent) => Ok(contains_singular(base)? || contains_singular(exponent)?),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => any_singular(items),
        Expr::Rel(_, left, right) => Ok(contains_singular(left)? || contains_singular(right)?),
        _ => Ok(false),
    }
}

fn any_singular(items: &[Expr]) -> Result<bool, Unsupported> {
    for item in items {
        if contains_singular(item)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn is_pole(kind: FuncKind, argument: &Expr) -> Result<bool, Unsupported> {
    let probe = match kind {
        FuncKind::Tan | FuncKind::Sec => Expr::func(FuncKind::Cos, vec![argument.clone()]),
        FuncKind::Cot | FuncKind::Csc => Expr::func(FuncKind::Sin, vec![argument.clone()]),
        FuncKind::Coth | FuncKind::Csch => Expr::func(FuncKind::Sinh, vec![argument.clone()]),
        _ => return Ok(false),
    };
    let value = canon(&probe)?;
    Ok(matches!(value, Expr::Int(ref n) if n.is_zero())
        || matches!(value, Expr::Rat(ref n) if n.is_zero()))
}

/// Collects the `tan`/`sec`/`cot`/`csc`/`coth`/`csch` pole guards required by
/// a symbolic trigonometric identity.
pub(crate) fn collect_pole_guards(expr: &Expr, guards: &mut Vec<Constraint>) {
    match expr {
        Expr::Func(kind, args) => {
            if let [argument] = args.as_slice()
                && !argument.free_symbols().is_empty()
            {
                match kind {
                    FuncKind::Tan | FuncKind::Sec => guards.push(Constraint::non_zero(Expr::func(
                        FuncKind::Cos,
                        vec![argument.clone()],
                    ))),
                    FuncKind::Cot | FuncKind::Csc => guards.push(Constraint::non_zero(Expr::func(
                        FuncKind::Sin,
                        vec![argument.clone()],
                    ))),
                    FuncKind::Coth | FuncKind::Csch => guards.push(Constraint::non_zero(
                        Expr::func(FuncKind::Sinh, vec![argument.clone()]),
                    )),
                    _ => {}
                }
            }
            for argument in args {
                collect_pole_guards(argument, guards);
            }
        }
        Expr::Pow(base, exponent) => {
            collect_pole_guards(base, guards);
            collect_pole_guards(exponent, guards);
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_pole_guards(item, guards);
            }
        }
        _ => {}
    }
}

/// Pushes the guard that each outer function rule needs at its base point.
pub(crate) fn push_function_guards(kind: FuncKind, args: &[Expr], guards: &mut Vec<Constraint>) {
    let Some(u) = args.first().cloned() else {
        return;
    };
    let square = Expr::pow(u.clone(), Expr::int(2));
    let one_minus_square = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), square.clone()]),
    ]);
    let guard = match kind {
        FuncKind::Abs | FuncKind::Sign => Constraint::non_zero(u),
        FuncKind::Ln | FuncKind::Log10 | FuncKind::Sqrt => Constraint::positive(u),
        FuncKind::Log => {
            guards.push(Constraint::positive(u));
            if let Some(base) = args.get(1)
                && !base.free_symbols().is_empty()
            {
                guards.push(Constraint::positive(base.clone()));
                guards.push(Constraint::non_zero(Expr::ln(base.clone())));
            }
            return;
        }
        FuncKind::Asin | FuncKind::Acos | FuncKind::Atanh => Constraint::positive(one_minus_square),
        FuncKind::Acoth => {
            guards.push(Constraint::non_zero(one_minus_square));
            Constraint::positive(Expr::add(vec![square, Expr::int(-1)]))
        }
        FuncKind::Acosh => Constraint::positive(Expr::add(vec![u, Expr::int(-1)])),
        FuncKind::Asech => {
            guards.push(Constraint::positive(u.clone()));
            Constraint::positive(Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), u]),
            ]))
        }
        FuncKind::Asec | FuncKind::Acsc => {
            guards.push(Constraint::non_zero(u.clone()));
            Constraint::positive(Expr::add(vec![square, Expr::int(-1)]))
        }
        FuncKind::Acsch => Constraint::non_zero(u),
        FuncKind::Tan | FuncKind::Sec => Constraint::non_zero(Expr::func(FuncKind::Cos, vec![u])),
        FuncKind::Cot | FuncKind::Csc => Constraint::non_zero(Expr::func(FuncKind::Sin, vec![u])),
        FuncKind::Coth | FuncKind::Csch => {
            Constraint::non_zero(Expr::func(FuncKind::Sinh, vec![u]))
        }
        _ => return,
    };
    guards.push(guard);
}

/// Adds the structural guards that the verifier derives from an outer
/// derivative, so a multi-step chain never misses a radical or reciprocal.
pub(crate) fn structural_guards(expr: &Expr, guards: &mut Vec<Constraint>) {
    match expr {
        Expr::Pow(base, exponent) => {
            if is_negative(exponent) {
                guards.push(Constraint::non_zero(base.as_ref().clone()));
            }
            if !base.free_symbols().is_empty()
                && crate::canon::eval::as_rat(exponent)
                    .is_some_and(|r| r.denom().to_i64().is_some_and(|d| d % 2 == 0))
            {
                guards.push(Constraint::non_negative(base.as_ref().clone()));
            }
            structural_guards(base, guards);
            structural_guards(exponent, guards);
        }
        Expr::Func(FuncKind::Sqrt, args) => {
            if let [argument] = args.as_slice()
                && !argument.free_symbols().is_empty()
            {
                guards.push(Constraint::non_negative(argument.clone()));
                guards.push(Constraint::non_zero(Expr::func(
                    FuncKind::Sqrt,
                    vec![argument.clone()],
                )));
            }
            for argument in args {
                structural_guards(argument, guards);
            }
        }
        Expr::Func(kind, args) => {
            if matches!(
                kind,
                FuncKind::Acoth | FuncKind::Atanh | FuncKind::Acosh | FuncKind::Asech
            ) && args.first().is_some_and(|a| !a.free_symbols().is_empty())
            {
                push_function_guards(*kind, args, guards);
            }
            for argument in args {
                structural_guards(argument, guards);
            }
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                structural_guards(item, guards);
            }
        }
        _ => {}
    }
}

fn is_negative(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(v) if v.is_negative())
        || matches!(expr, Expr::Rat(v) if v.is_negative())
}

pub(crate) fn provably_positive(expr: &Expr) -> bool {
    if matches!(expr, Expr::Const(MathConst::E | MathConst::Pi)) {
        return true;
    }
    crate::canon::surd::QuadSurd::try_from_expr(expr)
        .ok()
        .flatten()
        .and_then(|value| value.sign_real().ok())
        == Some(std::cmp::Ordering::Greater)
}
