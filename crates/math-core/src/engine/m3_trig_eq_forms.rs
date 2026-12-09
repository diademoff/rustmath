//! Recognition and reduction of elementary trigonometric equations.
//!
//! Supported shapes: basic `f(u) = a`, quadratic `A f(u)^2 + B f(u) + C = 0`,
//! homogeneous `a sin(u) + b cos(u) = 0`, auxiliary-angle
//! `a sin(u) + b cos(u) = c`, and the corresponding empty-solution cases.
//! `u` is always a non-zero rational linear function of the target variable.

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::canon_expand;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

pub(crate) const TRIG_KINDS: [FuncKind; 4] =
    [FuncKind::Sin, FuncKind::Cos, FuncKind::Tan, FuncKind::Cot];

fn is_trig(kind: FuncKind) -> bool {
    TRIG_KINDS.contains(&kind)
}

fn bounded(kind: FuncKind) -> bool {
    matches!(kind, FuncKind::Sin | FuncKind::Cos)
}

/// Classified trigonometric equation shape.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum TrigEqForm {
    Basic {
        func: FuncKind,
        k: Rat,
        b: Expr,
        value: QuadSurd,
    },
    Quadratic {
        func: FuncKind,
        k: Rat,
        b: Expr,
        a: Rat,
        linear: Rat,
        constant: Rat,
        argument: Expr,
    },
    Homogeneous {
        k: Rat,
        b: Expr,
        a: QuadSurd,
        cosine: QuadSurd,
    },
    Auxiliary {
        k: Rat,
        b: Expr,
        a: QuadSurd,
        cosine: QuadSurd,
        constant: QuadSurd,
    },
    FactoredProduct {
        k: Rat,
        b: Expr,
        branches: Vec<(FuncKind, QuadSurd)>,
    },
    LinearFamilies {
        families: Vec<(Expr, Expr)>,
    },
    NoSolution,
}

impl TrigEqForm {
    /// Rule id that owns this shape, so each derivation gets its own text.
    pub(crate) fn rule_name(&self) -> &'static str {
        match self {
            Self::Basic { .. } | Self::LinearFamilies { .. } => "trig_eq_basic",
            Self::Quadratic { .. } | Self::FactoredProduct { .. } => "trig_eq_quadratic",
            Self::Homogeneous { .. } => "trig_eq_homogeneous",
            Self::Auxiliary { .. } => "trig_eq_auxiliary",
            Self::NoSolution => "trig_eq_no_solution",
        }
    }
}

/// Classifies a trigonometric equation, or returns `None` when unsupported.
pub(crate) fn classify(problem: &Expr, var: &SymbolId) -> Option<TrigEqForm> {
    let Expr::Rel(RelOp::Eq, _, _) = problem else {
        return None;
    };
    let residual = crate::engine::poly_extract::equation_residual(problem)?;
    if !pure_trig(&residual, var, false) {
        return None;
    }
    let expanded = canon_expand(&residual).ok()?;
    if let Some(form) = from_expanded(&expanded, var) {
        return Some(form);
    }
    if let Some(rewritten) = pythagorean(&expanded, var)
        && let Some(form) = from_expanded(&canon_expand(&rewritten).ok()?, var)
    {
        return Some(form);
    }
    super::m3_trig_eq_double::classify_double_angle(&expanded, var)
        .or_else(|| super::m3_trig_eq_equal::classify_equal_trig(&expanded, var))
}

pub(super) fn from_expanded(expanded: &Expr, var: &SymbolId) -> Option<TrigEqForm> {
    for func in TRIG_KINDS {
        let Some(poly) = poly_in_function(expanded, func) else {
            continue;
        };
        let (k, b) = linear_argument(&poly.argument, var)?;
        if poly.quadratic.is_zero() {
            if poly.linear.is_zero() {
                continue;
            }
            let value = zero()
                .checked_sub(&poly.constant)
                .ok()?
                .checked_div(&poly.linear)
                .ok()?;
            if bounded(func) && !within_unit(&value) {
                return Some(TrigEqForm::NoSolution);
            }
            return Some(TrigEqForm::Basic { func, k, b, value });
        }
        return Some(TrigEqForm::Quadratic {
            func,
            k,
            b,
            a: rational(&poly.quadratic)?,
            linear: rational(&poly.linear)?,
            constant: rational(&poly.constant)?,
            argument: poly.argument,
        });
    }
    let (sine, cosine, constant, argument) = sin_cos_poly(expanded)?;
    let (k, b) = linear_argument(&argument, var)?;
    if sine.is_zero() || cosine.is_zero() {
        return None;
    }
    if constant.is_zero() {
        return Some(TrigEqForm::Homogeneous {
            k,
            b,
            a: sine,
            cosine,
        });
    }
    let radius = sine
        .checked_mul(&sine)
        .ok()?
        .checked_add(&cosine.checked_mul(&cosine).ok()?)
        .ok()?;
    let c_sq = constant.checked_mul(&constant).ok()?;
    if c_sq.cmp_real(&radius).ok()? == core::cmp::Ordering::Greater {
        return Some(TrigEqForm::NoSolution);
    }
    Some(TrigEqForm::Auxiliary {
        k,
        b,
        a: sine,
        cosine,
        constant,
    })
}

struct FunctionPoly {
    quadratic: QuadSurd,
    linear: QuadSurd,
    constant: QuadSurd,
    argument: Expr,
}

fn poly_in_function(expanded: &Expr, func: FuncKind) -> Option<FunctionPoly> {
    let (mut quadratic, mut linear, mut constant) = (zero(), zero(), zero());
    let mut argument: Option<Expr> = None;
    let mut seen = false;
    for term in flatten_add(expanded) {
        let (coefficient, core) = split_coefficient(&term);
        if core.free_symbols().is_empty() {
            constant = constant.checked_add(&surd_of(&term)?).ok()?;
            continue;
        }
        let (arg, degree) = function_power(&core, func)?;
        if argument.as_ref().is_some_and(|existing| *existing != arg) {
            return None;
        }
        argument.get_or_insert(arg);
        seen = true;
        if degree == 2 {
            quadratic = quadratic.checked_add(&coefficient).ok()?;
        } else {
            linear = linear.checked_add(&coefficient).ok()?;
        }
    }
    seen.then_some(FunctionPoly {
        quadratic,
        linear,
        constant,
        argument: argument?,
    })
}

fn sin_cos_poly(expanded: &Expr) -> Option<(QuadSurd, QuadSurd, QuadSurd, Expr)> {
    let (mut sine, mut cosine, mut constant) = (zero(), zero(), zero());
    let mut argument: Option<Expr> = None;
    let mut seen = false;
    for term in flatten_add(expanded) {
        let (coefficient, core) = split_coefficient(&term);
        if core.free_symbols().is_empty() {
            constant = constant.checked_add(&surd_of(&term)?).ok()?;
            continue;
        }
        let Expr::Func(kind, args) = &core else {
            return None;
        };
        let [arg] = args.as_slice() else {
            return None;
        };
        if argument.as_ref().is_some_and(|existing| existing != arg) {
            return None;
        }
        argument.get_or_insert_with(|| arg.clone());
        match kind {
            FuncKind::Sin => sine = sine.checked_add(&coefficient).ok()?,
            FuncKind::Cos => cosine = cosine.checked_add(&coefficient).ok()?,
            _ => return None,
        }
        seen = true;
    }
    seen.then_some((sine, cosine, constant, argument?))
}

fn function_power(core: &Expr, func: FuncKind) -> Option<(Expr, u8)> {
    if let Some(arg) = function_argument(core, func) {
        return Some((arg.clone(), 1));
    }
    if let Expr::Pow(base, exponent) = core
        && exponent.as_ref() == &Expr::int(2)
        && let Some(arg) = function_argument(base, func)
    {
        return Some((arg.clone(), 2));
    }
    if let Expr::Mul(items) = core
        && items.len() == 2
        && let (Some(first), Some(second)) = (
            function_argument(&items[0], func),
            function_argument(&items[1], func),
        )
        && first == second
    {
        return Some((first.clone(), 2));
    }
    None
}

fn function_argument(expr: &Expr, func: FuncKind) -> Option<&Expr> {
    let Expr::Func(kind, args) = expr else {
        return None;
    };
    let [argument] = args.as_slice() else {
        return None;
    };
    (*kind == func).then_some(argument)
}

/// Rewrites `sin^2(u)` through `1 - cos^2(u)` (or the cosine mirror).
pub(super) fn pythagorean(expanded: &Expr, var: &SymbolId) -> Option<Expr> {
    for (squared, other) in [
        (FuncKind::Sin, FuncKind::Cos),
        (FuncKind::Cos, FuncKind::Sin),
    ] {
        let mut rewritten = Vec::new();
        let mut changed = false;
        for term in flatten_add(expanded) {
            let (coefficient, core) = split_coefficient(&term);
            let Some((arg, 2)) = function_power(&core, squared) else {
                rewritten.push(term);
                continue;
            };
            if linear_argument(&arg, var).is_none() {
                rewritten.push(term);
                continue;
            }
            let scale = coefficient.to_expr();
            let square = Expr::pow(Expr::func(other, vec![arg]), Expr::int(2));
            rewritten.push(Expr::add(vec![
                scale.clone(),
                Expr::mul(vec![Expr::int(-1), scale, square]),
            ]));
            changed = true;
        }
        if changed {
            return Some(Expr::add(rewritten));
        }
    }
    None
}

/// True when every occurrence of `var` sits inside a supported trig call.
fn pure_trig(expr: &Expr, var: &SymbolId, inside: bool) -> bool {
    match expr {
        Expr::Symbol(name) => name != var || inside,
        Expr::Pow(base, exponent) => {
            !exponent.free_symbols().contains(var) && pure_trig(base, var, inside)
        }
        Expr::Func(kind, args) => {
            let trig = is_trig(*kind);
            if !trig && args.iter().any(|arg| arg.free_symbols().contains(var)) {
                return false;
            }
            args.iter().all(|arg| pure_trig(arg, var, inside || trig))
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().all(|item| pure_trig(item, var, inside))
        }
        Expr::Rel(_, left, right) => pure_trig(left, var, inside) && pure_trig(right, var, inside),
        _ => true,
    }
}

/// Extracts `u = k*x + b` with a non-zero rational `k`.
pub(crate) fn linear_argument(expr: &Expr, var: &SymbolId) -> Option<(Rat, Expr)> {
    let expanded = canon_expand(expr).ok()?;
    let mut slope = Rat::zero();
    let mut constants = Vec::new();
    for term in flatten_add(&expanded) {
        let (coefficient, core) = split_coefficient(&term);
        if core == Expr::Symbol(var.clone()) {
            slope = slope.checked_add(&rational(&coefficient)?).ok()?;
        } else if core.free_symbols().contains(var) {
            return None;
        } else {
            constants.push(term);
        }
    }
    if slope.is_zero() {
        return None;
    }
    let constant = if constants.is_empty() {
        Expr::int(0)
    } else {
        canon(&Expr::add(constants)).ok()?
    };
    Some((slope, constant))
}

pub(super) fn split_coefficient(term: &Expr) -> (QuadSurd, Expr) {
    let Expr::Mul(items) = term else {
        return match surd_of(term) {
            Some(value) => (value, Expr::int(1)),
            None => (one(), term.clone()),
        };
    };
    let mut coefficient = one();
    let mut core = Vec::new();
    for item in items {
        match surd_of(item) {
            Some(value) => coefficient = coefficient.checked_mul(&value).unwrap_or(coefficient),
            None => core.push(item.clone()),
        }
    }
    let core = match core.len() {
        0 => Expr::int(1),
        1 => core.remove(0),
        _ => Expr::mul(core),
    };
    (coefficient, core)
}

pub(super) fn surd_of(expr: &Expr) -> Option<QuadSurd> {
    QuadSurd::try_from_expr(&canon(expr).ok()?).ok().flatten()
}

pub(super) fn rational(value: &QuadSurd) -> Option<Rat> {
    value.b().is_zero().then(|| value.a().clone())
}

pub(super) fn within_unit(value: &QuadSurd) -> bool {
    let one = one();
    let below = one.checked_sub(value).ok().and_then(|v| v.sign_real().ok());
    let above = one.checked_add(value).ok().and_then(|v| v.sign_real().ok());
    let ok = |order: Option<core::cmp::Ordering>| {
        matches!(
            order,
            Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)
        )
    };
    ok(below) && ok(above)
}

pub(super) fn flatten_add(expr: &Expr) -> Vec<Expr> {
    match expr {
        Expr::Add(items) => items.iter().flat_map(flatten_add).collect(),
        other => vec![other.clone()],
    }
}

fn zero() -> QuadSurd {
    QuadSurd::from_rat(&Rat::zero())
}

fn one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::one())
}
