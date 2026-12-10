//! LIATE integration by parts and cyclic exponential-trig pairs.
use super::deriv_rules;
use super::integrate::MAX_INTEGRATION_DEPTH;
use super::integrate_trig;
use crate::ast::{Expr, FuncKind, MAX_EXPR_NODES, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::{NumError, Rat};
use crate::poly::unipoly::UniPoly;
use std::collections::BTreeMap;
/// Hard cap on recursive by-parts nesting (tighter than `MAX_INTEGRATION_DEPTH` to bound tree blowup).
const MAX_PARTS_DEPTH: usize = 6;
/// LIATE by-parts split and its first expansion.
#[derive(Clone, Debug)]
pub(crate) struct Plan {
    pub(crate) u: Expr,
    pub(crate) dv: Expr,
    pub(crate) v: Expr,
    pub(crate) du: Expr,
    pub(crate) product: Expr,
    pub(crate) expansion: Expr,
    pub(crate) tail: Expr,
    pub(crate) result: Expr,
}
/// Integrates by parts, cyclic pairs, or elementary trigonometric powers.
pub(crate) fn integrate(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<Expr>, Unsupported> {
    if depth >= MAX_INTEGRATION_DEPTH || expr.node_count() > MAX_EXPR_NODES {
        return Ok(None);
    }
    let expr = &merge_powers(expr)?;
    if let Some((constants, core)) = split_constants(expr, var)
        && core != *expr
    {
        let Some(inner) = integrate(&core, var, depth)? else {
            return Ok(None);
        };
        let mut factors = constants;
        factors.push(inner);
        return Ok(Some(canon(&Expr::mul(factors))?));
    }
    // A same-frequency sine-cosine pair is a genuine cyclic by-parts case.
    if let Some(value) = integrate_trig::self_cyclic(expr, var)? {
        return Ok(Some(value));
    }
    if let Some(value) = integrate_trig::integrate(expr, var)? {
        return Ok(Some(value));
    }
    if let Some(value) = cyclic(expr, var)? {
        return Ok(Some(value));
    }
    by_parts(expr, var, depth)
}
/// True when a constant factor must be pulled out before the LIATE plan applies.
pub(crate) fn has_constant_factor(expr: &Expr, var: &SymbolId) -> bool {
    split_constants(expr, var).is_some_and(|(_, core)| core != *expr)
}
pub(crate) fn plan_parts(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<Plan>, Unsupported> {
    if depth >= MAX_PARTS_DEPTH {
        return Ok(None);
    }
    let factors = factors(expr);
    let (chosen, rest) = select(&factors, var);
    let Some(chosen) = chosen else {
        return Ok(None);
    };
    let dv = if rest.is_empty() {
        Expr::int(1)
    } else {
        Expr::mul(rest)
    };
    if skip_parts_choice(&chosen, &dv, var) {
        return Ok(None);
    }
    let Some(v) = super::integrate::basic(&dv, var, depth + 1)? else {
        return Ok(None);
    };
    let (du, _) = deriv_rules::differentiate(&chosen, var)?;
    let product = merge_powers(&Expr::mul(vec![v.clone(), du.clone()]))?;
    if product.node_count() > MAX_EXPR_NODES {
        return Ok(None);
    }
    let expansion = Expr::add(vec![
        Expr::mul(vec![chosen.clone(), v.clone()]),
        Expr::mul(vec![
            Expr::int(-1),
            Expr::integral(product.clone(), Some(var.clone()), None),
        ]),
    ]);
    let Some(tail) = super::integrate::basic(&product, var, depth + 1)? else {
        return Ok(None);
    };
    let result = canon(&Expr::add(vec![
        Expr::mul(vec![chosen.clone(), v.clone()]),
        Expr::mul(vec![Expr::int(-1), tail.clone()]),
    ]))?;
    Ok(Some(Plan {
        u: chosen,
        dv,
        v,
        du,
        product,
        expansion,
        tail,
        result,
    }))
}
fn skip_parts_choice(chosen: &Expr, dv: &Expr, var: &SymbolId) -> bool {
    let non_poly_add = |node: &Expr| {
        matches!(node, Expr::Add(_)) && UniPoly::from_expr(node, var).ok().flatten().is_none()
    };
    if matches!(dv, Expr::Add(_))
        || matches!(dv, Expr::Mul(items) if items.iter().any(|i| matches!(i, Expr::Add(_))))
        || non_poly_add(chosen)
        || matches!(chosen, Expr::Pow(base, _) if non_poly_add(base))
    {
        return true;
    }
    rank(chosen, var) == 2
        && crate::poly::rational::extract_rational(dv, var)
            .ok()
            .flatten()
            .is_some()
}

fn by_parts(expr: &Expr, var: &SymbolId, depth: usize) -> Result<Option<Expr>, Unsupported> {
    Ok(plan_parts(expr, var, depth)?.map(|plan| plan.result))
}
fn split_constants(expr: &Expr, var: &SymbolId) -> Option<(Vec<Expr>, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut constants = Vec::new();
    let mut variable = Vec::new();
    for item in items {
        if item.free_symbols().contains(var) {
            variable.push(item.clone());
        } else {
            constants.push(item.clone());
        }
    }
    if constants.is_empty() || variable.is_empty() {
        return None;
    }
    let core = if variable.len() == 1 {
        variable.remove(0)
    } else {
        Expr::mul(variable)
    };
    Some((constants, core))
}
fn select(factors: &[Expr], var: &SymbolId) -> (Option<Expr>, Vec<Expr>) {
    if factors.len() == 1 {
        return if rank(&factors[0], var) <= 1 {
            (Some(factors[0].clone()), Vec::new())
        } else {
            (None, Vec::new())
        };
    }
    let mut best = None;
    for (index, factor) in factors.iter().enumerate() {
        let value = rank(factor, var);
        if best.is_none_or(|(_, best_rank)| value < best_rank) {
            best = Some((index, value));
        }
    }
    let Some((index, value)) = best else {
        return (None, Vec::new());
    };
    if value > 4 {
        return (None, Vec::new());
    }
    let mut rest = factors.to_vec();
    let chosen = rest.remove(index);
    (Some(chosen), rest)
}
fn rank(expr: &Expr, var: &SymbolId) -> u8 {
    if contains_any(expr, &[FuncKind::Ln, FuncKind::Log10, FuncKind::Log]) {
        return 0;
    }
    if contains_any(
        expr,
        &[
            FuncKind::Asin,
            FuncKind::Acos,
            FuncKind::Atan,
            FuncKind::Acot,
            FuncKind::Asec,
            FuncKind::Acsc,
        ],
    ) {
        return 1;
    }
    if UniPoly::from_expr(expr, var)
        .ok()
        .flatten()
        .is_some_and(|poly| poly.degree().is_some_and(|degree| degree > 0))
    {
        return 2;
    }
    if contains_any(
        expr,
        &[
            FuncKind::Sin,
            FuncKind::Cos,
            FuncKind::Tan,
            FuncKind::Cot,
            FuncKind::Sec,
            FuncKind::Csc,
            FuncKind::Sinh,
            FuncKind::Cosh,
            FuncKind::Tanh,
        ],
    ) {
        return 3;
    }
    if is_exponential(expr, var) {
        return 4;
    }
    5
}
fn contains_any(expr: &Expr, kinds: &[FuncKind]) -> bool {
    match expr {
        Expr::Func(kind, args) => {
            kinds.contains(kind) || args.iter().any(|arg| contains_any(arg, kinds))
        }
        Expr::Pow(base, exponent) => contains_any(base, kinds) || contains_any(exponent, kinds),
        Expr::Mul(items) | Expr::Add(items) => items.iter().any(|item| contains_any(item, kinds)),
        _ => false,
    }
}
fn is_exponential(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(base, exponent) => {
            (*base.as_ref() == Expr::Const(MathConst::E) || !base.free_symbols().contains(var))
                && exponent.free_symbols().contains(var)
        }
        _ => false,
    }
}
pub(crate) fn cyclic(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    integrate_trig::cyclic(expr, var)
}
/// Merges integer powers of identical bases so `x^2 * x^(-1)` becomes `x`.
pub(crate) fn merge_powers(expr: &Expr) -> Result<Expr, Unsupported> {
    let expandable_pow = matches!(
        expr,
        Expr::Pow(base, exp)
            if matches!(base.as_ref(), Expr::Mul(_))
                && matches!(exp.as_ref(), Expr::Int(v) if v.is_negative())
    );
    if !matches!(expr, Expr::Mul(_)) && !expandable_pow {
        return Ok(expr.clone());
    }
    let mut flat = Vec::new();
    flatten_factors(expr, &mut flat);
    let mut acc = Accum::new();
    for item in &flat {
        acc.add(item)?;
    }
    acc.finish()
}
struct Accum {
    coefficient: Rat,
    powers: BTreeMap<Expr, Rat>,
    others: Vec<Expr>,
}
impl Accum {
    fn new() -> Self {
        Self {
            coefficient: Rat::one(),
            powers: BTreeMap::new(),
            others: Vec::new(),
        }
    }
    fn add(&mut self, item: &Expr) -> Result<(), Unsupported> {
        match item {
            Expr::Int(value) => {
                self.scale(&Rat::from_int(value.clone()))?;
            }
            Expr::Rat(value) => self.scale(value)?,
            Expr::Pow(base, exponent) => match exponent.as_ref() {
                Expr::Int(value) if as_rat(base).is_some() => {
                    let Some(power) = value.to_i64().and_then(|raw| i32::try_from(raw).ok()) else {
                        self.others.push(item.clone());
                        return Ok(());
                    };
                    let factor = as_rat(base)
                        .ok_or(Unsupported::OutOfScope("expression_budget_exceeded"))?
                        .checked_pow(power)
                        .map_err(num)?;
                    self.scale(&factor)?;
                }
                other if as_rat(other).is_some() && as_rat(base).is_none() => {
                    let delta = as_rat(other)
                        .ok_or(Unsupported::OutOfScope("expression_budget_exceeded"))?;
                    self.power(base.as_ref().clone(), &delta)?;
                }
                _ => self.others.push(item.clone()),
            },
            Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 && as_rat(&args[0]).is_none() => {
                let half = Rat::new(crate::num::Int::from_i64(1), crate::num::Int::from_i64(2))
                    .map_err(num)?;
                self.power(args[0].clone(), &half)?;
            }
            Expr::Func(FuncKind::Root, args) if args.len() == 2 && as_rat(&args[1]).is_none() => {
                if let Some(deg) = as_rat(&args[0])
                    .filter(|r| r.is_integer() && r.is_positive())
                    .and_then(|r| r.numer().to_i64())
                    .filter(|&d| d >= 2)
                {
                    let exp =
                        Rat::new(crate::num::Int::from_i64(1), crate::num::Int::from_i64(deg))
                            .map_err(num)?;
                    self.power(args[1].clone(), &exp)?;
                } else {
                    self.power(item.clone(), &Rat::one())?;
                }
            }
            Expr::Symbol(_) | Expr::Func(_, _) | Expr::Const(_) => {
                self.power(item.clone(), &Rat::one())?;
            }
            _ => self.others.push(item.clone()),
        }
        Ok(())
    }
    fn scale(&mut self, factor: &Rat) -> Result<(), Unsupported> {
        self.coefficient = self.coefficient.checked_mul(factor).map_err(num)?;
        Ok(())
    }
    fn power(&mut self, base: Expr, delta: &Rat) -> Result<(), Unsupported> {
        let slot = self.powers.entry(base).or_insert_with(Rat::zero);
        *slot = slot.checked_add(delta).map_err(num)?;
        Ok(())
    }
    fn finish(self) -> Result<Expr, Unsupported> {
        let mut output = self.others;
        for (base, power) in self.powers {
            if power.is_zero() {
                continue;
            }
            if power.is_one() {
                output.push(base);
            } else {
                output.push(Expr::pow(base, rat_to_expr(&power)));
            }
        }
        if !self.coefficient.is_one() || output.is_empty() {
            output.push(rat_to_expr(&self.coefficient));
        }
        Ok(if output.len() == 1 {
            output.remove(0)
        } else {
            Expr::mul(output)
        })
    }
}
fn factors(expr: &Expr) -> Vec<Expr> {
    match expr {
        Expr::Mul(items) => items.clone(),
        other => vec![other.clone()],
    }
}
/// Collects the leaves of a nested product, preserving associativity.
fn flatten_factors(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_factors(item, out);
            }
        }
        Expr::Pow(base, exponent) if matches!(exponent.as_ref(), Expr::Int(value) if value.is_negative()) => {
            if let Expr::Mul(items) = base.as_ref() {
                for item in items {
                    flatten_factors(&Expr::pow(item.clone(), exponent.as_ref().clone()), out);
                }
            } else if let Expr::Pow(inner, inner_exp) = base.as_ref()
                && let (Expr::Int(e1), Expr::Int(e2)) = (inner_exp.as_ref(), exponent.as_ref())
                && let (Some(a), Some(b)) = (e1.to_i64(), e2.to_i64())
                && let Some(prod) = a.checked_mul(b)
            {
                out.push(Expr::pow(inner.as_ref().clone(), Expr::int(prod)));
            } else {
                out.push(expr.clone());
            }
        }
        other => out.push(other.clone()),
    }
}
fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
