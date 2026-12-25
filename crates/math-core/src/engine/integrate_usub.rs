//! Extended `u`-substitution helpers: denominator factoring, proportional &
//! power-residue derivative division, trig-reciprocal matching, and affine-power
//! back-replacement (`u = a*x^k + b`).

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

/// Rewrites `(a*b)^(-n)`, factors common `x` out of negative-power sums such as
/// `(x*ln(x) + 2*x)^(-1)`, and splits constant shifts out of `e^(u + c)`.
pub(super) fn prepare_body(expr: &Expr, var: &SymbolId) -> Result<Expr, Unsupported> {
    let split = split_exp_shift(expr, var);
    let factored = factor_neg_power_sums(&split, var);
    canon(&flatten_negative_powers(&factored))
}

/// Rewrites `(a*b)^(-n)` into `a^(-n)*b^(-n)` so factor division can see the pieces.
pub(super) fn flatten_negative_powers(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(base, exponent) => {
            let exponent = flatten_negative_powers(exponent);
            if let Expr::Mul(items) = base.as_ref()
                && as_rat(&exponent).is_some_and(|v| v.is_integer() && v.is_negative())
            {
                return Expr::mul(
                    items
                        .iter()
                        .map(|item| Expr::pow(flatten_negative_powers(item), exponent.clone()))
                        .collect(),
                );
            }
            Expr::pow(flatten_negative_powers(base), exponent)
        }
        Expr::Mul(items) => Expr::mul(items.iter().map(flatten_negative_powers).collect()),
        Expr::Add(items) => Expr::add(items.iter().map(flatten_negative_powers).collect()),
        Expr::Func(kind, args) => {
            Expr::func(*kind, args.iter().map(flatten_negative_powers).collect())
        }
        other => other.clone(),
    }
}

fn split_exp_shift(expr: &Expr, var: &SymbolId) -> Expr {
    match expr {
        Expr::Pow(base, exp) if matches!(base.as_ref(), Expr::Const(MathConst::E)) => {
            if let Expr::Add(terms) = exp.as_ref() {
                let mut const_terms = Vec::new();
                let mut var_terms = Vec::new();
                for t in terms {
                    if t.free_symbols().contains(var) {
                        var_terms.push(t.clone());
                    } else {
                        const_terms.push(t.clone());
                    }
                }
                if !const_terms.is_empty() && !var_terms.is_empty() {
                    let c_exp = Expr::pow(Expr::Const(MathConst::E), Expr::add(const_terms));
                    let v_exp = Expr::pow(Expr::Const(MathConst::E), Expr::add(var_terms));
                    return Expr::mul(vec![c_exp, v_exp]);
                }
            }
            expr.clone()
        }
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| split_exp_shift(i, var)).collect()),
        other => other.clone(),
    }
}

fn factor_neg_power_sums(expr: &Expr, var: &SymbolId) -> Expr {
    match expr {
        Expr::Pow(base, exp) if as_rat(exp).is_some_and(|v| v.is_integer() && v.is_negative()) => {
            if let Some((common, rest)) = extract_common_var_factor(base, var) {
                return Expr::mul(vec![
                    Expr::pow(common, exp.as_ref().clone()),
                    Expr::pow(rest, exp.as_ref().clone()),
                ]);
            }
            expr.clone()
        }
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| factor_neg_power_sums(i, var))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn extract_common_var_factor(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let Expr::Add(terms) = expr else {
        return None;
    };
    if terms.len() < 2 {
        return None;
    }
    let sym = Expr::Symbol(var.clone());
    let mut reduced = Vec::with_capacity(terms.len());
    for term in terms {
        if term == &sym {
            reduced.push(Expr::int(1));
        } else if let Expr::Mul(factors) = term
            && let Some(pos) = factors.iter().position(|f| f == &sym)
        {
            let mut copy = factors.clone();
            copy.remove(pos);
            reduced.push(if copy.len() == 1 {
                copy.remove(0)
            } else {
                Expr::mul(copy)
            });
        } else {
            return None;
        }
    }
    Some((sym, Expr::add(reduced)))
}

/// Divides `body` by `derivative`, matching exact factors, trig reciprocals,
/// proportional polynomials (`x + 1` vs `2*x + 2`), and higher powers of a base.
pub(super) fn divide_by_derivative(body: &Expr, derivative: &Expr, var: &SymbolId) -> Option<Expr> {
    let mut remaining = flat_factors(body);
    let mut cores = Vec::new();
    let mut divisor = Vec::new();
    for factor in flat_factors(derivative) {
        if factor.free_symbols().contains(var) {
            cores.push(factor);
        } else {
            divisor.push(factor);
        }
    }
    if cores.len() > 2 {
        return None;
    }
    for core in cores {
        if !cancel_one_factor(&mut remaining, &core, var) {
            return None;
        }
    }
    for factor in divisor {
        remaining.push(Expr::pow(factor, Expr::int(-1)));
    }
    Some(if remaining.is_empty() {
        Expr::int(1)
    } else {
        Expr::mul(remaining)
    })
}

fn cancel_one_factor(remaining: &mut Vec<Expr>, core: &Expr, var: &SymbolId) -> bool {
    if let Some(pos) = remaining
        .iter()
        .position(|f| f == core || trig_equiv_factor(f, core))
    {
        remaining.remove(pos);
        return true;
    }
    for (idx, factor) in remaining.iter().enumerate() {
        if let Some(ratio) = constant_ratio(factor, core, var) {
            remaining.remove(idx);
            if !ratio.is_one() {
                remaining.push(rat_to_expr(&ratio));
            }
            return true;
        }
    }
    let (core_base, core_exp) = base_and_rat_exp(core);
    if let Some(core_p) = core_exp {
        for (idx, factor) in remaining.iter().enumerate() {
            let (f_base, f_exp) = base_and_rat_exp(factor);
            if f_base == core_base
                && let Some(f_p) = f_exp
                && let Ok(diff) = f_p.checked_sub(&core_p)
            {
                remaining.remove(idx);
                if !diff.is_zero() {
                    remaining.push(Expr::pow(core_base, rat_to_expr(&diff)));
                }
                return true;
            }
        }
    }
    false
}

fn trig_equiv_factor(a: &Expr, b: &Expr) -> bool {
    normalize_trig_factor(a) == normalize_trig_factor(b)
}

fn normalize_trig_factor(expr: &Expr) -> Expr {
    if let Expr::Pow(base, exp) = expr
        && let Expr::Func(kind, args) = base.as_ref()
        && args.len() == 1
        && let Some(p) = as_rat(exp)
    {
        let mapped = match kind {
            FuncKind::Sec => Some((FuncKind::Cos, p.neg_val())),
            FuncKind::Csc => Some((FuncKind::Sin, p.neg_val())),
            FuncKind::Sech => Some((FuncKind::Cosh, p.neg_val())),
            FuncKind::Csch => Some((FuncKind::Sinh, p.neg_val())),
            _ => None,
        };
        if let Some((target, next_p)) = mapped {
            return Expr::pow(Expr::func(target, args.clone()), rat_to_expr(&next_p));
        }
    }
    expr.clone()
}

/// Returns `c` when `factor == c * core` for a nonzero rational constant `c`.
fn constant_ratio(factor: &Expr, core: &Expr, var: &SymbolId) -> Option<Rat> {
    if let (Expr::Pow(bf, ef), Expr::Pow(bc, ec)) = (factor, core)
        && ef == ec
        && as_rat(ef) == Some(Rat::from_i64(-1))
        && let Some(base_ratio) = constant_ratio(bf, bc, var)
    {
        return base_ratio.checked_recip().ok();
    }
    if let (Ok(Some(pf)), Ok(Some(pc))) = (
        UniPoly::from_expr(factor, var),
        UniPoly::from_expr(core, var),
    ) {
        return unipoly_ratio(&pf, &pc);
    }
    if let (Ok(Some(pf)), Ok(Some(pc))) = (MultiPoly::from_expr(factor), MultiPoly::from_expr(core))
    {
        return multipoly_ratio(&pf, &pc);
    }
    linear_expr_ratio(factor, core)
}

fn linear_expr_ratio(factor: &Expr, core: &Expr) -> Option<Rat> {
    let mut a = split_scaled_terms(factor);
    let mut b = split_scaled_terms(core);
    if a.is_empty() || a.len() != b.len() {
        return None;
    }
    a.sort_by(|l, r| l.1.cmp(&r.1));
    b.sort_by(|l, r| l.1.cmp(&r.1));
    let mut ratio: Option<Rat> = None;
    for ((ca, ta), (cb, tb)) in a.iter().zip(&b) {
        if ta != tb || cb.is_zero() {
            return None;
        }
        let r = ca.checked_div(cb).ok()?;
        if r.is_zero() {
            return None;
        }
        match &ratio {
            None => ratio = Some(r),
            Some(prev) if *prev != r => return None,
            _ => {}
        }
    }
    ratio
}

fn split_scaled_terms(expr: &Expr) -> Vec<(Rat, Expr)> {
    let items = match expr {
        Expr::Add(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    items
        .iter()
        .map(|term| {
            let mut coeff = Rat::one();
            let mut rest = Vec::new();
            for f in flat_factors(term) {
                if let Some(r) = as_rat(&f) {
                    coeff = coeff.checked_mul(&r).unwrap_or(coeff);
                } else {
                    rest.push(f);
                }
            }
            let atom = match rest.len() {
                0 => Expr::int(1),
                1 => rest.remove(0),
                _ => Expr::mul(rest),
            };
            (coeff, atom)
        })
        .collect()
}

fn unipoly_ratio(a: &UniPoly, b: &UniPoly) -> Option<Rat> {
    if a.is_zero() || b.is_zero() || a.degree() != b.degree() {
        return None;
    }
    let ratio = a.leading_coeff()?.checked_div(b.leading_coeff()?).ok()?;
    let scaled = b.checked_scale(&ratio).ok()?;
    (scaled == *a).then_some(ratio)
}

fn multipoly_ratio(a: &MultiPoly, b: &MultiPoly) -> Option<Rat> {
    if a.is_zero() || b.is_zero() || a.terms().len() != b.terms().len() {
        return None;
    }
    let (first_mon, first_b) = b.terms().iter().next()?;
    let first_a = a.terms().get(first_mon)?;
    let ratio = first_a.checked_div(first_b).ok()?;
    let scaled = b.checked_scale(&ratio).ok()?;
    (scaled == *a).then_some(ratio)
}

fn base_and_rat_exp(expr: &Expr) -> (Expr, Option<Rat>) {
    match expr {
        Expr::Pow(base, exp) => {
            if let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
                && args.len() == 1
                && let Some(p) = as_rat(exp)
                && let Ok(half) = Rat::new(Int::from_i64(1), Int::from_i64(2))
                && let Ok(prod) = p.checked_mul(&half)
            {
                return (args[0].clone(), Some(prod));
            }
            (base.as_ref().clone(), as_rat(exp))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => (
            args[0].clone(),
            Rat::new(Int::from_i64(1), Int::from_i64(2)).ok(),
        ),
        other => (other.clone(), Some(Rat::one())),
    }
}

fn flat_factors(expr: &Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    push_factors(expr, &mut out);
    out
}

fn push_factors(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                push_factors(item, out);
            }
        }
        other => out.push(other.clone()),
    }
}

/// Substitutes remaining powers `x^(m*k)` using `x^k = (u - b)/a` when
/// `candidate` is `a*x^k + b` (`k >= 1`).
pub(super) fn replace_affine_power(
    expr: &Expr,
    candidate: &Expr,
    var: &SymbolId,
    u_sym: &Expr,
) -> Option<Expr> {
    let (a, b, k) = extract_affine_power(candidate, var)?;
    let inv_a = a.checked_recip().ok()?;
    let x_k_expr = if b.is_zero() {
        Expr::mul(vec![rat_to_expr(&inv_a), u_sym.clone()])
    } else {
        Expr::mul(vec![
            rat_to_expr(&inv_a),
            Expr::add(vec![u_sym.clone(), rat_to_expr(&b.neg_val())]),
        ])
    };
    let replaced = subst_var_power(expr, var, k, &x_k_expr)?;
    let simplified = canon(&replaced).ok()?;
    (!simplified.free_symbols().contains(var)).then_some(simplified)
}

fn extract_affine_power(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, usize)> {
    let poly = UniPoly::from_expr(expr, var).ok()??;
    let deg = poly.degree()?;
    if deg == 0 || deg > 4 {
        return None;
    }
    for i in 1..deg {
        if !poly.coeff(i).is_zero() {
            return None;
        }
    }
    let a = poly.coeff(deg);
    if a.is_zero() {
        return None;
    }
    Some((a, poly.coeff(0), deg))
}

fn subst_var_power(expr: &Expr, var: &SymbolId, k: usize, replacement: &Expr) -> Option<Expr> {
    match expr {
        Expr::Symbol(s) if s == var => (k == 1).then(|| replacement.clone()),
        Expr::Pow(base, exp) if matches!(base.as_ref(), Expr::Symbol(s) if s == var) => {
            let p = match exp.as_ref() {
                Expr::Int(v) => v.to_i64()?,
                _ => return None,
            };
            let k_i64 = i64::try_from(k).ok()?;
            if p <= 0 || p % k_i64 != 0 || p / k_i64 > 4 {
                return None;
            }
            let m = p / k_i64;
            Some(if m == 1 {
                replacement.clone()
            } else {
                Expr::pow(replacement.clone(), Expr::int(m))
            })
        }
        Expr::Add(items) => {
            let mapped = items
                .iter()
                .map(|i| subst_var_power(i, var, k, replacement))
                .collect::<Option<Vec<_>>>()?;
            Some(Expr::add(mapped))
        }
        Expr::Mul(items) => {
            let mapped = items
                .iter()
                .map(|i| subst_var_power(i, var, k, replacement))
                .collect::<Option<Vec<_>>>()?;
            Some(Expr::mul(mapped))
        }
        Expr::Pow(base, exp) => Some(Expr::pow(
            subst_var_power(base, var, k, replacement)?,
            subst_var_power(exp, var, k, replacement)?,
        )),
        Expr::Func(kind, args) => {
            let mapped = args
                .iter()
                .map(|a| subst_var_power(a, var, k, replacement))
                .collect::<Option<Vec<_>>>()?;
            Some(Expr::func(*kind, mapped))
        }
        other => Some(other.clone()),
    }
}

/// True when `body` benefits from a linear shift `u = a*x + b` (e.g. `x*sqrt(x+1)`).
pub(super) fn wants_linear_shift(body: &Expr, candidate: &Expr, var: &SymbolId) -> bool {
    let Ok(Some(poly)) = UniPoly::from_expr(candidate, var) else {
        return false;
    };
    if poly.degree() != Some(1) || poly.coeff(0).is_zero() {
        return false;
    }
    let Expr::Mul(items) = body else {
        return false;
    };
    items.len() >= 2 && has_non_unit_power_of(body, candidate)
}

fn has_non_unit_power_of(expr: &Expr, target: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 && &args[0] == target => true,
        Expr::Func(FuncKind::Root, args) if args.len() == 2 && &args[1] == target => true,
        Expr::Pow(base, exp) if base.as_ref() == target => {
            as_rat(exp).is_some_and(|r| !r.is_integer() || r.is_negative())
        }
        Expr::Mul(items) | Expr::Add(items) => {
            items.iter().any(|i| has_non_unit_power_of(i, target))
        }
        _ => false,
    }
}
