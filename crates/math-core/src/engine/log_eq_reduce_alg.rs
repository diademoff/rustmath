//! Extended same-base log equation reduction supporting non-constant algebraic
//! terms `g(x)` and variable-exponent constant logs `g(x) * log_b(pos_const)`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::{Int, Rat};

use super::log_eq_ext::normalized_log_parts;
use super::poly_extract::rat_expr;
use super::transcendental_eq::{const_rational, is_valid_base, log_target};

const MAX_LCM: i64 = 12;
const MAX_POWER: u32 = 4;

fn eval_const_rat(expr: &Expr) -> Option<Rat> {
    if let Some(r) = const_rational(expr) {
        return Some(r);
    }
    match expr {
        Expr::Pow(b, e) => {
            let Expr::Int(k) = e.as_ref() else {
                return None;
            };
            let exp = i32::try_from(k.to_i64()?).ok()?;
            (-8..=8)
                .contains(&exp)
                .then(|| eval_const_rat(b)?.checked_pow(exp).ok())
                .flatten()
        }
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(Rat::one(), |a, x| a.checked_mul(&eval_const_rat(x)?).ok()),
        Expr::Add(xs) => xs
            .iter()
            .try_fold(Rat::zero(), |a, x| a.checked_add(&eval_const_rat(x)?).ok()),
        _ => None,
    }
}

fn contains_log(expr: &Expr) -> bool {
    normalized_log_parts(expr).is_some() || expr.any_child(contains_log)
}

fn unwrap_sqrt_base(base: &Expr) -> Expr {
    if let Expr::Func(FuncKind::Sqrt, args) = base
        && args.len() == 1
    {
        return args[0].clone();
    }
    base.clone()
}

fn first_const_base(expr: &Expr) -> Option<Expr> {
    if let Some((_, base)) = normalized_log_parts(expr)
        && base.free_symbols().is_empty()
    {
        let eff = unwrap_sqrt_base(&base);
        if is_valid_base(&eff) {
            return Some(eff);
        }
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs.iter().find_map(first_const_base),
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => first_const_base(a).or_else(|| first_const_base(b)),
        _ => None,
    }
}

fn log_in_base(term: &Expr, common: &Expr) -> Option<(Rat, Expr)> {
    let (arg, base) = normalized_log_parts(term)?;
    let (base_scale, base_eff) = match &base {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => (Rat::from_i64(2), args[0].clone()),
        _ => (Rat::one(), base),
    };
    let coeff = if base_eff == *common {
        base_scale
    } else {
        let target = log_target(&base_eff, common);
        let power = canon(&target)
            .ok()
            .and_then(|r| eval_const_rat(&r))
            .or_else(|| super::powers_logs_eval::eval_prime_log_rational(&target))?;
        if power.is_zero() {
            return None;
        }
        base_scale.checked_div(&power).ok()?
    };
    match arg {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            Some((coeff.checked_mul(&half).ok()?, args[0].clone()))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = eval_const_rat(&args[0])
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .filter(|&n| (2..=4).contains(&n))?;
            let inv = Rat::new(Int::one(), Int::from_i64(n)).ok()?;
            Some((coeff.checked_mul(&inv).ok()?, args[1].clone()))
        }
        other => Some((coeff, other.clone())),
    }
}

struct Collected {
    logs: Vec<(Rat, Expr)>,
    var_pows: Vec<(Expr, Expr, bool)>,
    alg_pos: Vec<Expr>,
    alg_neg: Vec<Expr>,
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Mul(xs) = expr {
        xs.iter().for_each(|x| flatten_mul(x, out));
    } else {
        out.push(expr);
    }
}

fn push_scaled_alg(expr: Expr, scale: &Rat, out: &mut Collected) {
    let neg = scale.is_negative();
    let mag = if neg { scale.neg_val() } else { scale.clone() };
    let term = if mag.is_one() {
        expr
    } else {
        Expr::mul(vec![rat_expr(&mag), expr])
    };
    if neg {
        out.alg_neg.push(term);
    } else {
        out.alg_pos.push(term);
    }
}

fn collect_mul_side(
    factors: Vec<&Expr>,
    scale: &Rat,
    common: &Expr,
    out: &mut Collected,
) -> Option<()> {
    if let Some(add_idx) = factors.iter().position(|f| matches!(f, Expr::Add(_))) {
        let mut rest = Vec::with_capacity(factors.len() - 1);
        for (i, f) in factors.iter().enumerate() {
            if i != add_idx {
                rest.push((*f).clone());
            }
        }
        if let Expr::Add(items) = factors[add_idx]
            && items.len() <= 6
        {
            for item in items {
                let mut prod = rest.clone();
                prod.push(item.clone());
                collect_side(&Expr::mul(prod), scale, common, out)?;
            }
            return Some(());
        }
    }
    let (mut rat_c, mut log_part, mut alg_factors) = (scale.clone(), None, Vec::new());
    for f in factors {
        if let Some(r) = eval_const_rat(f) {
            rat_c = rat_c.checked_mul(&r).ok()?;
        } else if contains_log(f) {
            if log_part.is_some() {
                return None;
            }
            log_part = Some(log_in_base(f, common)?);
        } else {
            alg_factors.push(f.clone());
        }
    }
    let (bc, arg) = log_part?;
    let eff = rat_c.checked_mul(&bc).ok()?;
    if eff.is_zero() {
        return Some(());
    }
    if alg_factors.is_empty() {
        out.logs.push((eff, arg));
        return Some(());
    }
    if !eval_const_rat(&arg).is_some_and(|r| r.is_positive()) {
        return None;
    }
    let is_neg = eff.is_negative();
    let mag = if is_neg { eff.neg_val() } else { eff };
    if !mag.is_one() {
        alg_factors.insert(0, rat_expr(&mag));
    }
    let exp_expr = if alg_factors.len() == 1 {
        alg_factors.remove(0)
    } else {
        Expr::mul(alg_factors)
    };
    out.var_pows.push((arg, exp_expr, !is_neg));
    Some(())
}

fn collect_side(expr: &Expr, scale: &Rat, common: &Expr, out: &mut Collected) -> Option<()> {
    if let Expr::Add(xs) = expr {
        return xs
            .iter()
            .try_for_each(|x| collect_side(x, scale, common, out));
    }
    if !contains_log(expr) {
        push_scaled_alg(expr.clone(), scale, out);
        return Some(());
    }
    if let Some((c, arg)) = log_in_base(expr, common) {
        let sc = c.checked_mul(scale).ok()?;
        if !sc.is_zero() {
            out.logs.push((sc, arg));
        }
        return Some(());
    }
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    if factors.len() < 2 {
        return None;
    }
    collect_mul_side(factors, scale, common, out)
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (x != 0).then(|| (a / x).checked_mul(b)).flatten()
}

fn build_prod(factors: Vec<Expr>) -> Expr {
    match factors.len() {
        0 => Expr::int(1),
        1 => factors.into_iter().next().unwrap_or_else(|| Expr::int(1)),
        _ => Expr::mul(factors),
    }
}

fn build_sum(terms: Vec<Expr>, scale: &Rat) -> Option<Expr> {
    if terms.is_empty() {
        return None;
    }
    let raw = if terms.len() == 1 {
        terms.into_iter().next()?
    } else {
        Expr::add(terms)
    };
    let scaled = if scale.is_one() {
        raw
    } else {
        Expr::mul(vec![rat_expr(scale), raw])
    };
    canon(&scaled).ok()
}

fn pow_simple(arg: &Expr, power: u32) -> Expr {
    if power == 1 {
        arg.clone()
    } else {
        Expr::pow(arg.clone(), Expr::int(i64::from(power)))
    }
}

fn log_depth(expr: &Expr) -> usize {
    let inner = match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().map(log_depth).max().unwrap_or(0)
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => log_depth(a).max(log_depth(b)),
        _ => 0,
    };
    inner + usize::from(normalized_log_parts(expr).is_some())
}

fn build_reduced_sides(col: Collected, base: Expr, scale: &Rat) -> Option<(Expr, Expr)> {
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    for (c, arg) in col.logs {
        let m = c.checked_mul(scale).ok()?;
        let p = m.is_integer().then(|| m.numer().to_i64()).flatten()?;
        let mag = u32::try_from(p.unsigned_abs()).ok()?;
        if mag == 0 || mag > MAX_POWER {
            return None;
        }
        if p > 0 {
            pos.push(pow_simple(&arg, mag));
        } else {
            neg.push(pow_simple(&arg, mag));
        }
    }
    for (arg, exp_e, is_pos) in col.var_pows {
        let scaled_exp = if scale.is_one() {
            canon(&exp_e).ok()?
        } else {
            canon(&Expr::mul(vec![rat_expr(scale), exp_e])).ok()?
        };
        let term = Expr::pow(arg, scaled_exp);
        if is_pos {
            pos.push(term);
        } else {
            neg.push(term);
        }
    }
    if let Some(ep) = build_sum(col.alg_pos, scale) {
        pos.push(Expr::pow(base.clone(), ep));
    }
    if let Some(en) = build_sum(col.alg_neg, scale) {
        neg.push(Expr::pow(base, en));
    }
    Some((build_prod(pos), build_prod(neg)))
}

/// Reduces a same-base log equation with non-constant algebraic terms or
/// variable-exponent constant logs into an exponentiated equation.
pub(super) fn reduce_alg_log_equation(
    orig_l: &Expr,
    orig_r: &Expr,
    var: &SymbolId,
) -> Option<Expr> {
    let base = first_const_base(orig_l).or_else(|| first_const_base(orig_r))?;
    let mut col = Collected {
        logs: Vec::new(),
        var_pows: Vec::new(),
        alg_pos: Vec::new(),
        alg_neg: Vec::new(),
    };
    collect_side(orig_l, &Rat::one(), &base, &mut col)?;
    collect_side(orig_r, &Rat::from_i64(-1), &base, &mut col)?;
    if col.logs.is_empty() && col.var_pows.is_empty() {
        return None;
    }
    let has_var = col.logs.iter().any(|(_, a)| a.free_symbols().contains(var))
        || col
            .var_pows
            .iter()
            .any(|(_, e, _)| e.free_symbols().contains(var))
        || col.alg_pos.iter().any(|e| e.free_symbols().contains(var))
        || col.alg_neg.iter().any(|e| e.free_symbols().contains(var));
    if !has_var {
        return None;
    }
    let mut lcm = 1i64;
    for (c, _) in &col.logs {
        lcm = lcm_i64(lcm, c.denom().to_i64()?)?;
    }
    if !(1..=MAX_LCM).contains(&lcm) {
        return None;
    }
    let (lhs, rhs) = build_reduced_sides(col, base, &Rat::from_i64(lcm))?;
    let reduced = Expr::rel(RelOp::Eq, lhs, rhs);
    let orig_depth = log_depth(orig_l).max(log_depth(orig_r));
    (log_depth(&reduced) < orig_depth).then_some(reduced)
}
