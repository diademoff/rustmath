//! Finite conditional sums (`sum_cond`): AP inclusion-exclusion, divisor sums
//! (`divides` / `mid`), CRT AP intersections, and quadratic integer ranges.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Confidence, Domain, Expr, MethodId, Obligation, RelOp, Report, RuleId,
    Solution, Step, StepKind, SymbolId, Unsupported,
};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;
use crate::verify::verify;

use super::parse::{
    IntKind, ceil_rat_i64, const_i64, const_rat, flatten_rel, floor_rat_i64, parse_set_in_int,
    positive_divisors,
};

#[path = "diophantine_v43_sum_range.rs"]
mod range;

/// Solves finite conditional sums `sum_cond(cond, body)`.
pub(super) fn try_solve_sum_cond(input: &Expr) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    else {
        return Ok(None);
    };
    if name.as_str() != "sum_cond" || args.len() != 2 {
        return Ok(None);
    }
    let Expr::Symbol(var) = &args[1] else {
        return Ok(None);
    };
    let Some(total) = eval_sum_cond(&args[0], var) else {
        return Ok(None);
    };
    let answer_expr = Expr::Int(total);
    let step = Step {
        rule: RuleId::new("nt_sum_cond"),
        before: input.clone(),
        after: answer_expr.clone(),
        kind: StepKind::Conclusion,
        obligation: Obligation::NumberTheoryCheck,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail: None,
        substeps: Vec::new(),
    };
    let mut dom = Domain::real();
    dom.base_set = BaseSet::Integer;
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::ArithmeticStandard,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(answer_expr),
        alternatives: Vec::new(),
        domain: dom,
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    };
    let report = verify(&solution);
    Ok(report.passed().then_some((solution, report)))
}

fn eval_sum_cond(cond: &Expr, var: &SymbolId) -> Option<Int> {
    eval_sum_inclusion_exclusion(cond, var)
        .or_else(|| eval_sum_divisors(cond, var))
        .or_else(|| range::eval_sum_ap_intersection(cond, var))
        .or_else(|| range::eval_sum_quad_int_range(cond, var))
}

fn eval_sum_inclusion_exclusion(cond: &Expr, var: &SymbolId) -> Option<Int> {
    let Expr::System(items) = cond else {
        return None;
    };
    let (mut lo, mut hi, mut excludes) = (None, None, Vec::new());
    for item in items {
        if let Some(d) = match_not_divides(item, var) {
            excludes.push(d);
            continue;
        }
        let mut flat = Vec::new();
        if !flatten_rel(item, &mut flat) {
            return None;
        }
        for rel in flat {
            update_var_range(&rel, var, &mut lo, &mut hi)?;
        }
    }
    let (a, b) = (lo?, hi?);
    if a > b || excludes.is_empty() || excludes.len() > 4 {
        return None;
    }
    let mut total = sum_range(a, b, 1)?;
    let n = excludes.len();
    for mask in 1usize..(1usize << n) {
        let mut step = 1i64;
        let mut bits = 0u32;
        for (i, &d) in excludes.iter().enumerate() {
            if (mask >> i) & 1 == 1 {
                let g = Int::from_i64(step).gcd(&Int::from_i64(d)).to_i64()?;
                step = step.checked_div(g)?.checked_mul(d)?;
                bits += 1;
            }
        }
        let sub = sum_range(a, b, step)?;
        total = if bits % 2 == 1 {
            total.checked_sub(&sub).ok()?
        } else {
            total.checked_add(&sub).ok()?
        };
    }
    Some(total)
}

pub(super) fn sum_range(a: i64, b: i64, step: i64) -> Option<Int> {
    if step <= 0 || a > b {
        return Some(Int::zero());
    }
    let first =
        ceil_rat_i64(&Rat::new(Int::from_i64(a), Int::from_i64(step)).ok()?)?.checked_mul(step)?;
    let last =
        floor_rat_i64(&Rat::new(Int::from_i64(b), Int::from_i64(step)).ok()?)?.checked_mul(step)?;
    if first > last {
        return Some(Int::zero());
    }
    let count = (last - first) / step + 1;
    let sum2 = Int::from_i64(count)
        .checked_mul(
            &Int::from_i64(first)
                .checked_add(&Int::from_i64(last))
                .ok()?,
        )
        .ok()?;
    sum2.checked_div_euclid(&Int::from_i64(2)).ok()
}

fn match_not_divides(expr: &Expr, var: &SymbolId) -> Option<i64> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if name.as_str() != "not_divides" || args.len() != 2 {
        return None;
    }
    if !matches!(&args[1], Expr::Symbol(s) if s == var) {
        return None;
    }
    let d = const_i64(&args[0])?;
    (d > 0).then_some(d)
}

fn eval_sum_divisors(cond: &Expr, var: &SymbolId) -> Option<Int> {
    let Expr::System(items) = cond else {
        return None;
    };
    let mut kind = IntKind::Real;
    let mut div_conds: Vec<(i64, i64, i64)> = Vec::new();
    for item in items {
        if let Some(entries) = parse_set_in_int(item) {
            for (s, k) in entries {
                if &s == var {
                    kind = k;
                }
            }
        } else if let Some((a, b, target)) = parse_linear_divides(item, var) {
            div_conds.push((a, b, target));
        } else {
            return None;
        }
    }
    if kind == IntKind::Real || div_conds.is_empty() {
        return None;
    }
    let (a0, b0, t0) = div_conds[0];
    let divs = positive_divisors(t0)?;
    let mut total = Int::zero();
    for d_pos in divs {
        for d in [d_pos, -d_pos] {
            if (d - b0) % a0 != 0 {
                continue;
            }
            let n = (d - b0) / a0;
            if !kind.accepts_int(n) {
                continue;
            }
            let ok = div_conds.iter().all(|&(a, b, t)| {
                let lhs = a.saturating_mul(n).saturating_add(b);
                lhs != 0 && t % lhs == 0
            });
            if ok {
                total = total.checked_add(&Int::from_i64(n)).ok()?;
            }
        }
    }
    Some(total)
}

fn parse_linear_divides(expr: &Expr, var: &SymbolId) -> Option<(i64, i64, i64)> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && name.as_str() == "divides"
        && args.len() == 2
    {
        let (a, b) = linear_int_coeffs(&args[0], var)?;
        let t = const_i64(&args[1])?;
        return (a != 0 && t != 0).then_some((a, b, t));
    }
    let (lhs, rhs) = split_mid_expr(expr)?;
    let (a, b) = linear_int_coeffs(&lhs, var)?;
    let t = const_i64(&rhs)?;
    (a != 0 && t != 0).then_some((a, b, t))
}

fn split_mid_expr(expr: &Expr) -> Option<(Expr, Expr)> {
    match expr {
        Expr::Mul(items) => split_mid_mul(items),
        Expr::Add(items) if items.len() >= 2 => {
            let last = items.last()?;
            let Expr::Mul(m_items) = last else {
                return None;
            };
            let (m_lhs, m_rhs) = split_mid_mul(m_items)?;
            let mut left_terms = items[..items.len() - 1].to_vec();
            left_terms.push(m_lhs);
            Some((Expr::add(left_terms), m_rhs))
        }
        _ => None,
    }
}

fn split_mid_mul(items: &[Expr]) -> Option<(Expr, Expr)> {
    let mut flat = Vec::new();
    flatten_mul_refs(items, &mut flat);
    let idx = flat.windows(3).position(|w| {
        matches!(
            w,
            [Expr::Symbol(m), Expr::Symbol(i), Expr::Symbol(d)]
                if m.as_str() == "m" && i.as_str() == "i" && d.as_str() == "d"
        )
    })?;
    if idx == 0 || idx + 3 >= flat.len() {
        return None;
    }
    let left: Vec<Expr> = flat[..idx].iter().map(|e| (*e).clone()).collect();
    let right: Vec<Expr> = flat[(idx + 3)..].iter().map(|e| (*e).clone()).collect();
    let l = if left.len() == 1 {
        left[0].clone()
    } else {
        Expr::mul(left)
    };
    let r = if right.len() == 1 {
        right[0].clone()
    } else {
        Expr::mul(right)
    };
    Some((l, r))
}

fn flatten_mul_refs<'a>(items: &'a [Expr], out: &mut Vec<&'a Expr>) {
    for it in items {
        if let Expr::Mul(sub) = it {
            flatten_mul_refs(sub, out);
        } else {
            out.push(it);
        }
    }
}

pub(super) fn linear_int_coeffs(expr: &Expr, var: &SymbolId) -> Option<(i64, i64)> {
    let p = UniPoly::from_expr(expr, var).ok().flatten()?;
    if p.degree() != Some(1) {
        return None;
    }
    let (a, b) = (p.coeff(1), p.coeff(0));
    (a.is_integer() && b.is_integer()).then(|| Some((a.numer().to_i64()?, b.numer().to_i64()?)))?
}

pub(super) fn update_var_range(
    rel: &Expr,
    var: &SymbolId,
    lo: &mut Option<i64>,
    hi: &mut Option<i64>,
) -> Option<()> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let (v, is_lo, strict) = match (l.as_ref(), r.as_ref()) {
        (Expr::Symbol(s), other) if s == var => match op {
            RelOp::Ge => (const_rat(other)?, true, false),
            RelOp::Gt => (const_rat(other)?, true, true),
            RelOp::Le => (const_rat(other)?, false, false),
            RelOp::Lt => (const_rat(other)?, false, true),
            _ => return None,
        },
        (other, Expr::Symbol(s)) if s == var => match op {
            RelOp::Le => (const_rat(other)?, true, false),
            RelOp::Lt => (const_rat(other)?, true, true),
            RelOp::Ge => (const_rat(other)?, false, false),
            RelOp::Gt => (const_rat(other)?, false, true),
            _ => return None,
        },
        _ => return None,
    };
    if is_lo {
        let c = if strict {
            floor_rat_i64(&v)?.checked_add(1)?
        } else {
            ceil_rat_i64(&v)?
        };
        *lo = Some(lo.map_or(c, |p| p.max(c)));
    } else {
        let c = if strict {
            ceil_rat_i64(&v)?.checked_sub(1)?
        } else {
            floor_rat_i64(&v)?
        };
        *hi = Some(hi.map_or(c, |p| p.min(c)));
    }
    Some(())
}
