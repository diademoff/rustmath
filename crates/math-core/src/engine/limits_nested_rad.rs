#![forbid(unsafe_code)]
//! Extended infinity limits: rational cancellation, nested radicals, and fractional conjugates.

use std::cmp::Ordering;

use crate::ast::{
    CalcKind, CalcLine, Confidence, Expr, FuncKind, IndeterminateForm, LimitStepKind, Obligation,
    StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;
use crate::poly::rational::RationalForm;

use super::kernels::{KernelOutcome, KernelStep};
use super::limits::value_parts;
use super::limits_asym_dom::{asym_dom, eval_dom_limit};
use super::limits_helpers::{self, LimitData, LimitValue};
use super::m3_limit_forms::{ratio, split_quotient_factors};
use super::steps_m3_calc;

/// Evaluates the exact infinity limit of a reduced rational form.
pub(super) fn rational_infinity_limit(form: &RationalForm, positive: bool) -> Option<LimitValue> {
    let deg_d = form.denom.degree()?;
    let Some(deg_n) = form.numer.degree() else {
        return Some(LimitValue::Finite(Expr::int(0)));
    };
    match deg_n.cmp(&deg_d) {
        Ordering::Less => Some(LimitValue::Finite(Expr::int(0))),
        Ordering::Equal => {
            let ratio_val = form
                .numer
                .leading_coeff()?
                .checked_div(form.denom.leading_coeff()?)
                .ok()?;
            Some(LimitValue::Finite(limits_helpers::rat_expr(&ratio_val)))
        }
        Ordering::Greater => {
            let lead = form
                .numer
                .leading_coeff()?
                .checked_div(form.denom.leading_coeff()?)
                .ok()?;
            let mut pos = lead.is_positive();
            if !positive && (deg_n - deg_d) % 2 == 1 {
                pos = !pos;
            }
            Some(if pos {
                LimitValue::PosInfinity
            } else {
                LimitValue::NegInfinity
            })
        }
    }
}

/// Solves nested-radical, fractional-conjugate, exponential-ratio, and squeeze limits at `±inf`.
pub(super) fn solve_infinity_ext(
    current: &Expr,
    data: &LimitData,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let positive = if data.point.is_pos_infinity() {
        true
    } else if data.point.is_neg_infinity() {
        false
    } else {
        return Ok(None);
    };
    if let Some(out) = super::limits_fractional::solve(current, data, positive) {
        return Ok(Some(out));
    }
    if let Some(out) = solve_conjugate_inf(current, data, positive)? {
        return Ok(Some(out));
    }
    if let Some(out) = solve_recip_conjugate_inf(current, data, positive)? {
        return Ok(Some(out));
    }
    if positive && let Some(out) = solve_nested_sqrt_ratio(current, data)? {
        return Ok(Some(out));
    }
    if let Some(out) = super::limits_seq_squeeze::solve_seq_or_squeeze(current, data, positive)? {
        return Ok(Some(out));
    }
    if let Some(val) = eval_dom_limit(&data.body, &data.var, positive)? {
        return Ok(Some(finish_outcome(Vec::new(), val, current, data)));
    }
    Ok(None)
}

fn solve_conjugate_inf(
    current: &Expr,
    data: &LimitData,
    positive: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((scale, a, b)) = split_sqrt_diff(&data.body) else {
        return Ok(None);
    };
    let (Some(da), Some(db)) = (
        asym_dom(&a, &data.var, positive, 0),
        asym_dom(&b, &data.var, positive, 0),
    ) else {
        return Ok(None);
    };
    if da.sign != 1
        || db.sign != 1
        || (da.exp_base, da.poly) <= (Rat::one(), Rat::zero())
        || (db.exp_base, db.poly) <= (Rat::one(), Rat::zero())
    {
        return Ok(None);
    }
    let diff = exact_sub_addends(&a, &b);
    let mut num_parts = scale;
    num_parts.push(diff);
    let numer = canon(&if num_parts.len() == 1 {
        num_parts.remove(0)
    } else {
        Expr::mul(num_parts)
    })?;
    let denom = canon(&Expr::add(vec![
        Expr::func(FuncKind::Sqrt, vec![a]),
        Expr::func(FuncKind::Sqrt, vec![b]),
    ]))?;
    let conj = canon(&ratio(numer, denom))?;
    let Some(val) = eval_dom_limit(&conj, &data.var, positive)? else {
        return Ok(None);
    };
    let step1 = transform_step(
        limit_expr(conj, data),
        "limit_conjugate",
        Some(form_detail(
            IndeterminateForm::InfinityMinusInfinity,
            current,
            &data.var,
        )),
    );
    Ok(Some(finish_outcome(vec![step1], val, current, data)))
}

fn solve_recip_conjugate_inf(
    current: &Expr,
    data: &LimitData,
    positive: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Pow(den, exp) = &data.body else {
        return Ok(None);
    };
    if as_rat(exp) != Some(Rat::from_i64(-1)) {
        return Ok(None);
    }
    let Some((a, b_expr, b_sq, flip)) = super::limits_asym_dom::parse_recip_sqrt(den)? else {
        return Ok(None);
    };
    let (Some(da), Some(db)) = (
        asym_dom(&a, &data.var, positive, 0),
        asym_dom(&b_expr, &data.var, positive, 0),
    ) else {
        return Ok(None);
    };
    if da.sign != 1 || db.sign != 1 || (da.exp_base, da.poly) <= (Rat::one(), Rat::zero()) {
        return Ok(None);
    }
    let diff = exact_sub_addends(&a, &b_sq);
    let sum = Expr::add(vec![Expr::func(FuncKind::Sqrt, vec![a]), b_expr]);
    let numer = if flip {
        Expr::mul(vec![Expr::int(-1), sum])
    } else {
        sum
    };
    let conj = canon(&ratio(numer, diff))?;
    let Some(val) = eval_dom_limit(&conj, &data.var, positive)? else {
        return Ok(None);
    };
    let detail = Some(form_detail(
        IndeterminateForm::InfinityMinusInfinity,
        current,
        &data.var,
    ));
    let step1 = transform_step(limit_expr(conj, data), "limit_conjugate", detail);
    Ok(Some(finish_outcome(vec![step1], val, current, data)))
}

fn solve_nested_sqrt_ratio(
    current: &Expr,
    data: &LimitData,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (num, den) = split_quotient_factors(&data.body);
    let (Some(nr), Some(dr)) = (unwrap_sqrt(&num), unwrap_sqrt(&den)) else {
        return Ok(None);
    };
    let (Some(dn), Some(dd)) = (
        asym_dom(nr, &data.var, true, 0),
        asym_dom(dr, &data.var, true, 0),
    ) else {
        return Ok(None);
    };
    if dn.sign <= 0 || dd.sign <= 0 || dn.poly != Rat::one() || dd.poly != Rat::one() {
        return Ok(None);
    }
    let x = Expr::Symbol(data.var.clone());
    let scaled_n = canon(&Expr::func(
        FuncKind::Sqrt,
        vec![scale_nested_radicand(nr, &x, 1, 0)],
    ))?;
    let scaled_d = canon(&Expr::func(
        FuncKind::Sqrt,
        vec![scale_nested_radicand(dr, &x, 1, 0)],
    ))?;
    let rewritten = canon(&ratio(scaled_n, scaled_d))?;
    let val = canon(&ratio(
        Expr::func(FuncKind::Sqrt, vec![dn.coeff]),
        Expr::func(FuncKind::Sqrt, vec![dd.coeff]),
    ))?;
    let step1 = transform_step(
        limit_expr(rewritten, data),
        "limit_divide_power",
        Some(form_detail(
            IndeterminateForm::InfinityOverInfinity,
            current,
            &data.var,
        )),
    );
    Ok(Some(finish_outcome(
        vec![step1],
        LimitValue::Finite(val),
        current,
        data,
    )))
}

fn split_sqrt_diff(expr: &Expr) -> Option<(Vec<Expr>, Expr, Expr)> {
    if let Expr::Add(items) = expr
        && let [first, second] = items.as_slice()
        && let (Some((s1, f1, r1)), Some((s2, f2, r2))) =
            (scaled_signed_sqrt(first), scaled_signed_sqrt(second))
        && s1 != s2
        && f1 == f2
    {
        return Some(if s1 > 0 { (f1, r1, r2) } else { (f1, r2, r1) });
    }
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut scale = Vec::new();
    let mut diff = None;
    for f in factors {
        if diff.is_none()
            && let Some(pair) = parse_two_sqrt_diff(f)
        {
            diff = Some(pair);
        } else {
            scale.push(f.clone());
        }
    }
    let (a, b) = diff?;
    Some((scale, a, b))
}

fn scaled_signed_sqrt(expr: &Expr) -> Option<(i8, Vec<Expr>, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut sign, mut rad, mut rest) = (1i8, None, Vec::new());
    for f in factors {
        if as_rat(f).is_some_and(|r| r == Rat::from_i64(-1)) {
            sign = -sign;
        } else if rad.is_none()
            && let Some(r) = unwrap_sqrt(f)
        {
            rad = Some(r.clone());
        } else {
            rest.push(f.clone());
        }
    }
    Some((sign, rest, rad?))
}

fn parse_two_sqrt_diff(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    let (s1, r1) = signed_sqrt(first)?;
    let (s2, r2) = signed_sqrt(second)?;
    (s1 != s2).then_some(if s1 > 0 { (r1, r2) } else { (r2, r1) })
}

fn signed_sqrt(expr: &Expr) -> Option<(i8, Expr)> {
    if let Some(r) = unwrap_sqrt(expr) {
        return Some((1, r.clone()));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let [a, b] = items.as_slice() else {
        return None;
    };
    let is_neg = |e: &Expr| as_rat(e).is_some_and(|r| r == Rat::from_i64(-1));
    if is_neg(a)
        && let Some(r) = unwrap_sqrt(b)
    {
        return Some((-1, r.clone()));
    }
    if is_neg(b)
        && let Some(r) = unwrap_sqrt(a)
    {
        return Some((-1, r.clone()));
    }
    None
}

fn unwrap_sqrt(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

fn exact_sub_addends(a: &Expr, b: &Expr) -> Expr {
    let (mut left, mut right) = (Vec::new(), Vec::new());
    flatten_add(a, &mut left);
    flatten_add(b, &mut right);
    let mut rem_left = Vec::new();
    for term in left {
        if let Some(pos) = right.iter().position(|r| *r == term) {
            right.remove(pos);
        } else {
            rem_left.push(term.clone());
        }
    }
    for term in right {
        rem_left.push(Expr::mul(vec![Expr::int(-1), term.clone()]));
    }
    match rem_left.len() {
        0 => Expr::int(0),
        1 => rem_left.remove(0),
        _ => Expr::add(rem_left),
    }
}

fn scale_nested_radicand(expr: &Expr, x: &Expr, power: i64, depth: usize) -> Expr {
    if depth > 12 {
        return Expr::mul(vec![expr.clone(), Expr::pow(x.clone(), Expr::int(-power))]);
    }
    match expr {
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| scale_nested_radicand(i, x, power, depth + 1))
                .collect(),
        ),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Expr::func(
            FuncKind::Sqrt,
            vec![scale_nested_radicand(&args[0], x, power * 2, depth + 1)],
        ),
        _ => divide_linear_by_power(expr, x, power),
    }
}

fn divide_linear_by_power(expr: &Expr, x: &Expr, power: i64) -> Expr {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    if let Some(pos) = factors.iter().position(|f| *f == x) {
        let mut out: Vec<Expr> = factors
            .into_iter()
            .enumerate()
            .filter(|(i, _)| *i != pos)
            .map(|(_, f)| f.clone())
            .collect();
        let rem_exp = 1 - power;
        if rem_exp != 0 {
            out.push(Expr::pow(x.clone(), Expr::int(rem_exp)));
        }
        return match out.len() {
            0 => Expr::int(1),
            1 => out.remove(0),
            _ => Expr::mul(out),
        };
    }
    Expr::mul(vec![expr.clone(), Expr::pow(x.clone(), Expr::int(-power))])
}

pub(super) fn finish_outcome(
    mut transforms: Vec<KernelStep>,
    value: LimitValue,
    current: &Expr,
    data: &LimitData,
) -> KernelOutcome {
    let args = steps_m3_calc::limit_shapes("limit_algebraic", &data.body, &data.var, &data.point);
    let (after, answer) = value_parts(value, current);
    let mut final_step = KernelStep {
        after,
        obligation: Obligation::LimitCheck,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some("limit_infinity"),
        detail: None,
        substeps: Vec::new(),
    };
    if let Some(first) = transforms.first_mut() {
        first.args = args;
    } else {
        final_step.args = args;
    }
    let mut iter = transforms.into_iter();
    let (step, extra_steps) = match iter.next() {
        Some(first) => (
            first,
            iter.chain(std::iter::once(final_step))
                .map(|s| (None, s))
                .collect(),
        ),
        None => (final_step, Vec::new()),
    };
    KernelOutcome {
        step,
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps,
    }
}

pub(super) fn transform_step(
    after: Expr,
    rule: &'static str,
    detail: Option<StepDetail>,
) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::LimitStep {
            kind: LimitStepKind::Algebraic,
        },
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

pub(super) fn form_detail(form: IndeterminateForm, current: &Expr, var: &SymbolId) -> StepDetail {
    StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::Limit {
            indeterminate: Some(form),
        },
        lhs: None,
        var: Some(var.clone()),
        formula: Some(current.clone()),
        chain: Vec::new(),
        confidence: Confidence::Proved,
    }])
}

pub(super) fn limit_expr(body: Expr, data: &LimitData) -> Expr {
    Expr::limit(body, Some(data.var.clone()), data.point.clone(), data.dir)
}

pub(super) fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    flatten_mul_depth(expr, out, 0);
}

fn flatten_mul_depth<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) {
    if depth <= 48
        && let Expr::Mul(items) = expr
    {
        items
            .iter()
            .for_each(|i| flatten_mul_depth(i, out, depth + 1));
    } else {
        out.push(expr);
    }
}

pub(super) fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    flatten_add_depth(expr, out, 0);
}

fn flatten_add_depth<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) {
    if depth <= 48
        && let Expr::Add(items) = expr
    {
        items
            .iter()
            .for_each(|i| flatten_add_depth(i, out, depth + 1));
    } else {
        out.push(expr);
    }
}
