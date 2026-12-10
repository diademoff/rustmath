//! Textbook multi-step rewrites backing the four M3 limit methods.

use std::collections::BTreeMap;

use crate::ast::{
    CalcKind, CalcLine, Confidence, Expr, IndeterminateForm, LimitStepKind, MathConst, Obligation,
    StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::canon::eval::as_rat;
use crate::poly::rational;

use super::eval_chain;
use super::kernels::{KernelOutcome, KernelStep};
use super::limits::{MAX_LHOPITAL_STEPS, differentiate_ratio, value_parts};
use super::limits_helpers::{LimitData, LimitValue};
use super::m3_limit_conjugate::conjugate_infinity_body;
use super::m3_limit_forms::{
    conjugate_body, divide_by_power, factored_ratio, indeterminate, ratio, same_visible,
};
use super::{limits_asym, steps_m3_calc, taylor_series};

/// Builds the verified multi-step chain for one successful limit strategy.
pub(super) fn build(
    name: &str,
    current: &Expr,
    data: &LimitData,
    value: LimitValue,
) -> Result<KernelOutcome, Unsupported> {
    let args = steps_m3_calc::limit_shapes(name, &data.body, &data.var, &data.point);
    match name {
        "limit_algebraic" => algebraic(current, data, value, args),
        "limit_lhopital" => lhopital(current, data, value, args),
        "limit_taylor" => taylor(current, data, value, args),
        _ => Ok(direct(current, data, value, args)),
    }
}

fn direct(current: &Expr, data: &LimitData, value: LimitValue, args: Vec<Expr>) -> KernelOutcome {
    let detail = match &value {
        LimitValue::Finite(finite) => Some(evaluation_detail(finite, current, data)),
        _ => None,
    };
    let (after, answer) = value_parts(value, current);
    finish(
        Vec::new(),
        conclude(after, "limit_direct", detail),
        answer,
        &args,
    )
}

fn algebraic(
    current: &Expr,
    data: &LimitData,
    value: LimitValue,
    args: Vec<Expr>,
) -> Result<KernelOutcome, Unsupported> {
    let mut transforms = Vec::new();
    let shown = &data.body;
    if data.point.is_pos_infinity() || data.point.is_neg_infinity() {
        infinity_rewrite(current, data, shown, &mut transforms)?;
    } else if let Some(form) = rational::extract_rational(&data.body, &data.var)? {
        rational_rewrite(current, data, &form, shown, &mut transforms)?;
    } else if let Some(reduced) = conjugate_body(&data.body)?
        && !same_visible(&reduced, shown)
    {
        transforms.push(transform(
            limit_expr(reduced, data),
            LimitStepKind::Algebraic,
            "limit_conjugate",
            Some(form_detail(
                IndeterminateForm::ZeroOverZero,
                current,
                &data.var,
            )),
        ));
    }
    let (after, answer) = value_parts(value, current);
    Ok(finish(
        transforms,
        conclude(after, "limit_algebraic", None),
        answer,
        &args,
    ))
}

fn infinity_rewrite(
    current: &Expr,
    data: &LimitData,
    shown: &Expr,
    transforms: &mut Vec<KernelStep>,
) -> Result<(), Unsupported> {
    if let Some(rewritten) =
        conjugate_infinity_body(&data.body, &data.var, data.point.is_pos_infinity())?
        && !same_visible(&rewritten, shown)
    {
        transforms.push(transform(
            limit_expr(rewritten, data),
            LimitStepKind::Algebraic,
            "limit_conjugate",
            Some(form_detail(
                IndeterminateForm::InfinityMinusInfinity,
                current,
                &data.var,
            )),
        ));
        return Ok(());
    }
    let Some((numer, denom)) = divide_by_power(&data.body, &data.var)? else {
        return Ok(());
    };
    let rewritten = ratio(numer, denom);
    if same_visible(&rewritten, shown) {
        return Ok(());
    }
    transforms.push(transform(
        limit_expr(rewritten, data),
        LimitStepKind::Algebraic,
        "limit_divide_power",
        Some(form_detail(
            IndeterminateForm::InfinityOverInfinity,
            current,
            &data.var,
        )),
    ));
    Ok(())
}

fn rational_rewrite(
    current: &Expr,
    data: &LimitData,
    form: &rational::RationalForm,
    initial: &Expr,
    transforms: &mut Vec<KernelStep>,
) -> Result<(), Unsupported> {
    let mut shown = initial.clone();
    if let Some(factored) = factored_ratio(&data.body, &data.var)?
        && !same_visible(&factored, &shown)
    {
        transforms.push(transform(
            limit_expr(factored.clone(), data),
            LimitStepKind::Algebraic,
            "limit_factor",
            Some(form_detail(
                IndeterminateForm::ZeroOverZero,
                current,
                &data.var,
            )),
        ));
        shown = factored;
    }
    let reduced = rational::rational_to_expr(form, &data.var);
    if !same_visible(&reduced, &shown) {
        transforms.push(transform(
            limit_expr(reduced, data),
            LimitStepKind::Algebraic,
            "limit_cancel_factor",
            None,
        ));
    }
    Ok(())
}

fn lhopital(
    current: &Expr,
    data: &LimitData,
    value: LimitValue,
    args: Vec<Expr>,
) -> Result<KernelOutcome, Unsupported> {
    let (mut numer, mut denom) = taylor_series::fraction(&data.body);
    let mut before = current.clone();
    let mut transforms = Vec::new();
    for round in 0..MAX_LHOPITAL_STEPS {
        if !indeterminate(&numer, &denom, data) {
            break;
        }
        let Some((top, bottom, quotient)) = differentiate_ratio(&numer, &denom, &data.var)? else {
            break;
        };
        let next = limit_expr(quotient, data);
        if next == before {
            break;
        }
        let form = if data.point.is_pos_infinity() || data.point.is_neg_infinity() {
            IndeterminateForm::InfinityOverInfinity
        } else {
            IndeterminateForm::ZeroOverZero
        };
        let detail = (round == 0).then(|| form_detail(form, &before, &data.var));
        transforms.push(transform(
            next.clone(),
            LimitStepKind::LHopital,
            "limit_lhopital",
            detail,
        ));
        numer = top;
        denom = bottom;
        before = next;
    }
    let (after, answer) = value_parts(value, current);
    Ok(finish(
        transforms,
        conclude(after, "limit_lhopital", None),
        answer,
        &args,
    ))
}

fn taylor(
    current: &Expr,
    data: &LimitData,
    value: LimitValue,
    args: Vec<Expr>,
) -> Result<KernelOutcome, Unsupported> {
    let mut transforms = Vec::new();
    if data.point.is_pos_infinity() || data.point.is_neg_infinity() {
        if let Expr::Pow(base, exponent) = &data.body {
            transforms.push(exp_log_lift_step(
                current,
                data,
                base,
                exponent,
                base_tends_to_one(base, data),
            ));
        }
    } else if let Expr::Pow(base, exponent) = &data.body
        && super::m3_limit_laurent::base_tends_to_one_finite(base, &data.var, &data.point)
    {
        transforms.push(exp_log_lift_step(current, data, base, exponent, true));
    } else {
        if let Some(rewritten) = super::m3_limit_forms::rewrite_recip_trig(&data.body)
            && !same_visible(&rewritten, &data.body)
        {
            transforms.push(transform(
                limit_expr(rewritten, data),
                LimitStepKind::Algebraic,
                "limit_algebraic",
                None,
            ));
        }
        let (numer, denom) = taylor_series::fraction(&data.body);
        if indeterminate(&numer, &denom, data) {
            transforms.push(step(
                current.clone(),
                Obligation::LimitStep {
                    kind: LimitStepKind::Algebraic,
                },
                StepKind::Conclusion,
                "limit_indeterminate",
                Some(form_detail(
                    IndeterminateForm::ZeroOverZero,
                    current,
                    &data.var,
                )),
            ));
        }
    }
    let (after, answer) = value_parts(value, current);
    Ok(finish(
        transforms,
        conclude(after, "limit_taylor", None),
        answer,
        &args,
    ))
}

fn exp_log_lift_step(
    current: &Expr,
    data: &LimitData,
    base: &Expr,
    exponent: &Expr,
    one_to_inf: bool,
) -> KernelStep {
    let inner = Expr::mul(vec![exponent.clone(), Expr::ln(base.clone())]);
    let lifted = Expr::pow(Expr::constant(MathConst::E), limit_expr(inner, data));
    let detail =
        one_to_inf.then(|| form_detail(IndeterminateForm::OneToInfinity, current, &data.var));
    transform(
        lifted,
        LimitStepKind::ExpLogLift,
        "limit_exp_log_lift",
        detail,
    )
}

fn finish(
    mut transforms: Vec<KernelStep>,
    mut final_step: KernelStep,
    answer: crate::ast::Answer,
    args: &[Expr],
) -> KernelOutcome {
    if let Some(first) = transforms.first_mut() {
        first.args = args.to_vec();
    } else {
        final_step.args = args.to_vec();
    }
    let mut iter = transforms.into_iter();
    let (step, extra_steps) = match iter.next() {
        Some(first) => (
            first,
            iter.chain(std::iter::once(final_step))
                .map(|step| (None, step))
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

fn limit_expr(body: Expr, data: &LimitData) -> Expr {
    Expr::limit(body, Some(data.var.clone()), data.point.clone(), data.dir)
}

fn form_detail(form: IndeterminateForm, current: &Expr, var: &SymbolId) -> StepDetail {
    detail(Some(form), current, var, Vec::new())
}

fn evaluation_detail(value: &Expr, current: &Expr, data: &LimitData) -> StepDetail {
    let symbols = data.body.free_symbols();
    if symbols.len() != 1 || !symbols.contains(&data.var) {
        return detail(None, current, &data.var, vec![value.clone()]);
    }
    let bindings = BTreeMap::from([(data.var.clone(), data.point.clone())]);
    let mut chain = eval_chain::subst_eval_chain(&data.body, &bindings, value);
    // The limit line starts at the substituted body, not its symbolic form.
    if chain.len() > 1 {
        chain.remove(0);
    }
    detail(None, current, &data.var, chain)
}

fn detail(
    form: Option<IndeterminateForm>,
    current: &Expr,
    var: &SymbolId,
    chain: Vec<Expr>,
) -> StepDetail {
    StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::Limit {
            indeterminate: form,
        },
        lhs: None,
        var: Some(var.clone()),
        formula: Some(current.clone()),
        chain,
        confidence: Confidence::Proved,
    }])
}

fn transform(
    after: Expr,
    kind: LimitStepKind,
    rule: &'static str,
    detail: Option<StepDetail>,
) -> KernelStep {
    step(
        after,
        Obligation::LimitStep { kind },
        StepKind::Transform,
        rule,
        detail,
    )
}

fn conclude(after: Expr, rule: &'static str, detail: Option<StepDetail>) -> KernelStep {
    step(
        after,
        Obligation::LimitCheck,
        StepKind::Conclusion,
        rule,
        detail,
    )
}

fn step(
    after: Expr,
    obligation: Obligation,
    kind: StepKind,
    rule: &'static str,
    detail: Option<StepDetail>,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args: Vec::new(),
        kind,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

fn base_tends_to_one(base: &Expr, data: &LimitData) -> bool {
    matches!(
        limits_asym::infinity_limit(base, &data.var, data.point.is_pos_infinity()),
        Some(LimitValue::Finite(value))
            if as_rat(&value).is_some_and(|value| value.is_one())
    )
}
