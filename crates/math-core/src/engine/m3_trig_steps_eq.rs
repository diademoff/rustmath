//! Verified derivation steps for trigonometric equations: principal angles,
//! scaled periods, quadratic substitutions, homogeneous and auxiliary forms.

use crate::ast::{Answer, CalcLine, Expr, FuncKind, Obligation, StepDetail, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::display_ast::expr_to_display;
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep};
use super::m3_trig_eq_forms::TrigEqForm;
use super::m3_trig_eq_values::principal_angle;
use super::m3_trig_steps::{
    assignment, calc_chain, chain_line, conclusion_step, detail_symbol, expr_chain, final_step,
    first_period, inverse_kind, zero,
};
use super::poly_extract::rat_expr;

fn eq_step(current: &Expr, rule: &'static str, lines: Vec<CalcLine>) -> Option<KernelStep> {
    Some(conclusion_step(current, rule, Obligation::EqAddSub, lines))
}

fn principal_step(
    current: &Expr,
    func: FuncKind,
    value: &QuadSurd,
    families: &[(Expr, Expr)],
) -> Result<Option<KernelStep>, Unsupported> {
    let alpha = principal_angle(func, value);
    let inverse = Expr::func(inverse_kind(func), vec![value.to_expr()]);
    let mut lines = vec![expr_chain(
        detail_symbol("alpha", current),
        calc_chain(inverse, alpha)?,
    )];
    for (index, (base, _)) in families.iter().enumerate() {
        lines.push(expr_chain(
            detail_symbol(&format!("u_{}", index + 1), current),
            vec![base.clone()],
        ));
    }
    lines.push(expr_chain(
        detail_symbol("T", current),
        vec![first_period(families)],
    ));
    Ok(eq_step(current, "trig_eq_principal_angle", lines))
}

fn is_zero_expr(expr: &Expr) -> bool {
    *expr == Expr::int(0) || canon(expr).ok() == Some(Expr::int(0))
}

/// `(base - b) / k`, dropping the zero shift so the line stays clean.
fn shifted_expr(base: &Expr, b: &Expr, inverse: &Rat) -> Expr {
    let base = if is_zero_expr(b) {
        base.clone()
    } else {
        Expr::add(vec![
            base.clone(),
            Expr::mul(vec![Expr::int(-1), b.clone()]),
        ])
    };
    Expr::mul(vec![base, rat_expr(inverse)])
}

fn scale_step(
    current: &Expr,
    families: &[(Expr, Expr)],
    shifted: &[(Expr, Expr)],
    k: &Rat,
    b: &Expr,
) -> Result<Option<KernelStep>, Unsupported> {
    let inverse = Rat::one().checked_div(k).ok();
    let period_scale = Rat::one().checked_div(&k.abs()).ok();
    let (Some(inverse), Some(period_scale)) = (inverse, period_scale) else {
        return Ok(None);
    };
    let scaled = Expr::mul(vec![first_period(families), rat_expr(&period_scale)]);
    let mut lines = vec![expr_chain(
        detail_symbol("T_1", current),
        calc_chain(scaled, first_period(shifted))?,
    )];
    for (index, ((base, _), (shifted_base, _))) in families.iter().zip(shifted).enumerate() {
        lines.push(expr_chain(
            detail_symbol(&format!("x_{}", index + 1), current),
            calc_chain(shifted_expr(base, b, &inverse), shifted_base.clone())?,
        ));
    }
    Ok(eq_step(current, "trig_eq_scale_period", lines))
}

fn discriminant(form_a: &Rat, linear: &Rat, constant: &Rat) -> Option<Rat> {
    let four_ac = Rat::from_i64(4)
        .checked_mul(&form_a.checked_mul(constant).ok()?)
        .ok()?;
    linear.checked_mul(linear).ok()?.checked_sub(&four_ac).ok()
}

/// Drops consecutive chain entries that are equal or display identically.
fn dedup_chain(mut chain: Vec<Expr>) -> Vec<Expr> {
    chain.dedup_by(|next, kept| *kept == *next || expr_to_display(kept) == expr_to_display(next));
    chain
}

fn quadratic_step(
    current: &Expr,
    func: FuncKind,
    argument: &Expr,
    form_a: &Rat,
    linear: &Rat,
    constant: &Rat,
) -> Result<Option<KernelStep>, Unsupported> {
    let Some(disc) = discriminant(form_a, linear, constant) else {
        return Ok(None);
    };
    let b_squared = Expr::pow(rat_expr(linear), Expr::int(2));
    let four_ac = Expr::mul(vec![Expr::int(4), rat_expr(form_a), rat_expr(constant)]);
    let formula = Expr::add(vec![
        b_squared.clone(),
        Expr::mul(vec![Expr::int(-1), four_ac.clone()]),
    ]);
    let middle = Expr::add(vec![
        canon(&b_squared)?,
        Expr::mul(vec![Expr::int(-1), canon(&four_ac)?]),
    ]);
    let lines = vec![
        assignment(
            detail_symbol("t", current),
            vec![Expr::func(func, vec![argument.clone()])],
        ),
        expr_chain(
            detail_symbol("D", current),
            dedup_chain(vec![formula, middle, rat_expr(&disc)]),
        ),
    ];
    Ok(eq_step(current, "trig_eq_subst_quad", lines))
}

fn quadratic_root_formula(base: Expr, root: Expr, denominator: &Rat) -> Expr {
    Expr::mul(vec![
        Expr::add(vec![base, root]),
        Expr::pow(rat_expr(denominator), Expr::int(-1)),
    ])
}

fn quadratic_roots_step(
    current: &Expr,
    form_a: &Rat,
    linear: &Rat,
    constant: &Rat,
) -> Result<Option<KernelStep>, Unsupported> {
    let Some(disc) = discriminant(form_a, linear, constant) else {
        return Ok(None);
    };
    if disc.is_negative() {
        return Ok(None);
    }
    let Some(denominator) = Rat::from_i64(2).checked_mul(form_a).ok() else {
        return Ok(None);
    };
    let root = Expr::func(FuncKind::Sqrt, vec![rat_expr(&disc)]);
    let base = Expr::mul(vec![Expr::int(-1), rat_expr(linear)]);
    let plus = quadratic_root_formula(base.clone(), root.clone(), &denominator);
    let plus_value = canon(&plus)?;
    let mut lines = vec![expr_chain(
        detail_symbol("t_1", current),
        calc_chain(plus, plus_value)?,
    )];
    if !disc.is_zero() {
        let minus =
            quadratic_root_formula(base, Expr::mul(vec![Expr::int(-1), root]), &denominator);
        let minus_value = canon(&minus)?;
        lines.push(expr_chain(
            detail_symbol("t_2", current),
            calc_chain(minus, minus_value)?,
        ));
    }
    Ok(eq_step(current, "trig_eq_quad_roots", lines))
}

fn back_substitution(
    roots: &KernelStep,
    func: FuncKind,
    families: &[(Expr, Expr)],
) -> Option<StepDetail> {
    let StepDetail::Calculations(roots) = roots.detail.as_ref()? else {
        return None;
    };
    let mut rows = Vec::new();
    for root in roots {
        let value = root.chain.last()?;
        let mut chain = vec![root.lhs.clone()?, value.clone()];
        for (angle, _) in families {
            let call = Expr::func(func, vec![angle.clone()]);
            if canon(&call).as_ref() == Ok(value) {
                chain.push(call);
            }
        }
        if chain.len() > 2 {
            rows.push(super::eval_chain::equality_line(chain));
        }
    }
    (!rows.is_empty()).then_some(StepDetail::Calculations(rows))
}

fn homogeneous_step(
    current: &Expr,
    argument: &Expr,
    sine: &QuadSurd,
    cosine: &QuadSurd,
) -> Result<Option<KernelStep>, Unsupported> {
    let Some(value) = zero()
        .checked_sub(cosine)
        .ok()
        .and_then(|v| v.checked_div(sine).ok())
    else {
        return Ok(None);
    };
    let alpha = principal_angle(FuncKind::Tan, &value);
    let ratio = Expr::func(FuncKind::Atan, vec![value.to_expr()]);
    let lines = vec![
        chain_line(
            Expr::func(FuncKind::Tan, vec![argument.clone()]),
            vec![value.to_expr()],
        ),
        expr_chain(detail_symbol("alpha", current), calc_chain(ratio, alpha)?),
    ];
    Ok(eq_step(current, "trig_eq_principal_angle", lines))
}

fn auxiliary_step(
    current: &Expr,
    sine: &QuadSurd,
    cosine: &QuadSurd,
    constant: &QuadSurd,
) -> Result<Option<KernelStep>, Unsupported> {
    let Some(cosine_squared) = cosine.checked_mul(cosine).ok() else {
        return Ok(None);
    };
    let radius_squared = sine
        .checked_mul(sine)
        .ok()
        .and_then(|value| value.checked_add(&cosine_squared).ok());
    let Some(radius_squared) = radius_squared else {
        return Ok(None);
    };
    let radius = Expr::func(FuncKind::Sqrt, vec![radius_squared.to_expr()]);
    let radius_value = canon(&radius)?;
    let amplitude = canon(&Expr::mul(vec![
        constant.to_expr(),
        Expr::pow(radius_value.clone(), Expr::int(-1)),
    ]))?;
    let asin = Expr::func(FuncKind::Asin, vec![amplitude.clone()]);
    let alpha = match QuadSurd::try_from_expr(&amplitude) {
        Ok(Some(surd)) => principal_angle(FuncKind::Sin, &surd),
        _ => asin.clone(),
    };
    let lines = vec![
        expr_chain(
            detail_symbol("R", current),
            calc_chain(radius, radius_value)?,
        ),
        expr_chain(detail_symbol("alpha", current), calc_chain(asin, alpha)?),
    ];
    Ok(eq_step(current, "trig_eq_principal_angle", lines))
}

fn push_step(
    extra: &mut Vec<(Option<&'static str>, KernelStep)>,
    rule: &'static str,
    step: Option<KernelStep>,
) {
    if let Some(step) = step {
        extra.push((Some(rule), step));
    }
}

/// Builds the verified derivation chain for one trigonometric equation.
pub(crate) fn equation_outcome(
    form: &TrigEqForm,
    families: &[(Expr, Expr)],
    shifted: &[(Expr, Expr)],
    k: &Rat,
    b: &Expr,
    current: &Expr,
    answer: Answer,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut extra = Vec::new();
    let mut conclusion = final_step(current, Obligation::TrigEquationProof);
    let main = match form {
        TrigEqForm::Basic { func, value, .. } => {
            let main = principal_step(current, *func, value, families)?;
            if !(k.is_one() && is_zero_expr(b)) {
                push_step(
                    &mut extra,
                    "trig_eq_scale_period",
                    scale_step(current, families, shifted, k, b)?,
                );
            }
            main
        }
        TrigEqForm::Quadratic {
            func,
            a,
            linear,
            constant,
            argument,
            ..
        } => {
            if let Some(roots) = quadratic_roots_step(current, a, linear, constant)? {
                conclusion.detail = back_substitution(&roots, *func, families);
                extra.push((Some("trig_eq_quad_roots"), roots));
            }
            quadratic_step(current, *func, argument, a, linear, constant)?
        }
        TrigEqForm::Homogeneous {
            a,
            cosine,
            argument,
            ..
        } => homogeneous_step(current, argument, a, cosine)?,
        TrigEqForm::Auxiliary {
            a,
            cosine,
            constant,
            ..
        } => auxiliary_step(current, a, cosine, constant)?,
        TrigEqForm::FactoredProduct { k, b, branches } => {
            factored_product_step(current, k, b, branches)
        }
        TrigEqForm::LinearFamilies { families } => linear_families_step(current, families),
        TrigEqForm::NoSolution => return Ok(None),
    };
    let Some(main) = main else {
        return Ok(None);
    };
    extra.push((None, conclusion));
    Ok(Some(KernelOutcome {
        step: main,
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps: extra,
    }))
}

fn factored_product_step(
    current: &Expr,
    k: &Rat,
    b: &Expr,
    branches: &[(FuncKind, QuadSurd)],
) -> Option<KernelStep> {
    let var = current.free_symbols().into_iter().next()?;
    let kx = if k.is_one() {
        Expr::Symbol(var)
    } else {
        Expr::mul(vec![rat_expr(k), Expr::Symbol(var)])
    };
    let arg = if is_zero_expr(b) {
        kx
    } else {
        Expr::add(vec![kx, b.clone()])
    };
    let lines: Vec<CalcLine> = branches
        .iter()
        .map(|(func, value)| {
            chain_line(Expr::func(*func, vec![arg.clone()]), vec![value.to_expr()])
        })
        .collect();
    (!lines.is_empty())
        .then(|| eq_step(current, "trig_eq_subst_quad", lines))
        .flatten()
}

fn linear_families_step(current: &Expr, families: &[(Expr, Expr)]) -> Option<KernelStep> {
    if families.is_empty() {
        return None;
    }
    let mut lines = Vec::new();
    for (index, (base, _)) in families.iter().enumerate() {
        lines.push(expr_chain(
            detail_symbol(&format!("x_{}", index + 1), current),
            vec![base.clone()],
        ));
    }
    lines.push(expr_chain(
        detail_symbol("T", current),
        vec![first_period(families)],
    ));
    eq_step(current, "trig_eq_principal_angle", lines)
}
