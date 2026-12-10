//! Exact trigonometric identities: `pi/12` grid, rational-`pi` angle-sum /
//! product-to-sum / cofunction simplification, double-angle reductions,
//! tangent sum identity, and symbolic angle-sum/phase-shift identities.

use std::collections::BTreeMap;

use crate::ast::{Answer, Expr, FuncKind, MathConst, Obligation, Step, Unsupported};
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep};
use super::m3_trig_angles::{
    const_rat, fold_pi, neg, pi_expr, pi_rat, special_sin_cos_val, special_tan_val,
};
use super::poly_extract::rat_expr;

/// Evaluates an exact closed trigonometric expression via textbook identities.
pub(crate) fn evaluate_exact(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(expr) = exact_inv_shortcut(current)? {
        return make_outcome(current, None, expr);
    }
    if let Some((mid, final_expr)) = exact_double_angle(current)? {
        return make_outcome(current, Some(mid), final_expr);
    }
    if let Some((mid, final_expr)) = exact_tan_sum(current)? {
        return make_outcome(current, Some(mid), final_expr);
    }
    if let Some((mid, final_expr)) = exact_pi_linear_combination(current)? {
        return make_outcome(current, mid, final_expr);
    }
    if let Some(final_expr) = exact_twelfth_tan_cot(current)? {
        return make_outcome(current, None, final_expr);
    }
    Ok(None)
}

/// Applies symbolic phase-shift and 2-term angle-sum/difference identities.
pub(crate) fn symbolic_rewrite(expr: &Expr) -> Option<Expr> {
    super::m3_trig_angles::symbolic_rewrite(expr)
}

fn make_outcome(
    current: &Expr,
    mid: Option<Expr>,
    final_expr: Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let after = canon_expand(&final_expr)?;
    if after == *current || crate::verify::is_no_op(current, &after) {
        return Ok(None);
    }
    let make_step = |target: Expr| KernelStep {
        after: target,
        obligation: Obligation::TrigIdentity,
        args: vec![current.clone()],
        kind: Step::default_kind_for(&Obligation::TrigIdentity),
        rule: Some("kernel_trig_evaluate"),
        detail: None,
        substeps: Vec::new(),
    };
    if let Some(mid_expr) = mid {
        // Keep the intermediate trig form un-canonicalized so `canon` does not fold it away.
        if mid_expr != *current
            && mid_expr != after
            && !crate::verify::is_no_op(current, &mid_expr)
            && !crate::verify::is_no_op(&mid_expr, &after)
        {
            let first = make_step(mid_expr);
            let second = make_step(after.clone());
            return Ok(Some(KernelOutcome {
                step: first,
                answer: Some(Answer::Expr(after)),
                guards: Vec::new(),
                extra_steps: vec![(second.rule, second)],
            }));
        }
    }
    Ok(Some(KernelOutcome {
        step: make_step(after.clone()),
        answer: Some(Answer::Expr(after)),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

fn exact_inv_shortcut(expr: &Expr) -> Result<Option<Expr>, Unsupported> {
    if let Expr::Func(FuncKind::Cot, args) = expr
        && let [Expr::Func(FuncKind::Acot, inner)] = args.as_slice()
        && let [u] = inner.as_slice()
    {
        return Ok(Some(u.clone()));
    }
    if let Expr::Add(items) = expr
        && let [a, b] = items.as_slice()
        && let (Expr::Func(FuncKind::Atan, a_args), Expr::Func(FuncKind::Atan, b_args)) = (a, b)
        && let ([u], [v]) = (a_args.as_slice(), b_args.as_slice())
        && let (Some(ru), Some(rv)) = (const_rat(u), const_rat(v))
        && ru.checked_mul(&rv).ok() == Some(Rat::one())
    {
        let sign = if ru.is_positive() { 1 } else { -1 };
        return Ok(Some(Expr::mul(vec![
            Expr::rat(sign, 2),
            Expr::constant(MathConst::Pi),
        ])));
    }
    Ok(None)
}

fn exact_double_angle(expr: &Expr) -> Result<Option<(Expr, Expr)>, Unsupported> {
    if let Expr::Mul(items) = expr {
        let mut coeff = Rat::one();
        let (mut sin_arg, mut cos_arg) = (None, None);
        for item in items {
            if let Some(r) = const_rat(item) {
                coeff = coeff.checked_mul(&r).ok().unwrap_or(coeff);
            } else if let Expr::Func(FuncKind::Sin, args) = item
                && args.len() == 1
                && sin_arg.is_none()
            {
                sin_arg = Some(args[0].clone());
            } else if let Expr::Func(FuncKind::Cos, args) = item
                && args.len() == 1
                && cos_arg.is_none()
            {
                cos_arg = Some(args[0].clone());
            } else {
                return Ok(None);
            }
        }
        if let (Some(sa), Some(ca)) = (sin_arg, cos_arg)
            && let (Some(ra), Some(rb)) = (pi_rat(&sa), pi_rat(&ca))
            && ra == rb
        {
            let doubled = ra.checked_mul(&Rat::from_i64(2)).ok();
            if let Some(d) = doubled
                && let Some(val) = special_sin_cos_val(FuncKind::Sin, &d)
            {
                let half = coeff.checked_div(&Rat::from_i64(2)).ok().unwrap_or(coeff);
                let sin_2u = Expr::func(FuncKind::Sin, vec![pi_expr(&d)]);
                let mid = scaled_trig(&half, sin_2u);
                let out = Expr::mul(vec![rat_expr(&half), val]);
                return Ok(Some((mid, out)));
            }
        }
    }
    if let Expr::Add(items) = expr
        && let [a, b] = items.as_slice()
        && let (Some((sa, ka, ua)), Some((sb, kb, ub))) = (signed_trig_sq(a), signed_trig_sq(b))
        && ua == ub
        && sa == -sb
        && ka != kb
        && let Some(r) = pi_rat(&ua)
        && let Some(d) = r.checked_mul(&Rat::from_i64(2)).ok()
        && let Some(val) = special_sin_cos_val(FuncKind::Cos, &d)
    {
        let sign = if (ka == FuncKind::Cos && sa > 0) || (kb == FuncKind::Cos && sb > 0) {
            1
        } else {
            -1
        };
        let cos_2u = Expr::func(FuncKind::Cos, vec![pi_expr(&d)]);
        let mid = if sign < 0 { neg(cos_2u) } else { cos_2u };
        let out = if sign < 0 { neg(val) } else { val };
        return Ok(Some((mid, out)));
    }
    Ok(None)
}

fn signed_trig_sq(expr: &Expr) -> Option<(i8, FuncKind, Expr)> {
    let (sign, inner) = match expr {
        Expr::Mul(items)
            if items.len() == 2
                && matches!(items[0], Expr::Int(ref v) if v.to_i64() == Some(-1)) =>
        {
            (-1i8, &items[1])
        }
        Expr::Mul(items)
            if items.len() == 2
                && matches!(items[1], Expr::Int(ref v) if v.to_i64() == Some(-1)) =>
        {
            (-1i8, &items[0])
        }
        other => (1i8, other),
    };
    let Expr::Pow(base, exp) = inner else {
        return None;
    };
    if !matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(2)) {
        return None;
    }
    let Expr::Func(kind, args) = base.as_ref() else {
        return None;
    };
    if !matches!(kind, FuncKind::Sin | FuncKind::Cos) || args.len() != 1 {
        return None;
    }
    Some((sign, *kind, args[0].clone()))
}

/// Evaluates `tan(A) + tan(B) + k * tan(A) * tan(B) = k` when `tan(A + B) = k`.
fn exact_tan_sum(expr: &Expr) -> Result<Option<(Expr, Expr)>, Unsupported> {
    let Expr::Add(items) = expr else {
        return Ok(None);
    };
    if items.len() != 3 {
        return Ok(None);
    }
    let mut singles = Vec::new();
    let mut product_term = None;
    for item in items {
        if let Expr::Func(FuncKind::Tan, args) = item
            && args.len() == 1
            && let Some(r) = pi_rat(&args[0])
        {
            singles.push(r);
        } else {
            product_term = Some(item);
        }
    }
    if singles.len() != 2 {
        return Ok(None);
    }
    let Some(Expr::Mul(factors)) = product_term else {
        return Ok(None);
    };
    let mut tans = Vec::new();
    let mut coeff_factors = Vec::new();
    for factor in factors {
        if let Expr::Func(FuncKind::Tan, args) = factor
            && args.len() == 1
            && let Some(r) = pi_rat(&args[0])
        {
            tans.push(r);
        } else {
            coeff_factors.push(factor.clone());
        }
    }
    if tans.len() != 2 || coeff_factors.is_empty() {
        return Ok(None);
    }
    let same = (tans[0] == singles[0] && tans[1] == singles[1])
        || (tans[0] == singles[1] && tans[1] == singles[0]);
    if !same {
        return Ok(None);
    }
    let sum_angle = singles[0].checked_add(&singles[1]).ok();
    let Some(sum_r) = sum_angle else {
        return Ok(None);
    };
    let coeff_expr = if coeff_factors.len() == 1 {
        coeff_factors.remove(0)
    } else {
        Expr::mul(coeff_factors)
    };
    let Some(tan_sum_val) = special_tan_val(&sum_r) else {
        return Ok(None);
    };
    if canon(&coeff_expr)? == canon(&tan_sum_val)? {
        let mid = Expr::func(FuncKind::Tan, vec![pi_expr(&sum_r)]);
        return Ok(Some((mid, tan_sum_val)));
    }
    Ok(None)
}

/// Evaluates linear combinations of `sin(r*pi)`, `cos(r*pi)`, and pairwise products via product-to-sum.
fn exact_pi_linear_combination(expr: &Expr) -> Result<Option<(Option<Expr>, Expr)>, Unsupported> {
    let terms = match expr {
        Expr::Add(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut acc: BTreeMap<(FuncKind, Rat), Rat> = BTreeMap::new();
    let mut const_sum = Rat::zero();
    for term in terms {
        if !accumulate_pi_term(term, &mut acc, &mut const_sum) {
            return Ok(None);
        }
    }
    let mut out_terms = Vec::new();
    let mut mid_terms = Vec::new();
    if !const_sum.is_zero() {
        out_terms.push(rat_expr(&const_sum));
        mid_terms.push(rat_expr(&const_sum));
    }
    for ((kind, angle), coeff) in acc {
        if coeff.is_zero() {
            continue;
        }
        let Some(val) = special_sin_cos_val(kind, &angle) else {
            return Ok(None);
        };
        out_terms.push(Expr::mul(vec![rat_expr(&coeff), val]));
        mid_terms.push(scaled_trig(&coeff, Expr::func(kind, vec![pi_expr(&angle)])));
    }
    let combined = match out_terms.len() {
        0 => Expr::int(0),
        1 => out_terms.remove(0),
        _ => Expr::add(out_terms),
    };
    let mid = if mid_terms.len() == 1 && terms.len() >= 2 {
        Some(mid_terms.remove(0))
    } else {
        None
    };
    Ok(Some((mid, combined)))
}

fn scaled_trig(coeff: &Rat, trig: Expr) -> Expr {
    if coeff.is_one() {
        trig
    } else if *coeff == Rat::from_i64(-1) {
        neg(trig)
    } else {
        Expr::mul(vec![rat_expr(coeff), trig])
    }
}

fn accumulate_pi_term(
    term: &Expr,
    acc: &mut BTreeMap<(FuncKind, Rat), Rat>,
    const_sum: &mut Rat,
) -> bool {
    let factors = match term {
        Expr::Mul(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut coeff = Rat::one();
    let mut trigs = Vec::new();
    for factor in factors {
        if let Some(r) = const_rat(factor) {
            let Ok(next) = coeff.checked_mul(&r) else {
                return false;
            };
            coeff = next;
        } else if let Expr::Func(kind, args) = factor
            && matches!(kind, FuncKind::Sin | FuncKind::Cos)
            && args.len() == 1
            && let Some(r) = pi_rat(&args[0])
        {
            trigs.push((*kind, r));
        } else {
            return false;
        }
    }
    match trigs.as_slice() {
        [] => {
            let Ok(next) = const_sum.checked_add(&coeff) else {
                return false;
            };
            *const_sum = next;
            true
        }
        [(kind, angle)] => add_canonical_trig(*kind, angle, &coeff, acc, const_sum),
        [(k1, a1), (k2, a2)] => {
            let Ok(half) = coeff.checked_div(&Rat::from_i64(2)) else {
                return false;
            };
            let (Ok(sum), Ok(diff)) = (a1.checked_add(a2), a1.checked_sub(a2)) else {
                return false;
            };
            match (k1, k2) {
                (FuncKind::Sin, FuncKind::Cos) => {
                    add_canonical_trig(FuncKind::Sin, &sum, &half, acc, const_sum)
                        && add_canonical_trig(FuncKind::Sin, &diff, &half, acc, const_sum)
                }
                (FuncKind::Cos, FuncKind::Sin) => {
                    add_canonical_trig(FuncKind::Sin, &sum, &half, acc, const_sum)
                        && add_canonical_trig(FuncKind::Sin, &diff, &half.neg_val(), acc, const_sum)
                }
                (FuncKind::Cos, FuncKind::Cos) => {
                    add_canonical_trig(FuncKind::Cos, &diff, &half, acc, const_sum)
                        && add_canonical_trig(FuncKind::Cos, &sum, &half, acc, const_sum)
                }
                (FuncKind::Sin, FuncKind::Sin) => {
                    add_canonical_trig(FuncKind::Cos, &diff, &half, acc, const_sum)
                        && add_canonical_trig(FuncKind::Cos, &sum, &half.neg_val(), acc, const_sum)
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn add_canonical_trig(
    kind: FuncKind,
    angle: &Rat,
    coeff: &Rat,
    acc: &mut BTreeMap<(FuncKind, Rat), Rat>,
    const_sum: &mut Rat,
) -> bool {
    let Some((k, q, sign)) = fold_pi(kind, angle) else {
        return false;
    };
    let signed = if sign < 0 {
        coeff.neg_val()
    } else {
        coeff.clone()
    };
    if q.is_zero() {
        if k == FuncKind::Cos {
            let Ok(next) = const_sum.checked_add(&signed) else {
                return false;
            };
            *const_sum = next;
        }
        return true;
    }
    let entry = acc.entry((k, q)).or_insert_with(Rat::zero);
    let Ok(next) = entry.checked_add(&signed) else {
        return false;
    };
    *entry = next;
    true
}

fn exact_twelfth_tan_cot(expr: &Expr) -> Result<Option<Expr>, Unsupported> {
    let Expr::Func(kind, args) = expr else {
        return Ok(None);
    };
    let [arg] = args.as_slice() else {
        return Ok(None);
    };
    let Some(r) = pi_rat(arg) else {
        return Ok(None);
    };
    match kind {
        FuncKind::Tan => Ok(special_tan_val(&r)),
        FuncKind::Cot => {
            let Some(t) = special_tan_val(&r) else {
                return Ok(None);
            };
            Ok(Some(Expr::pow(t, Expr::int(-1))))
        }
        _ => Ok(None),
    }
}
