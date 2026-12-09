//! Double-angle and factored product trigonometric equation reductions.

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::m3_trig_eq_forms::{
    TrigEqForm, flatten_add, from_expanded, linear_argument, pythagorean, rational,
    split_coefficient, surd_of, within_unit,
};

/// Reduces double-angle `cos(2u)`/`sin(2u)` and `sin(u)*cos(u)` equations.
pub(super) fn classify_double_angle(expanded: &Expr, var: &SymbolId) -> Option<TrigEqForm> {
    if let Some((single, double)) = double_angle_pair(expanded, var) {
        for replacement in [cos_double_to_sin(&single), cos_double_to_cos(&single)] {
            let rewritten = replace_trig_call(expanded, FuncKind::Cos, &double, &replacement);
            if rewritten != *expanded
                && let Ok(norm) = canon_expand(&rewritten)
                && let Some(form) = from_expanded(&norm, var).or_else(|| {
                    pythagorean(&norm, var)
                        .and_then(|pyth| canon_expand(&pyth).ok())
                        .and_then(|pyth| from_expanded(&pyth, var))
                })
            {
                return Some(form);
            }
        }
        let expanded_sin = replace_trig_call(
            expanded,
            FuncKind::Sin,
            &double,
            &sin_double_to_product(&single),
        );
        if expanded_sin != *expanded
            && let Ok(norm) = canon_expand(&expanded_sin)
            && let Some(form) = classify_sin_cos_product(&norm, var)
        {
            return Some(form);
        }
    }
    classify_sin_cos_product(expanded, var)
}

fn cos_double_to_sin(u: &Expr) -> Expr {
    Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![
            Expr::int(-2),
            Expr::pow(Expr::func(FuncKind::Sin, vec![u.clone()]), Expr::int(2)),
        ]),
    ])
}

fn cos_double_to_cos(u: &Expr) -> Expr {
    Expr::add(vec![
        Expr::mul(vec![
            Expr::int(2),
            Expr::pow(Expr::func(FuncKind::Cos, vec![u.clone()]), Expr::int(2)),
        ]),
        Expr::int(-1),
    ])
}

fn sin_double_to_product(u: &Expr) -> Expr {
    Expr::mul(vec![
        Expr::int(2),
        Expr::func(FuncKind::Sin, vec![u.clone()]),
        Expr::func(FuncKind::Cos, vec![u.clone()]),
    ])
}

/// Finds a linear argument pair `(u, 2*u)` occurring among `sin`/`cos` calls.
fn double_angle_pair(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let mut args = Vec::new();
    collect_sin_cos_args(expr, &mut args);
    let mut parsed = Vec::new();
    for arg in args {
        if let Some((k, b)) = linear_argument(&arg, var)
            && !parsed.iter().any(|(_, _, existing)| *existing == arg)
        {
            parsed.push((k, b, arg));
        }
    }
    for (k1, b1, arg1) in &parsed {
        let Ok(two_k) = Rat::from_i64(2).checked_mul(k1) else {
            continue;
        };
        let Ok(two_b) = canon(&Expr::mul(vec![Expr::int(2), b1.clone()])) else {
            continue;
        };
        for (k2, b2, arg2) in &parsed {
            if *k2 != two_k {
                continue;
            }
            let diff = Expr::add(vec![
                two_b.clone(),
                Expr::mul(vec![Expr::int(-1), b2.clone()]),
            ]);
            if canon(&diff).is_ok_and(|value| value == Expr::int(0)) {
                return Some((arg1.clone(), arg2.clone()));
            }
        }
    }
    None
}

fn collect_sin_cos_args(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Func(FuncKind::Sin | FuncKind::Cos, args) if args.len() == 1 => {
            out.push(args[0].clone());
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            for item in items {
                collect_sin_cos_args(item, out);
            }
        }
        Expr::Pow(base, exponent) => {
            collect_sin_cos_args(base, out);
            collect_sin_cos_args(exponent, out);
        }
        Expr::Func(_, args) => {
            for arg in args {
                collect_sin_cos_args(arg, out);
            }
        }
        Expr::Rel(_, left, right) => {
            collect_sin_cos_args(left, out);
            collect_sin_cos_args(right, out);
        }
        _ => {}
    }
}

fn replace_trig_call(expr: &Expr, target_kind: FuncKind, target_arg: &Expr, with: &Expr) -> Expr {
    match expr {
        Expr::Func(kind, args)
            if *kind == target_kind && args.as_slice() == [target_arg.clone()] =>
        {
            with.clone()
        }
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| replace_trig_call(item, target_kind, target_arg, with))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| replace_trig_call(item, target_kind, target_arg, with))
                .collect(),
        ),
        Expr::Pow(base, exp) => Expr::pow(
            replace_trig_call(base, target_kind, target_arg, with),
            replace_trig_call(exp, target_kind, target_arg, with),
        ),
        other => other.clone(),
    }
}

#[derive(Default)]
struct SinCosQuad {
    sin_cos: Option<QuadSurd>,
    sin_sq: Option<QuadSurd>,
    cos_sq: Option<QuadSurd>,
    sin: Option<QuadSurd>,
    cos: Option<QuadSurd>,
    constant: Option<QuadSurd>,
}

fn add_surd(slot: &mut Option<QuadSurd>, value: &QuadSurd) -> Option<()> {
    let current = slot
        .take()
        .unwrap_or_else(|| QuadSurd::from_rat(&Rat::zero()));
    *slot = Some(current.checked_add(value).ok()?);
    Some(())
}

fn surd_or_zero(slot: &Option<QuadSurd>) -> QuadSurd {
    slot.clone()
        .unwrap_or_else(|| QuadSurd::from_rat(&Rat::zero()))
}

fn classify_sin_cos_product(expanded: &Expr, var: &SymbolId) -> Option<TrigEqForm> {
    let mut poly = SinCosQuad::default();
    let mut argument: Option<Expr> = None;
    for term in flatten_add(expanded) {
        let (coeff, core) = split_coefficient(&term);
        if core.free_symbols().is_empty() {
            add_surd(&mut poly.constant, &surd_of(&term)?)?;
            continue;
        }
        let (kind, arg) = classify_monomial(&core)?;
        if argument.as_ref().is_some_and(|existing| *existing != arg) {
            return None;
        }
        argument.get_or_insert(arg);
        match kind {
            MonoKind::SinCos => add_surd(&mut poly.sin_cos, &coeff)?,
            MonoKind::SinSq => add_surd(&mut poly.sin_sq, &coeff)?,
            MonoKind::CosSq => add_surd(&mut poly.cos_sq, &coeff)?,
            MonoKind::Sin => add_surd(&mut poly.sin, &coeff)?,
            MonoKind::Cos => add_surd(&mut poly.cos, &coeff)?,
        }
    }
    let arg = argument?;
    let (k, b) = linear_argument(&arg, var)?;
    let coeffs = SinCosCoeffs {
        sc: surd_or_zero(&poly.sin_cos),
        s2: surd_or_zero(&poly.sin_sq),
        c2: surd_or_zero(&poly.cos_sq),
        s1: surd_or_zero(&poly.sin),
        c1: surd_or_zero(&poly.cos),
        c0: surd_or_zero(&poly.constant),
    };
    if coeffs.sc.is_zero() {
        return None;
    }
    build_product_form(arg, k, b, &coeffs)
}

struct SinCosCoeffs {
    sc: QuadSurd,
    s2: QuadSurd,
    c2: QuadSurd,
    s1: QuadSurd,
    c1: QuadSurd,
    c0: QuadSurd,
}

fn neg_ratio(num: &QuadSurd, den: &QuadSurd) -> Option<QuadSurd> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    zero.checked_sub(num).ok()?.checked_div(den).ok()
}

fn build_product_form(argument: Expr, k: Rat, b: Expr, c: &SinCosCoeffs) -> Option<TrigEqForm> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    if c.s2.is_zero() && c.c2.is_zero() && c.c0.is_zero() {
        return build_linear_factor(k, b, c, zero);
    }
    if c.s1.is_zero() && c.c1.is_zero() && c.c0.is_zero() {
        return build_homogeneous_factor(argument, k, b, c, zero);
    }
    if c.s2.is_zero() && c.c2.is_zero() && c.s1.is_zero() && c.c1.is_zero() {
        let two_c0 = QuadSurd::from_rat(&Rat::from_i64(2))
            .checked_mul(&c.c0)
            .ok()?;
        let value = neg_ratio(&two_c0, &c.sc)?;
        if within_unit(&value) {
            return Some(TrigEqForm::Basic {
                func: FuncKind::Sin,
                k: Rat::from_i64(2).checked_mul(&k).ok()?,
                b: canon(&Expr::mul(vec![Expr::int(2), b])).ok()?,
                value,
            });
        }
    }
    None
}

fn build_linear_factor(k: Rat, b: Expr, c: &SinCosCoeffs, zero: QuadSurd) -> Option<TrigEqForm> {
    if c.s1.is_zero() && !c.c1.is_zero() {
        return Some(TrigEqForm::FactoredProduct {
            k,
            b,
            branches: vec![
                (FuncKind::Cos, zero),
                (FuncKind::Sin, neg_ratio(&c.c1, &c.sc)?),
            ],
        });
    }
    if c.c1.is_zero() && !c.s1.is_zero() {
        return Some(TrigEqForm::FactoredProduct {
            k,
            b,
            branches: vec![
                (FuncKind::Sin, zero),
                (FuncKind::Cos, neg_ratio(&c.s1, &c.sc)?),
            ],
        });
    }
    None
}

fn build_homogeneous_factor(
    argument: Expr,
    k: Rat,
    b: Expr,
    c: &SinCosCoeffs,
    zero: QuadSurd,
) -> Option<TrigEqForm> {
    if c.c2.is_zero() && !c.s2.is_zero() {
        return Some(TrigEqForm::FactoredProduct {
            k,
            b,
            branches: vec![
                (FuncKind::Sin, zero),
                (FuncKind::Tan, neg_ratio(&c.sc, &c.s2)?),
            ],
        });
    }
    if c.s2.is_zero() && !c.c2.is_zero() {
        return Some(TrigEqForm::FactoredProduct {
            k,
            b,
            branches: vec![
                (FuncKind::Cos, zero),
                (FuncKind::Tan, neg_ratio(&c.c2, &c.sc)?),
            ],
        });
    }
    if !c.s2.is_zero() && !c.c2.is_zero() {
        return Some(TrigEqForm::Quadratic {
            func: FuncKind::Tan,
            k,
            b,
            a: rational(&c.s2)?,
            linear: rational(&c.sc)?,
            constant: rational(&c.c2)?,
            argument,
        });
    }
    None
}

enum MonoKind {
    SinCos,
    SinSq,
    CosSq,
    Sin,
    Cos,
}

fn classify_monomial(core: &Expr) -> Option<(MonoKind, Expr)> {
    if let Expr::Func(FuncKind::Sin, args) = core
        && let [arg] = args.as_slice()
    {
        return Some((MonoKind::Sin, arg.clone()));
    }
    if let Expr::Func(FuncKind::Cos, args) = core
        && let [arg] = args.as_slice()
    {
        return Some((MonoKind::Cos, arg.clone()));
    }
    if let Expr::Pow(base, exp) = core
        && exp.as_ref() == &Expr::int(2)
    {
        return match base.as_ref() {
            Expr::Func(FuncKind::Sin, args) if args.len() == 1 => {
                Some((MonoKind::SinSq, args[0].clone()))
            }
            Expr::Func(FuncKind::Cos, args) if args.len() == 1 => {
                Some((MonoKind::CosSq, args[0].clone()))
            }
            _ => None,
        };
    }
    if let Expr::Mul(items) = core
        && items.len() == 2
        && let (Expr::Func(k1, a1), Expr::Func(k2, a2)) = (&items[0], &items[1])
        && a1.len() == 1
        && a2.len() == 1
        && a1[0] == a2[0]
    {
        return match (*k1, *k2) {
            (FuncKind::Sin, FuncKind::Cos) | (FuncKind::Cos, FuncKind::Sin) => {
                Some((MonoKind::SinCos, a1[0].clone()))
            }
            (FuncKind::Sin, FuncKind::Sin) => Some((MonoKind::SinSq, a1[0].clone())),
            (FuncKind::Cos, FuncKind::Cos) => Some((MonoKind::CosSq, a1[0].clone())),
            _ => None,
        };
    }
    None
}
