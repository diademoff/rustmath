//! Lifting, `Exp` sum expansion, and like-term proportionality matching for
//! `LinCombo` in `math-algebra`.
use super::super::logarithm::{Log, LogBase, LogRat};
use super::super::{Budget, Cover, Error, Form, Item, Poly, Q, Result};
use super::Exp;
use super::alg::{
    alg_add_const, alg_binary, alg_constant_value, alg_scale, const_alg, copy_alg,
    is_opaque_algebraic, is_tower_algebraic, strict_const, zero_alg,
};
use super::combine::combine_monomial_mul_div;
use super::factored::Factored;
use super::lin_combo::{LinCombo, LinTerm};
use super::poly::exact_log_int;
use math_kernel::op;

const MAX_EXPAND_EXP_DEG: usize = 8;

pub(super) fn copy_trans(item: &Item, b: &mut Budget) -> Result<Item> {
    match item {
        Item::Value(_, _) | Item::SameBase(_) => copy_alg(item, b),
        Item::Exp(e) => Ok(Item::Exp(Box::new(e.duplicate(b)?))),
        Item::SurdExp(s) => Ok(Item::SurdExp(Box::new(s.duplicate(b)?))),
        Item::VarExp(ve) => Ok(Item::VarExp(Box::new(ve.duplicate(b)?))),
        Item::Log(l) => Ok(Item::Log(Box::new(l.duplicate(b)?))),
        Item::Factored(f) => Ok(Item::Factored(Box::new(f.duplicate(b)?))),
        _ => Err(Error::Unsupported("unsupported linear-combination term")),
    }
}

pub(super) fn unit_exp_one() -> Exp {
    Exp {
        scale_base: Q::one(),
        scale_exp: Box::new(zero_alg()),
        ratio_base: Q::one(),
        ratio_exp: Box::new(zero_alg()),
        num: Poly::one(),
        den: Poly::one(),
        guards: Vec::new(),
        invalid: false,
    }
}

fn expand_single_exp_term(
    cover: &mut Cover,
    e: &Exp,
    k: usize,
    alg: Item,
    b: &mut Budget,
) -> Result<Option<LinTerm>> {
    if e.scale_base.is_one() && (k == 0 || e.ratio_base.is_one()) {
        return Ok(Some(LinTerm { alg, trans: None }));
    }
    let mut mono = unit_exp_one();
    mono.scale_base = e.scale_base.clone();
    *mono.scale_exp = copy_alg(&e.scale_exp, b)?;
    if k > 0 && !e.ratio_base.is_one() {
        let mut r_part = unit_exp_one();
        r_part.scale_base = e.ratio_base.clone();
        *r_part.scale_exp = alg_scale(cover, &e.ratio_exp, &Q::from(k as i64), b)?;
        let Some(prod) = combine_monomial_mul_div(cover, op::MUL, mono, r_part, b)? else {
            return Ok(None);
        };
        mono = prod;
    }
    let coeff = mono.num.coefficient(0);
    let alg_c = alg_scale(cover, &alg, &coeff, b)?;
    if mono.scale_base.is_one() {
        return Ok(Some(LinTerm {
            alg: alg_c,
            trans: None,
        }));
    }
    mono.num = Poly::one();
    mono.den = Poly::one();
    Ok(Some(LinTerm {
        alg: alg_c,
        trans: Some(Item::Exp(Box::new(mono))),
    }))
}

pub(super) fn expand_exp_terms(
    cover: &mut Cover,
    e: &Exp,
    alg_scale_item: &Item,
    b: &mut Budget,
) -> Result<Option<Vec<LinTerm>>> {
    if !e.den.is_constant()
        || !e.guards.is_empty()
        || e.num.degree().unwrap_or(0) > MAX_EXPAND_EXP_DEG
    {
        return Ok(None);
    }
    let den0 = e.den.coefficient(0);
    if den0.is_zero() {
        return Ok(None);
    }
    let mut out = Vec::new();
    for (k, raw_c) in e.num.coefficients().iter().enumerate() {
        if raw_c.is_zero() {
            continue;
        }
        let c = raw_c.div(&den0, b)?;
        let alg = alg_scale(cover, alg_scale_item, &c, b)?;
        let Some(term) = expand_single_exp_term(cover, e, k, alg, b)? else {
            return Ok(None);
        };
        out.push(term);
    }
    Ok(Some(out))
}

pub(super) fn mul_term_exp(
    cover: &mut Cover,
    trans: Option<Item>,
    em: &Exp,
    alg: &mut Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let mut out = match trans {
        None => em.duplicate(b)?,
        Some(Item::Exp(prev)) if prev.is_monomial() => {
            combine_monomial_mul_div(cover, op::MUL, *prev, em.duplicate(b)?, b)?
                .ok_or(Error::Unsupported("cannot multiply linear-combo exponent"))?
        }
        _ => return Err(Error::Unsupported("cannot multiply linear-combo term")),
    };
    let c = out.num.coefficient(0);
    if !c.is_one() {
        *alg = alg_scale(cover, alg, &c, b)?;
        out.num = Poly::one();
    }
    if out.scale_base.is_one() {
        Ok(None)
    } else {
        Ok(Some(Item::Exp(Box::new(out))))
    }
}

fn unwrap_log_exp_den(
    cover: &mut Cover,
    lr: &LogRat,
    a1: &Q,
    c0: &Q,
    alg_scale_item: &Item,
    b: &mut Budget,
) -> Result<Option<Vec<LinTerm>>> {
    let LogBase::Prim(r) = &lr.base else {
        return Ok(None);
    };
    let Item::Exp(ed) = lr.arg_den.as_ref() else {
        return Ok(None);
    };
    if !ed.is_monomial()
        || ed.scale_base != *r
        || !ed.num.is_constant()
        || !ed.den.is_constant()
        || ed.den.coefficient(0).is_zero()
        || !is_tower_algebraic(&ed.scale_exp)
    {
        return Ok(None);
    }
    let cd = ed.num.coefficient(0).div(&ed.den.coefficient(0), b)?;
    let Some(k_den) = exact_log_int(&cd, r, b)? else {
        return Ok(None);
    };
    let shift = alg_add_const(cover, &ed.scale_exp, &Q::from(k_den), b)?;
    let neg_a1 = a1.neg();
    let scaled_shift = alg_scale(cover, &shift, &neg_a1, b)?;
    let lin_alg = alg_add_const(cover, &scaled_shift, c0, b)?;
    let mut out = Vec::with_capacity(2);
    if !strict_const(&lr.arg_num, b)?.is_some_and(|c| c.is_one()) {
        let pure_log = LogRat {
            base: lr.base.duplicate(b)?,
            arg_num: Box::new(copy_alg(&lr.arg_num, b)?),
            arg_den: Box::new(const_alg(Q::one())),
            num: Poly::from_coefficients(vec![Q::zero(), Q::one()]),
            den: Poly::one(),
            guards: Vec::new(),
            invalid: lr.invalid,
        };
        out.push(LinTerm {
            alg: alg_scale(cover, alg_scale_item, a1, b)?,
            trans: Some(Item::Log(Box::new(Log::Rat(pure_log)))),
        });
    }
    out.push(LinTerm {
        alg: alg_binary(cover, op::MUL, alg_scale_item, &lin_alg, b)?,
        trans: None,
    });
    Ok(Some(out))
}

pub(super) fn expand_log_rat_terms(
    cover: &mut Cover,
    lr: &LogRat,
    alg_scale_item: &Item,
    b: &mut Budget,
) -> Result<Vec<LinTerm>> {
    if !lr.den.is_constant()
        || !lr.guards.is_empty()
        || lr.num.degree().unwrap_or(0) > 1
        || lr.den.coefficient(0).is_zero()
    {
        return Ok(vec![LinTerm {
            alg: copy_alg(alg_scale_item, b)?,
            trans: Some(Item::Log(Box::new(Log::Rat(lr.duplicate(b)?)))),
        }]);
    }
    let den0 = lr.den.coefficient(0);
    let c0 = lr.num.coefficient(0).div(&den0, b)?;
    let a1 = lr.num.coefficient(1).div(&den0, b)?;
    if a1.is_zero() {
        return Ok(vec![LinTerm {
            alg: alg_scale(cover, alg_scale_item, &c0, b)?,
            trans: None,
        }]);
    }
    if let Some(terms) = unwrap_log_exp_den(cover, lr, &a1, &c0, alg_scale_item, b)? {
        return Ok(terms);
    }
    if !c0.is_zero() {
        let mut pure = lr.duplicate(b)?;
        pure.num = Poly::from_coefficients(vec![Q::zero(), Q::one()]);
        pure.den = Poly::one();
        return Ok(vec![
            LinTerm {
                alg: alg_scale(cover, alg_scale_item, &a1, b)?,
                trans: Some(Item::Log(Box::new(Log::Rat(pure)))),
            },
            LinTerm {
                alg: alg_scale(cover, alg_scale_item, &c0, b)?,
                trans: None,
            },
        ]);
    }
    Ok(vec![LinTerm {
        alg: copy_alg(alg_scale_item, b)?,
        trans: Some(Item::Log(Box::new(Log::Rat(lr.duplicate(b)?)))),
    }])
}

fn build_factored_terms(
    cover: &mut Cover,
    alg: Item,
    exp_mono: Option<Exp>,
    extra_trans: Option<&Item>,
    invalid: &mut bool,
    b: &mut Budget,
) -> Result<Option<Vec<LinTerm>>> {
    Ok(match (extra_trans, exp_mono) {
        (None, None) => Some(vec![LinTerm { alg, trans: None }]),
        (None, Some(em)) if em.scale_base.is_one() => Some(vec![LinTerm { alg, trans: None }]),
        (None, Some(em)) => Some(vec![LinTerm {
            alg,
            trans: Some(Item::Exp(Box::new(em))),
        }]),
        (Some(Item::Exp(e)), None) => {
            *invalid |= e.invalid;
            expand_exp_terms(cover, e, &alg, b)?
        }
        (Some(Item::Exp(e)), Some(em)) => {
            *invalid |= e.invalid;
            let Some(mut ts) = expand_exp_terms(cover, e, &alg, b)? else {
                return Ok(None);
            };
            for t in &mut ts {
                t.trans = mul_term_exp(cover, t.trans.take(), &em, &mut t.alg, b)?;
            }
            Some(ts)
        }
        (Some(Item::Log(l)), None) if matches!(l.as_ref(), Log::Rat(_)) => {
            let Log::Rat(lr) = l.as_ref() else {
                return Ok(None);
            };
            *invalid |= lr.invalid;
            Some(expand_log_rat_terms(cover, lr, &alg, b)?)
        }
        (Some(tr), None) => Some(vec![LinTerm {
            alg,
            trans: Some(copy_trans(tr, b)?),
        }]),
        (Some(_), Some(_)) => None,
    })
}

fn finish_factored_pair(
    alg: Item,
    l1: &Item,
    l2: &Item,
    invalid: bool,
    b: &mut Budget,
) -> Result<LinCombo> {
    let pair = Factored::combine(op::MUL, l1, l2, b)?;
    let mut out = LinCombo {
        terms: vec![LinTerm {
            alg,
            trans: Some(Item::Factored(Box::new(pair))),
        }],
        invalid,
    };
    out.drop_zero_terms(b)?;
    Ok(out)
}

fn is_log_rat(item: &Item) -> bool {
    matches!(item, Item::Log(l) if matches!(l.as_ref(), Log::Rat(_)))
}

fn merge_exp_mono(
    cover: &mut Cover,
    prev: Option<Exp>,
    e: &Exp,
    b: &mut Budget,
) -> Result<Option<Exp>> {
    match prev {
        None => Ok(Some(e.duplicate(b)?)),
        Some(p) => combine_monomial_mul_div(cover, op::MUL, p, e.duplicate(b)?, b),
    }
}

fn finish_factored_lift(
    cover: &mut Cover,
    mut alg: Item,
    mut exp_mono: Option<Exp>,
    extra: (Option<&Item>, Option<&Item>),
    den: &[(Item, bool)],
    mut invalid: bool,
    b: &mut Budget,
) -> Result<Option<LinCombo>> {
    for (d, _) in den {
        alg = alg_binary(cover, op::DIV, &alg, d, b)?;
    }
    if let (Some(l1), Some(l2)) = extra {
        return exp_mono
            .is_none()
            .then(|| finish_factored_pair(alg, l1, l2, invalid, b))
            .transpose();
    }
    if let Some(em) = &mut exp_mono {
        let c = em.num.coefficient(0);
        if !c.is_one() {
            alg = alg_scale(cover, &alg, &c, b)?;
            em.num = Poly::one();
        }
    }
    let Some(terms) = build_factored_terms(cover, alg, exp_mono, extra.0, &mut invalid, b)? else {
        return Ok(None);
    };
    let mut out = LinCombo { terms, invalid };
    out.drop_zero_terms(b)?;
    Ok(Some(out))
}

pub(super) fn lift_factored(
    cover: &mut Cover,
    f: &Factored,
    b: &mut Budget,
) -> Result<Option<LinCombo>> {
    let den_ok = f
        .den
        .iter()
        .all(|(d, even)| !*even && matches!(d, Item::Value(Form::PLAIN, _)));
    if !f.exact || !f.guards.is_empty() || f.num.iter().any(|(_, even)| *even) || !den_ok {
        return Ok(None);
    }
    f.domain_cuts(cover, b)?;
    let zero_den = f.den.iter().any(|(d, _)| {
        alg_constant_value(d, b)
            .ok()
            .flatten()
            .is_some_and(|c| c.is_zero())
    });
    if f.sign == 0 || zero_den {
        return Ok(Some(LinCombo {
            terms: Vec::new(),
            invalid: f.invalid || zero_den,
        }));
    }
    let mut alg = const_alg(Q::from(i64::from(f.sign)));
    let (mut exp_mono, mut extra_trans, mut second_log, mut invalid) =
        (None::<Exp>, None, None, f.invalid);
    for (part, _) in &f.num {
        if is_tower_algebraic(part) {
            alg = alg_binary(cover, op::MUL, &alg, part, b)?;
        } else if let Item::Exp(e) = part
            && e.is_monomial()
        {
            invalid |= e.invalid;
            let Some(next) = merge_exp_mono(cover, exp_mono, e, b)? else {
                return Ok(None);
            };
            exp_mono = Some(next);
        } else if extra_trans.is_none()
            && (matches!(part, Item::Exp(_) | Item::SurdExp(_) | Item::VarExp(_))
                || is_log_rat(part)
                || is_opaque_algebraic(part))
        {
            extra_trans = Some(part);
        } else if second_log.is_none()
            && exp_mono.is_none()
            && extra_trans.is_some_and(is_log_rat)
            && is_log_rat(part)
        {
            second_log = Some(part);
        } else {
            return Ok(None);
        }
    }
    finish_factored_lift(
        cover,
        alg,
        exp_mono,
        (extra_trans, second_log),
        &f.den,
        invalid,
        b,
    )
}

pub(in crate::lower) fn trans_proportional_ratio(
    cover: &mut Cover,
    t1: &Option<Item>,
    t2: &Option<Item>,
    b: &mut Budget,
) -> Result<Option<Q>> {
    match (t1, t2) {
        (None, None) => Ok(Some(Q::one())),
        (Some(Item::Exp(e1)), Some(Item::Exp(e2))) if e1.is_monomial() && e2.is_monomial() => {
            let mut probe = Cover::default();
            let Some(r) = combine_monomial_mul_div(
                &mut probe,
                op::DIV,
                e2.duplicate(b)?,
                e1.duplicate(b)?,
                b,
            )?
            else {
                return Ok(None);
            };
            if r.scale_base.is_one()
                && r.ratio_base.is_one()
                && r.num.is_constant()
                && r.den.is_constant()
                && !r.den.coefficient(0).is_zero()
                && r.guards.is_empty()
            {
                let c = r.num.coefficient(0).div(&r.den.coefficient(0), b)?;
                return Ok((!c.is_zero()).then_some(c));
            }
            Ok(None)
        }
        (Some(Item::Log(l1)), Some(Item::Log(l2)))
            if matches!(l1.as_ref(), Log::Rat(_)) && matches!(l2.as_ref(), Log::Rat(_)) =>
        {
            log_proportional_ratio(cover, l1, l2, b)
        }
        (Some(Item::VarExp(v1)), Some(Item::VarExp(v2))) => {
            let mut probe = Cover::default();
            let same = super::varexp::is_same_item(&mut probe, &v1.base, &v2.base, b)?
                && super::varexp::is_same_item(&mut probe, &v1.exp, &v2.exp, b)?;
            Ok(same.then(Q::one))
        }
        (Some(a), Some(d)) if super::super::power::same_opaque_scalar(a, d) => Ok(Some(Q::one())),
        _ => Ok(None),
    }
}

fn log_proportional_ratio(
    cover: &mut Cover,
    l1: &Log,
    l2: &Log,
    b: &mut Budget,
) -> Result<Option<Q>> {
    let v1 = Item::Log(Box::new(l1.duplicate(b)?));
    let v2 = Item::Log(Box::new(l2.duplicate(b)?));
    let mut probe = Cover::default();
    let Ok(Some(q_rat)) = LogRat::combine_item(&mut probe, op::DIV, &v2, &v1, b) else {
        return Ok(None);
    };
    if !q_rat.num.is_constant() || !q_rat.den.is_constant() || q_rat.den.coefficient(0).is_zero() {
        return Ok(None);
    }
    let c = q_rat.num.coefficient(0).div(&q_rat.den.coefficient(0), b)?;
    if c.is_zero() {
        return Ok(None);
    }
    let scaled_v1 = probe.log_binary(op::MUL, &const_alg(c.clone()), &v1, b)?;
    let Ok(Some(diff)) = LogRat::combine_item(cover, op::SUB, &v2, &scaled_v1, b) else {
        return Ok(None);
    };
    if !diff.num.is_zero()
        || !diff.den.is_constant()
        || diff.den.coefficient(0).is_zero()
        || !diff.guards.is_empty()
    {
        return Ok(None);
    }
    diff.domain_cuts(cover, b)?;
    Ok(Some(c))
}
