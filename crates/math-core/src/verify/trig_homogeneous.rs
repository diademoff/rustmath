//! Independent TCB verification of generalized homogeneous and rational-tangent
//! trigonometric equations in projective coordinates `(s, c) = (sin(k*x), cos(k*x))`.
#![forbid(unsafe_code)]

use super::obligations::VerificationContext;
use super::trig_hom_proj::{
    Poles, RatSC, base_frequency, formal_quarter_pi_square, homogenize_to_tan_poly, mark_poly_pole,
    neg_poly, parse_angle, rat_of, sin_cos_for,
};
use crate::ast::{Answer, Completeness, Expr, FuncKind, RelOp, Step, StepKind, SymbolId};
use crate::canon::surd::QuadSurd as Q;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

fn formal_trig_atom(
    kind: FuncKind,
    arg: &Expr,
    x: &SymbolId,
    freq: &Rat,
    poles: &mut Poles,
) -> Option<RatSC> {
    let (slope, q) = parse_angle(arg, x)?;
    let ratio = slope.checked_div(freq).ok()?;
    let mult = ratio
        .is_integer()
        .then(|| ratio.numer().to_i64())
        .flatten()?;
    let (sin_e, cos_e) = sin_cos_for(mult, q)?;
    match kind {
        FuncKind::Sin => Some(RatSC::from_poly(sin_e)),
        FuncKind::Cos => Some(RatSC::from_poly(cos_e)),
        FuncKind::Tan => {
            mark_poly_pole(&cos_e, poles)?;
            Some(RatSC {
                num: sin_e,
                den: cos_e,
            })
        }
        FuncKind::Cot => {
            mark_poly_pole(&sin_e, poles)?;
            Some(RatSC {
                num: cos_e,
                den: sin_e,
            })
        }
        FuncKind::Sec => {
            mark_poly_pole(&cos_e, poles)?;
            Some(RatSC {
                num: MultiPoly::one(),
                den: cos_e,
            })
        }
        FuncKind::Csc => {
            mark_poly_pole(&sin_e, poles)?;
            Some(RatSC {
                num: MultiPoly::one(),
                den: sin_e,
            })
        }
        _ => None,
    }
}

fn formal_pow_sc(b: &Expr, k: &Expr, x: &SymbolId, freq: &Rat, poles: &mut Poles) -> Option<RatSC> {
    let p = rat_of(k)?
        .is_integer()
        .then(|| rat_of(k)?.numer().to_i64())
        .flatten()?;
    if !(-6..=6).contains(&p) || p == 0 {
        return None;
    }
    let (mut base, exp_count) = if p % 2 == 0
        && let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = b
        && args.len() == 1
        && parse_angle(&args[0], x).is_none()
        && let Some(sq) = formal_quarter_pi_square(*kind, &args[0], x, freq)
    {
        (sq, p.unsigned_abs() / 2)
    } else {
        (formal_sc(b, x, freq, poles)?, p.unsigned_abs())
    };
    if p < 0 {
        if base.num.is_zero() {
            return None;
        }
        mark_poly_pole(&base.num, poles)?;
        base = RatSC {
            num: base.den,
            den: base.num,
        };
    }
    let mut acc = base.clone();
    for _ in 1..exp_count {
        acc = acc.mul(&base)?;
    }
    Some(acc)
}

pub(super) fn formal_sc(e: &Expr, x: &SymbolId, freq: &Rat, poles: &mut Poles) -> Option<RatSC> {
    if let Some(r) = rat_of(e) {
        return Some(RatSC::from_poly(MultiPoly::constant(r)));
    }
    match e {
        Expr::Func(kind, args) if args.len() == 1 => {
            formal_trig_atom(*kind, &args[0], x, freq, poles)
        }
        Expr::Add(v) if !v.is_empty() => {
            let mut acc = formal_sc(&v[0], x, freq, poles)?;
            for item in &v[1..] {
                acc = acc.add(&formal_sc(item, x, freq, poles)?)?;
            }
            Some(acc)
        }
        Expr::Mul(v) if !v.is_empty() => {
            let mut acc = RatSC::from_poly(MultiPoly::one());
            for item in v {
                acc = acc.mul(&formal_sc(item, x, freq, poles)?)?;
            }
            Some(acc)
        }
        Expr::Pow(b, k) => formal_pow_sc(b, k, x, freq, poles),
        _ => None,
    }
}

struct ProjectedTrig {
    freq: Rat,
    poly: crate::poly::unipoly::UniPoly,
    pole: bool,
    mixed: bool,
    poles: Poles,
}

fn project_poly_at_freq(a: &Expr, b: &Expr, x: &SymbolId, freq: Rat) -> Option<ProjectedTrig> {
    let mut poles = Poles::default();
    let (la, rb) = (
        formal_sc(a, x, &freq, &mut poles)?,
        formal_sc(b, x, &freq, &mut poles)?,
    );
    let p = la
        .add(&RatSC {
            num: neg_poly(&rb.num)?,
            den: rb.den,
        })?
        .num;
    let (poly, has_cos_root) = homogenize_to_tan_poly(&p, 12)?;
    let pole = has_cos_root && !poles.cos;
    let mixed = p.terms().keys().any(|m| m.len() == 2);
    Some(ProjectedTrig {
        freq,
        poly,
        pole,
        mixed,
        poles,
    })
}

fn project_poly(e: &Expr, x: &SymbolId) -> Option<ProjectedTrig> {
    if e.node_count() > 220 || e.depth() > 22 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, a, b) = e else {
        return None;
    };
    let (freq, can_halve) = base_frequency(e, x)?;
    if let Some(res) = project_poly_at_freq(a, b, x, freq.clone()) {
        return Some(res);
    }
    if can_halve {
        let half = freq.checked_div(&Rat::from_i64(2)).ok()?;
        return project_poly_at_freq(a, b, x, half);
    }
    None
}

fn extract_claimed_product(relation: &Expr, x: &SymbolId, freq: &Rat) -> Option<(Vec<Q>, bool)> {
    let Expr::Rel(RelOp::Eq, l, r) = relation else {
        return None;
    };
    if **r != Expr::int(0) {
        return None;
    }
    let items = match l.as_ref() {
        Expr::Mul(v) => v.as_slice(),
        e => std::slice::from_ref(e),
    };
    let mut roots = Vec::new();
    let mut has_cos = false;
    for term in items {
        if is_trig_u(term, FuncKind::Cos, x, freq) {
            if has_cos {
                return None;
            }
            has_cos = true;
            continue;
        }
        if is_trig_u(term, FuncKind::Sin, x, freq) {
            roots.push(Q::from_rat(&Rat::zero()));
            continue;
        }
        let Expr::Add(args) = term else { return None };
        let [s, Expr::Mul(v)] = args.as_slice() else {
            return None;
        };
        let [minus, value, c] = v.as_slice() else {
            return None;
        };
        if !is_trig_u(s, FuncKind::Sin, x, freq)
            || !is_trig_u(c, FuncKind::Cos, x, freq)
            || *minus != Expr::int(-1)
        {
            return None;
        }
        roots.push(Q::try_from_expr(value).ok()??);
    }
    Some((roots, has_cos))
}

fn factor_for_root(
    claimed: &[Q],
    used: &mut [bool],
    i: usize,
) -> Option<crate::poly::unipoly::UniPoly> {
    use crate::poly::unipoly::UniPoly;
    let r = &claimed[i];
    if r.b().is_zero() {
        used[i] = true;
        return UniPoly::from_coeffs(vec![r.a().neg_val(), Rat::one()]).ok();
    }
    let j = ((i + 1)..claimed.len()).find(|&k| {
        !used[k]
            && claimed[k].a() == r.a()
            && claimed[k].d() == r.d()
            && claimed[k]
                .b()
                .checked_add(r.b())
                .ok()
                .is_some_and(|s| s.is_zero())
    })?;
    used[i] = true;
    used[j] = true;
    let a2 = r.a().checked_mul(r.a()).ok()?;
    let b2d = r
        .b()
        .checked_mul(r.b())
        .and_then(|b2| b2.checked_mul(&Rat::from_int(r.d().clone())))
        .ok()?;
    let c0 = a2.checked_sub(&b2d).ok()?;
    let c1 = r.a().checked_mul(&Rat::from_i64(-2)).ok()?;
    UniPoly::from_coeffs(vec![c0, c1, Rat::one()]).ok()
}

fn pole_excludes(poles: &Poles, root: &Q) -> bool {
    let one = Q::from_rat(&Rat::one());
    let neg_one = Q::from_rat(&Rat::from_i64(-1));
    if (poles.sin && root.is_zero()) || (poles.pm1 && (root == &one || root == &neg_one)) {
        return true;
    }
    poles.extra.iter().any(|poly| {
        let Some(deg) = poly.degree() else {
            return true;
        };
        let mut acc = Q::from_rat(&Rat::zero());
        for k in (0..=deg).rev() {
            let Ok(next) = acc
                .checked_mul(root)
                .and_then(|p| p.checked_add(&Q::from_rat(&poly.coeff(k))))
            else {
                return false;
            };
            acc = next;
        }
        acc.is_zero()
    })
}

fn certify_claimed_roots(proj: &ProjectedTrig, claimed: &[Q]) -> bool {
    for i in 0..claimed.len() {
        if pole_excludes(&proj.poles, &claimed[i]) {
            return false;
        }
        for j in (i + 1)..claimed.len() {
            if claimed[i] == claimed[j] {
                return false;
            }
        }
    }
    let mut used = vec![false; claimed.len()];
    let mut rem = proj.poly.clone();
    for i in 0..claimed.len() {
        if used[i] {
            continue;
        }
        let Some(factor) = factor_for_root(claimed, &mut used, i) else {
            return false;
        };
        let Ok((q, r_mod)) = rem.checked_div_rem(&factor) else {
            return false;
        };
        if !r_mod.is_zero() {
            return false;
        }
        rem = q;
        while let Ok((q2, r2)) = rem.checked_div_rem(&factor)
            && r2.is_zero()
        {
            rem = q2;
        }
    }
    strip_pole_factors(&mut rem, &proj.poles);
    super::sturm::real_root_count(&rem).ok() == Some(0)
}

fn strip_pole_factors(rem: &mut crate::poly::unipoly::UniPoly, poles: &Poles) {
    use crate::poly::unipoly::UniPoly;
    let mut pole_polys = poles.extra.clone();
    if poles.sin
        && let Ok(t) = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()])
    {
        pole_polys.push(t);
    }
    if poles.pm1 {
        if let Ok(p) = UniPoly::from_coeffs(vec![Rat::from_i64(-1), Rat::one()]) {
            pole_polys.push(p);
        }
        if let Ok(m) = UniPoly::from_coeffs(vec![Rat::one(), Rat::one()]) {
            pole_polys.push(m);
        }
    }
    for pf in &pole_polys {
        if pf.degree().is_none_or(|d| d == 0) {
            continue;
        }
        while let Ok(g) = rem.checked_gcd(pf)
            && g.degree().is_some_and(|d| d >= 1)
            && let Ok((q, r)) = rem.checked_div_rem(&g)
            && r.is_zero()
        {
            *rem = q;
        }
    }
}

/// A mixed homogeneous sum solvable in tan(x) (degree <= 4) needs a projective proof.
pub(super) fn requires_product(e: &Expr, x: &SymbolId) -> bool {
    let Expr::Rel(RelOp::Eq, a, b) = e else {
        return false;
    };
    if !matches!(a.as_ref(), Expr::Add(_)) && !matches!(b.as_ref(), Expr::Add(_)) {
        return false;
    }
    base_frequency(e, x).is_some_and(|(freq, _)| {
        freq.is_one()
            && project_poly_at_freq(a, b, x, freq)
                .is_some_and(|proj| proj.mixed && proj.poly.degree().is_some_and(|d| d <= 4))
    })
}

fn is_trig_u(e: &Expr, kind: FuncKind, x: &SymbolId, freq: &Rat) -> bool {
    let Expr::Func(k, args) = e else {
        return false;
    };
    if *k != kind || args.len() != 1 {
        return false;
    }
    parse_angle(&args[0], x).is_some_and(|(slope, q)| slope == *freq && q == 0)
}

fn remove_val(roots: &mut Vec<Q>, value: &Q) -> Option<()> {
    let i = roots.iter().position(|q| q == value)?;
    roots.remove(i);
    Some(())
}

fn special_tan_value(pi_mult: &Rat) -> Option<Option<Q>> {
    let twenty_fourths = pi_mult.checked_mul(&Rat::from_i64(24)).ok()?;
    if !twenty_fourths.is_integer() {
        return None;
    }
    let two = Int::from_i64(2);
    let three = Int::from_i64(3);
    let third = Rat::new(Int::from_i64(1), three.clone()).ok()?;
    let one = Rat::one();
    let neg_one = Rat::from_i64(-1);
    let two_r = Rat::from_i64(2);
    let neg_two = Rat::from_i64(-2);
    match twenty_fourths.numer().to_i64()?.rem_euclid(24) {
        12 => Some(None),
        0 => Some(Some(Q::from_rat(&Rat::zero()))),
        2 => Some(Some(Q::new(two_r, neg_one, three).ok()?)),
        3 => Some(Some(Q::new(neg_one, one, two).ok()?)),
        4 => Some(Some(Q::new(Rat::zero(), third, three).ok()?)),
        6 => Some(Some(Q::from_rat(&one))),
        8 => Some(Some(Q::new(Rat::zero(), one, three).ok()?)),
        9 => Some(Some(Q::new(one.clone(), one, two).ok()?)),
        10 => Some(Some(Q::new(two_r, one, three).ok()?)),
        14 => Some(Some(Q::new(neg_two, neg_one, three).ok()?)),
        15 => Some(Some(Q::new(neg_one.clone(), neg_one, two).ok()?)),
        16 => Some(Some(Q::new(Rat::zero(), neg_one, three).ok()?)),
        18 => Some(Some(Q::from_rat(&neg_one))),
        20 => Some(Some(Q::new(Rat::zero(), third.neg_val(), three).ok()?)),
        21 => Some(Some(Q::new(one, neg_one, two).ok()?)),
        22 => Some(Some(Q::new(neg_two, one, three).ok()?)),
        _ => None,
    }
}

fn family_tan_value(base: &Expr, freq: &Rat) -> Option<Option<Q>> {
    if *base == Expr::int(0) {
        return Some(Some(Q::from_rat(&Rat::zero())));
    }
    if let Some(m) = super::trig_equiv_angles::pi_multiple(base) {
        return special_tan_value(&m.checked_mul(freq).ok()?);
    }
    let inv = freq.checked_recip().ok()?;
    let (coeff, arg) = match base {
        Expr::Func(FuncKind::Atan, args) if args.len() == 1 => (Rat::one(), &args[0]),
        Expr::Mul(items) if items.len() == 2 => {
            if let Some(r) = rat_of(&items[0]) {
                let Expr::Func(FuncKind::Atan, args) = &items[1] else {
                    return None;
                };
                if args.len() != 1 {
                    return None;
                }
                (r, &args[0])
            } else {
                let r = rat_of(&items[1])?;
                let Expr::Func(FuncKind::Atan, args) = &items[0] else {
                    return None;
                };
                if args.len() != 1 {
                    return None;
                }
                (r, &args[0])
            }
        }
        _ => return None,
    };
    let sign = if coeff == inv {
        1
    } else if coeff == inv.neg_val() {
        -1
    } else {
        return None;
    };
    let mut val = Q::try_from_expr(arg).ok()??;
    if sign < 0 {
        val = Q::from_rat(&Rat::from_i64(-1)).checked_mul(&val).ok()?;
    }
    Some(Some(val))
}

pub(super) fn valid(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    let var = ctx.target_var?;
    let proj = project_poly(ctx.original_problem, var)?;
    let (mut roots, has_cos) = extract_claimed_product(&step.after, var, &proj.freq)?;
    if has_cos != proj.pole || !certify_claimed_roots(&proj, &roots) {
        return None;
    }
    let mut pole = proj.pole;
    let freq = proj.freq;
    if step.kind == StepKind::Transform {
        if !super::chain_equiv::chain_equiv(&step.before, ctx.original_problem) {
            return None;
        }
        if ctx.answer.is_none() {
            return Some(true);
        }
    } else if step.before != step.after {
        return None;
    }
    let Answer::PeriodicSet {
        var: x,
        families,
        completeness: Completeness::Complete,
    } = ctx.answer?
    else {
        return None;
    };
    if var != x || families.is_empty() {
        return None;
    }
    let expected_period = freq.checked_recip().ok()?;
    for f in families {
        if &f.param == x
            || super::trig_equiv_angles::pi_multiple(&f.period) != Some(expected_period.clone())
        {
            return None;
        }
        match family_tan_value(&f.base, &freq)? {
            None if pole => pole = false,
            None => return None,
            Some(val) => remove_val(&mut roots, &val)?,
        }
    }
    Some(!pole && roots.is_empty())
}
