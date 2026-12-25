//! Projective `(sin(u), cos(u))` univariate polynomial solver for trig equations
//! whose cleared numerator reduces to `Q(cos(u)) = 0`, `Q(sin(u)) = 0`, or even-parity
//! `R(cos(2u)) = 0` with exact `QuadSurd` roots in `[-1, 1]`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, Obligation, RelOp, StepKind, SymbolId};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::{multivar::MultiPoly, unipoly::UniPoly};

use super::trig_hom_proj::{Poles, RatSC, base_frequency, c_poly, neg_poly, s_poly};
use super::trig_homogeneous::to_rat_sc;
use super::{ineq_roots, kernels, m3_trig_eq, m3_trig_eq_values, m3_trig_steps};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum TargetVar {
    Cos,
    Sin,
    CosDouble,
}

pub(super) fn solve(problem: &Expr, x: &SymbolId) -> Option<kernels::KernelOutcome> {
    if problem.node_count() > 220 || problem.depth() > 22 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, a, b) = problem else {
        return None;
    };
    let (freq, _) = base_frequency(problem, x)?;
    let mut poles = Poles::default();
    let la = to_rat_sc(a, x, &freq, &mut poles)?;
    let rb = to_rat_sc(b, x, &freq, &mut poles)?;
    let diff = la.add(&RatSC {
        num: neg_poly(&rb.num)?,
        den: rb.den,
    })?;
    if diff.num.is_zero() {
        return None;
    }
    let (stripped, has_s, has_c) = strip_sc_factors(&diff.num)?;
    let keep_s = has_s && !poles.sin && !den_vanishes_at_sc(&diff.den, true);
    let keep_c = has_c && !poles.cos && !den_vanishes_at_sc(&diff.den, false);

    let (target, roots) = solve_stripped(&stripped, &diff.den, &poles)?;
    let (mut factors, families) = build_output(&freq, x, keep_s, keep_c, target, &roots)?;
    if factors.is_empty() || families.is_empty() {
        return None;
    }
    let lhs = if factors.len() == 1 {
        factors.pop()?
    } else {
        Expr::mul(factors)
    };
    let reduced = Expr::rel(RelOp::Eq, lhs, Expr::int(0));
    if crate::verify::is_no_op(problem, &reduced) {
        return None;
    }
    let answer = m3_trig_eq::periodic_answer(problem, x, &families);
    let mut out = kernels::outcome(
        reduced.clone(),
        Obligation::TrigEquationProof,
        Some(answer),
        vec![],
    );
    out.guards = m3_trig_eq::trig_domain_guards(problem);
    out.step.kind = StepKind::Transform;
    out.step.rule = Some("kernel_zero_product_split");
    out.extra_steps.push((
        Some("trig_eq_basic"),
        m3_trig_steps::final_step(&reduced, Obligation::TrigEquationProof),
    ));
    Some(out)
}

fn strip_sc_factors(p: &MultiPoly) -> Option<(MultiPoly, bool, bool)> {
    let s = SymbolId::new("s");
    let c = SymbolId::new("c");
    let ks = p.terms().keys().map(|m| *m.get(&s).unwrap_or(&0)).min()?;
    let kc = p.terms().keys().map(|m| *m.get(&c).unwrap_or(&0)).min()?;
    let mut terms = BTreeMap::new();
    for (mon, coeff) in p.terms() {
        let mut m = mon.clone();
        if ks > 0 {
            let d = m.get(&s).copied().unwrap_or(0) - ks;
            if d == 0 {
                m.remove(&s);
            } else {
                m.insert(s.clone(), d);
            }
        }
        if kc > 0 {
            let d = m.get(&c).copied().unwrap_or(0) - kc;
            if d == 0 {
                m.remove(&c);
            } else {
                m.insert(c.clone(), d);
            }
        }
        terms.insert(m, coeff.clone());
    }
    Some((MultiPoly::from_terms(terms).ok()?, ks > 0, kc > 0))
}

fn den_vanishes_at_sc(den: &MultiPoly, sin_zero: bool) -> bool {
    let (sv, cv) = if sin_zero {
        (Rat::zero(), Rat::one())
    } else {
        (Rat::one(), Rat::zero())
    };
    let check = |s_val: Rat, c_val: Rat| {
        let mut acc = Rat::zero();
        for (mon, coeff) in den.terms() {
            let ds = *mon.get(&SymbolId::new("s")).unwrap_or(&0);
            let dc = *mon.get(&SymbolId::new("c")).unwrap_or(&0);
            let Ok(ps) = s_val.checked_pow(i32::try_from(ds).unwrap_or(0)) else {
                return true;
            };
            let Ok(pc) = c_val.checked_pow(i32::try_from(dc).unwrap_or(0)) else {
                return true;
            };
            let Ok(t) = coeff.checked_mul(&ps).and_then(|v| v.checked_mul(&pc)) else {
                return true;
            };
            let Ok(next) = acc.checked_add(&t) else {
                return true;
            };
            acc = next;
        }
        acc.is_zero()
    };
    check(sv.clone(), cv.clone()) || check(sv.neg_val(), cv.neg_val())
}

fn solve_stripped(
    p: &MultiPoly,
    den: &MultiPoly,
    poles: &Poles,
) -> Option<(TargetVar, Vec<QuadSurd>)> {
    if p.as_constant().is_some() {
        return Some((TargetVar::Cos, Vec::new()));
    }
    if let Some(qc) = collapse_even_var(p, "s", "c") {
        if let Some(res) = solve_univar(&qc, TargetVar::Cos, den, poles) {
            return Some(res);
        }
        if let Some(rw) = even_poly_to_cos_double(&qc, true) {
            return solve_univar(&rw, TargetVar::CosDouble, den, poles);
        }
    }
    if let Some(qs) = collapse_even_var(p, "c", "s") {
        if let Some(res) = solve_univar(&qs, TargetVar::Sin, den, poles) {
            return Some(res);
        }
        if let Some(rw) = even_poly_to_cos_double(&qs, false) {
            return solve_univar(&rw, TargetVar::CosDouble, den, poles);
        }
    }
    None
}

fn collapse_even_var(p: &MultiPoly, elim: &str, keep: &str) -> Option<UniPoly> {
    let e_sym = SymbolId::new(elim);
    let k_sym = SymbolId::new(keep);
    let one_m_k2 = UniPoly::from_coeffs(vec![Rat::one(), Rat::zero(), Rat::from_i64(-1)]).ok()?;
    let mut acc = UniPoly::zero();
    for (mon, coeff) in p.terms() {
        let de = *mon.get(&e_sym).unwrap_or(&0);
        let dk = *mon.get(&k_sym).unwrap_or(&0) as usize;
        if de % 2 != 0 || dk + de as usize > 12 {
            return None;
        }
        let mut term = vec![Rat::zero(); dk + 1];
        term[dk] = coeff.clone();
        let mut poly = UniPoly::from_coeffs(term).ok()?;
        for _ in 0..(de / 2) {
            poly = poly.checked_mul(&one_m_k2).ok()?;
        }
        acc = acc.checked_add(&poly).ok()?;
    }
    Some(acc)
}

fn even_poly_to_cos_double(q: &UniPoly, from_cos: bool) -> Option<UniPoly> {
    let deg = q.degree()?;
    if deg < 2 || !deg.is_multiple_of(2) {
        return None;
    }
    for k in (1..=deg).step_by(2) {
        if !q.coeff(k).is_zero() {
            return None;
        }
    }
    // c^2 = (1 + w)/2, s^2 = (1 - w)/2 where w = cos(2u).
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let linear = UniPoly::from_coeffs(vec![
        half.clone(),
        if from_cos { half } else { half.neg_val() },
    ])
    .ok()?;
    let mut acc = UniPoly::zero();
    let mut pow = UniPoly::from_coeffs(vec![Rat::one()]).ok()?;
    for k in (0..=deg).step_by(2) {
        let c = q.coeff(k);
        if !c.is_zero() {
            acc = acc.checked_add(&pow.checked_scale(&c).ok()?).ok()?;
        }
        if k + 2 <= deg {
            pow = pow.checked_mul(&linear).ok()?;
        }
    }
    Some(acc)
}

fn solve_univar(
    q: &UniPoly,
    target: TargetVar,
    den: &MultiPoly,
    poles: &Poles,
) -> Option<(TargetVar, Vec<QuadSurd>)> {
    let raw = ineq_roots::roots_of(q).ok()?;
    let one = QuadSurd::from_rat(&Rat::one());
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let mut kept = Vec::new();
    for r in raw {
        if r.cmp_real(&neg_one).ok()?.is_lt() || r.cmp_real(&one).ok()?.is_gt() {
            continue;
        }
        match is_root_pole(&r, target, den, poles)? {
            true => continue,
            false => {
                if !kept.contains(&r) {
                    kept.push(r);
                }
            }
        }
    }
    Some((target, kept))
}

fn is_root_pole(r: &QuadSurd, target: TargetVar, den: &MultiPoly, poles: &Poles) -> Option<bool> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let one = QuadSurd::from_rat(&Rat::one());
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let s_hit = match target {
        TargetVar::Sin => *r == zero,
        TargetVar::Cos => *r == one || *r == neg_one,
        TargetVar::CosDouble => *r == one,
    };
    let c_hit = match target {
        TargetVar::Cos => *r == zero,
        TargetVar::Sin => *r == one || *r == neg_one,
        TargetVar::CosDouble => *r == neg_one,
    };
    if (poles.sin && s_hit) || (poles.cos && c_hit) {
        return Some(true);
    }
    if poles.pm1 && target == TargetVar::CosDouble && *r == zero {
        return Some(true);
    }
    if den.as_constant().is_some() {
        return Some(false);
    }
    // Check d(s, c) * d(-s, c) collapsed to target variable.
    let (elim, keep) = match target {
        TargetVar::Sin => ("c", "s"),
        TargetVar::Cos | TargetVar::CosDouble => ("s", "c"),
    };
    let sym_den = symmetrize_den(den, elim)?;
    let poly_k = collapse_even_var(&sym_den, elim, keep)?;
    let poly_t = if target == TargetVar::CosDouble {
        even_poly_to_cos_double(&poly_k, true)?
    } else {
        poly_k
    };
    if !poly_t.eval_surd(r).ok()?.is_zero() {
        return Some(false);
    }
    // If `den` itself was already even in `elim`, every branch at `r` is a pole.
    if collapse_even_var(den, elim, keep).is_some() {
        return Some(true);
    }
    None
}

fn symmetrize_den(den: &MultiPoly, elim: &str) -> Option<MultiPoly> {
    let e_sym = SymbolId::new(elim);
    let mut flipped_terms = BTreeMap::new();
    for (mon, coeff) in den.terms() {
        let de = *mon.get(&e_sym).unwrap_or(&0);
        let c = if de % 2 == 1 {
            coeff.neg_val()
        } else {
            coeff.clone()
        };
        flipped_terms.insert(mon.clone(), c);
    }
    let flipped = MultiPoly::from_terms(flipped_terms).ok()?;
    den.checked_mul(&flipped).ok()
}

fn angle_expr(freq: &Rat, x: &SymbolId) -> Expr {
    let sym = Expr::Symbol(x.clone());
    if freq.is_one() {
        sym
    } else {
        canon(&Expr::mul(vec![rat_to_expr(freq), sym]))
            .unwrap_or_else(|_| Expr::mul(vec![rat_to_expr(freq), Expr::Symbol(x.clone())]))
    }
}

fn scale_family(base: Expr, period: Expr, freq: &Rat) -> Option<(Expr, Expr)> {
    if freq.is_one() {
        return Some((canon(&base).ok()?, canon(&period).ok()?));
    }
    let inv = freq.checked_recip().ok()?;
    let b = canon(&Expr::mul(vec![rat_to_expr(&inv), base])).ok()?;
    let p = canon(&Expr::mul(vec![rat_to_expr(&inv), period])).ok()?;
    Some((b, p))
}

type TrigOutput = (Vec<Expr>, Vec<(Expr, Expr)>);

fn build_output(
    freq: &Rat,
    x: &SymbolId,
    keep_s: bool,
    keep_c: bool,
    target: TargetVar,
    roots: &[QuadSurd],
) -> Option<TrigOutput> {
    let u = angle_expr(freq, x);
    let two_freq = freq.checked_mul(&Rat::from_i64(2)).ok()?;
    let u2 = angle_expr(&two_freq, x);
    let mut factors = Vec::new();
    let mut families = Vec::new();
    let pi = Expr::Const(MathConst::Pi);
    if keep_s {
        factors.push(Expr::func(FuncKind::Sin, vec![u.clone()]));
        families.push(scale_family(Expr::int(0), pi.clone(), freq)?);
    }
    if keep_c {
        factors.push(Expr::func(FuncKind::Cos, vec![u.clone()]));
        families.push(scale_family(
            Expr::mul(vec![Expr::rat(1, 2), pi]),
            Expr::Const(MathConst::Pi),
            freq,
        )?);
    }
    let (func, use_freq, angle) = match target {
        TargetVar::Cos => (FuncKind::Cos, freq, u),
        TargetVar::Sin => (FuncKind::Sin, freq, u),
        TargetVar::CosDouble => (FuncKind::Cos, &two_freq, u2),
    };
    for r in roots {
        let f_expr = Expr::func(func, vec![angle.clone()]);
        let factor = if r.is_zero() {
            f_expr
        } else {
            Expr::add(vec![f_expr, Expr::mul(vec![Expr::int(-1), r.to_expr()])])
        };
        factors.push(factor);
        let m3_trig_eq_values::ValueFamilies::Families(fams) =
            m3_trig_eq_values::solve_value(func, r)
        else {
            return None;
        };
        for (b, p) in fams {
            let scaled = scale_family(b, p, use_freq)?;
            if !families.contains(&scaled) {
                families.push(scaled);
            }
        }
    }
    let _ = (s_poly, c_poly);
    Some((factors, families))
}
