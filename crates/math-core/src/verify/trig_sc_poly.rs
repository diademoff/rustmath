//! Independent TCB verification for projective `(sin(u), cos(u))` univariate
//! polynomial trig equations (`Q(cos(u)) = 0`, `Q(sin(u)) = 0`, `R(cos(2u)) = 0`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, Step, StepKind, SymbolId};
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::poly::{multivar::MultiPoly, unipoly::UniPoly};

use super::obligations::VerificationContext;
use super::trig_hom_proj::{Poles, RatSC, base_frequency, neg_poly};
use super::trig_homogeneous::formal_sc;
use super::trig_sc_poly_helpers::{
    check_families, collapse_even_var, den_vanishes_at_sc, even_poly_to_cos_double, is_root_pole,
    strip_sc_factors,
};
use super::{eval, sturm};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TargetVar {
    Cos,
    Sin,
    CosDouble,
}

pub(super) fn valid(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    let x = ctx.target_var?;
    let problem = ctx.original_problem;
    if problem.node_count() > 220 || problem.depth() > 22 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, a, b) = problem else {
        return None;
    };
    let (freq, _) = base_frequency(problem, x)?;
    let mut poles = Poles::default();
    let la = formal_sc(a, x, &freq, &mut poles)?;
    let rb = formal_sc(b, x, &freq, &mut poles)?;
    let diff = la.add(&RatSC {
        num: neg_poly(&rb.num)?,
        den: rb.den,
    })?;
    if diff.num.is_zero() {
        return None;
    }
    if step.kind == StepKind::Transform {
        if !super::chain_equiv::chain_equiv(&step.before, problem) {
            return None;
        }
    } else if step.before != step.after {
        return None;
    }
    let (stripped, has_s, has_c) = strip_sc_factors(&diff.num)?;
    let exp_s = has_s && !poles.sin && !den_vanishes_at_sc(&diff.den, true);
    let exp_c = has_c && !poles.cos && !den_vanishes_at_sc(&diff.den, false);

    let claimed = parse_claimed(&step.after, x, &freq)?;
    if claimed.has_s != exp_s || claimed.has_c != exp_c {
        return Some(false);
    }
    let (q_poly, target) = build_target_poly(&stripped, claimed.target)?;
    if !verify_poly_roots(&q_poly, &claimed.roots, target, &diff.den, &poles)? {
        return Some(false);
    }
    match ctx.answer {
        None => Some(true),
        Some(ans) => check_families(ans, x, &freq, exp_s, exp_c, target, &claimed.roots),
    }
}

struct Claimed {
    has_s: bool,
    has_c: bool,
    target: Option<TargetVar>,
    roots: Vec<Q>,
}

fn parse_claimed(rel: &Expr, x: &SymbolId, freq: &Rat) -> Option<Claimed> {
    let Expr::Rel(RelOp::Eq, l, r) = rel else {
        return None;
    };
    if **r != Expr::int(0) {
        return None;
    }
    let items = match l.as_ref() {
        Expr::Mul(v) => v.as_slice(),
        e => std::slice::from_ref(e),
    };
    let two_freq = freq.checked_mul(&Rat::from_i64(2)).ok()?;
    let (mut has_s, mut has_c, mut target, mut roots) = (false, false, None, Vec::new());
    for item in items {
        if is_trig_scaled(item, FuncKind::Sin, x, freq) {
            if !has_s && target != Some(TargetVar::Sin) {
                has_s = true;
            } else {
                target = Some(TargetVar::Sin);
                roots.push(Q::from_rat(&Rat::zero()));
            }
            continue;
        }
        if is_trig_scaled(item, FuncKind::Cos, x, freq) {
            if !has_c && target != Some(TargetVar::Cos) {
                has_c = true;
            } else {
                target = Some(TargetVar::Cos);
                roots.push(Q::from_rat(&Rat::zero()));
            }
            continue;
        }
        if is_trig_scaled(item, FuncKind::Cos, x, &two_freq) {
            if target.is_some_and(|t| t != TargetVar::CosDouble) {
                return None;
            }
            target = Some(TargetVar::CosDouble);
            roots.push(Q::from_rat(&Rat::zero()));
            continue;
        }
        let (t, val) = parse_linear_trig_factor(item, x, freq, &two_freq)?;
        if target.is_some_and(|prev| prev != t) {
            return None;
        }
        target = Some(t);
        roots.push(val);
    }
    Some(Claimed {
        has_s,
        has_c,
        target,
        roots,
    })
}

fn parse_linear_trig_factor(
    e: &Expr,
    x: &SymbolId,
    freq: &Rat,
    two_freq: &Rat,
) -> Option<(TargetVar, Q)> {
    let Expr::Add(parts) = e else {
        return None;
    };
    let [a, b] = parts.as_slice() else {
        return None;
    };
    let (trig_e, const_e) = if !a.free_symbols().is_empty() && b.free_symbols().is_empty() {
        (a, b)
    } else if !b.free_symbols().is_empty() && a.free_symbols().is_empty() {
        (b, a)
    } else {
        return None;
    };
    let t = if is_trig_scaled(trig_e, FuncKind::Cos, x, freq) {
        TargetVar::Cos
    } else if is_trig_scaled(trig_e, FuncKind::Sin, x, freq) {
        TargetVar::Sin
    } else if is_trig_scaled(trig_e, FuncKind::Cos, x, two_freq) {
        TargetVar::CosDouble
    } else {
        return None;
    };
    let cv = super::exact_eval::constant_expr_value(const_e)?;
    let root = Q::from_rat(&Rat::zero()).checked_sub(&cv).ok()?;
    Some((t, root))
}

fn is_trig_scaled(e: &Expr, kind: FuncKind, x: &SymbolId, freq: &Rat) -> bool {
    let Expr::Func(k, args) = e else {
        return false;
    };
    if *k != kind || args.len() != 1 {
        return false;
    }
    let expected = if freq.is_one() {
        Expr::Symbol(x.clone())
    } else {
        Expr::mul(vec![Expr::Rat(freq.clone()), Expr::Symbol(x.clone())])
    };
    eval::eval_diff_is_zero(&args[0], &expected)
}

fn build_target_poly(p: &MultiPoly, claimed: Option<TargetVar>) -> Option<(UniPoly, TargetVar)> {
    if p.as_constant().is_some() {
        return Some((
            UniPoly::from_coeffs(vec![Rat::one()]).ok()?,
            claimed.unwrap_or(TargetVar::Cos),
        ));
    }
    match claimed {
        Some(TargetVar::Cos) => Some((collapse_even_var(p, "s", "c")?, TargetVar::Cos)),
        Some(TargetVar::Sin) => Some((collapse_even_var(p, "c", "s")?, TargetVar::Sin)),
        Some(TargetVar::CosDouble) => {
            if let Some(qc) = collapse_even_var(p, "s", "c")
                && let Some(rw) = even_poly_to_cos_double(&qc, true)
            {
                return Some((rw, TargetVar::CosDouble));
            }
            let qs = collapse_even_var(p, "c", "s")?;
            Some((even_poly_to_cos_double(&qs, false)?, TargetVar::CosDouble))
        }
        None => {
            if let Some(qc) = collapse_even_var(p, "s", "c") {
                return Some((qc, TargetVar::Cos));
            }
            Some((collapse_even_var(p, "c", "s")?, TargetVar::Sin))
        }
    }
}

fn verify_poly_roots(
    q: &UniPoly,
    roots: &[Q],
    target: TargetVar,
    den: &MultiPoly,
    poles: &Poles,
) -> Option<bool> {
    let one = Q::from_rat(&Rat::one());
    let neg_one = Q::from_rat(&Rat::from_i64(-1));
    let mut rem = sturm::square_free_part(q).ok()?;
    let mut used = vec![false; roots.len()];
    for i in 0..roots.len() {
        if used[i] {
            continue;
        }
        if roots[i].cmp_real(&neg_one).ok()?.is_lt() || roots[i].cmp_real(&one).ok()?.is_gt() {
            return Some(false);
        }
        if is_root_pole(&roots[i], target, den, poles)? {
            return Some(false);
        }
        let fac = factor_for_root(roots, &mut used, i, target, den, poles)?;
        let (quot, r) = rem.checked_div_rem(&fac).ok()?;
        if !r.is_zero() {
            return Some(false);
        }
        rem = quot;
    }
    // Strip any pole roots inside [-1, 1] from `rem` before counting remaining roots in [-1, 1].
    let mut rem_count = count_roots_closed_unit(&rem)?;
    for ep in [Rat::from_i64(-1), Rat::zero(), Rat::one()] {
        if rem.eval_rat(&ep).ok()?.is_zero()
            && is_root_pole(&Q::from_rat(&ep), target, den, poles) == Some(true)
        {
            rem_count = rem_count.saturating_sub(1);
        }
    }
    if rem_count > 0 && den.as_constant().is_none() {
        // Also exclude roots of `rem` that are roots of `den` (when `den` is even in elim).
        let (elim, keep) = match target {
            TargetVar::Sin => ("c", "s"),
            TargetVar::Cos | TargetVar::CosDouble => ("s", "c"),
        };
        if let Some(d_even) = collapse_even_var(den, elim, keep) {
            let d_poly = if target == TargetVar::CosDouble {
                even_poly_to_cos_double(&d_even, true)?
            } else {
                d_even
            };
            let g = rem.checked_gcd(&d_poly).ok()?;
            let (clean, _) = rem.checked_div_rem(&g).ok()?;
            rem_count = count_roots_closed_unit(&clean)?;
        }
    }
    Some(rem_count == 0)
}

fn count_roots_closed_unit(p: &UniPoly) -> Option<usize> {
    if p.degree().is_none_or(|d| d == 0) {
        return Some(0);
    }
    let neg1 = Rat::from_i64(-1);
    let pos1 = Rat::one();
    let mut c = sturm::real_root_count_in(p, &neg1, &pos1).ok()?;
    if p.eval_rat(&neg1).ok()?.is_zero() {
        c += 1;
    }
    if p.eval_rat(&pos1).ok()?.is_zero() {
        c += 1;
    }
    Some(c)
}

fn factor_for_root(
    claimed: &[Q],
    used: &mut [bool],
    i: usize,
    target: TargetVar,
    den: &MultiPoly,
    poles: &Poles,
) -> Option<UniPoly> {
    let r = &claimed[i];
    if r.b().is_zero() {
        used[i] = true;
        return UniPoly::from_coeffs(vec![r.a().neg_val(), Rat::one()]).ok();
    }
    used[i] = true;
    let conj = Q::new(r.a().clone(), r.b().neg_val(), r.d().clone()).ok()?;
    let one = Q::from_rat(&Rat::one());
    let neg_one = Q::from_rat(&Rat::from_i64(-1));
    let conj_in = conj.cmp_real(&neg_one).ok()?.is_ge() && conj.cmp_real(&one).ok()?.is_le();
    if let Some(j) = ((i + 1)..claimed.len()).find(|&k| !used[k] && claimed[k] == conj) {
        used[j] = true;
    } else if conj_in && is_root_pole(&conj, target, den, poles) != Some(true) {
        return None;
    }
    let a2 = r.a().checked_mul(r.a()).ok()?;
    let b2d = r
        .b()
        .checked_mul(r.b())
        .and_then(|b2| b2.checked_mul(&Rat::from_int(r.d().clone())))
        .ok()?;
    UniPoly::from_coeffs(vec![
        a2.checked_sub(&b2d).ok()?,
        r.a().checked_mul(&Rat::from_i64(-2)).ok()?,
        Rat::one(),
    ])
    .ok()
}
