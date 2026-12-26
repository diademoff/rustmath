//! Advanced periodic trigonometric equation routes:
//! 1. Nested trig (`tan(c*pi*cos) = cot(c*pi*sin)`, `sin(pi*cos) = cos(pi*sin)`).
//! 2. Sum-to-product common-factor extraction (`cos 5x cos 4x + cos 4x cos 3x - cos^2 2x cos x = 0`).
//! 3. Multi-group modulated Cauchy-Schwarz extrema locks & completed-square locks.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Confidence, Expr, FuncKind, MathConst, RelOp, Solution, SymbolId};
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::common::{
    AngleLin, Family, compute_period, diff_expr, flatten_add, flatten_mul, fold_trig_consts,
    linear_angle, pi_expr, pi_multiple, prod_expr, sum_expr,
};
use super::eval::{build_no_sol, build_periodic_sol, eval_f64_const};
use super::ms::{
    Ms, ms_add, ms_from_expr, ms_i64, ms_mul, ms_neg, ms_sqrt_quad, ms_to_expr, ms_to_f64,
    ms_to_quad,
};
use super::ms_poly::{atan2_exact, lift_trig_value};
use super::poly::{same_angle, solve_periodic_eq};
use super::poly_weier::filter_and_dedup;

// ---- Route 1: Nested Trig `f1(c1*pi*g1(x)) = f2(c2*pi*g2(x))` ----------

/// Solves nested trig equations where inner functions are bounded `sin`/`cos`,
/// e.g., `tan((pi/2)*cos(x)) = cot((pi/2)*sin(x))` and `sin(pi*cos(x)) = cos(pi*sin(x))`.
pub(super) fn try_nested_trig_eq(diff: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let mut terms = Vec::new();
    flatten_add(diff, &mut terms);
    if terms.len() != 2 {
        return None;
    }
    let ((k1, a1, s1), (k2, a2, s2)) = (
        parse_signed_outer(&terms[0])?,
        parse_signed_outer(&terms[1])?,
    );
    if s1 == s2 {
        return None;
    }
    let (r1, _) = extract_pi_inner_trig(&a1, var)?;
    let (r2, _) = extract_pi_inner_trig(&a2, var)?;
    let max_k = (r1.abs() + r2.abs() + 2.0).ceil() as i64;
    if max_k > 8 {
        return None;
    }
    let pi = Expr::constant(MathConst::Pi);
    let inv_pi = Expr::pow(pi.clone(), Expr::int(-1));
    let (a_norm, b_norm, is_tan) = normalize_nested_pair(k1, a1, k2, a2)?;
    let mut out = Vec::new();
    for k in -max_k..=max_k {
        let mut inner_eqs = Vec::new();
        let step = if is_tan {
            Expr::mul(vec![Expr::int(k), pi.clone()])
        } else {
            Expr::mul(vec![Expr::int(2 * k), pi.clone()])
        };
        inner_eqs.push(
            canon_expand(&Expr::mul(vec![
                diff_expr(&a_norm, &b_norm),
                inv_pi.clone(),
            ]))
            .ok()
            .map(|d| diff_expr(&d, &Expr::mul(vec![step.clone(), inv_pi.clone()]))),
        );
        if !is_tan {
            let rhs2 = Expr::add(vec![pi.clone(), step]);
            inner_eqs.push(
                canon_expand(&Expr::mul(vec![
                    diff_expr(&Expr::add(vec![a_norm.clone(), b_norm.clone()]), &rhs2),
                    inv_pi.clone(),
                ]))
                .ok(),
            );
        }
        for eq_d in inner_eqs {
            let eq = Expr::rel(RelOp::Eq, eq_d?, Expr::int(0));
            out.extend(solve_periodic_eq(&eq, var)?);
        }
    }
    Some(out)
}

fn normalize_nested_pair(
    k1: FuncKind,
    a1: Expr,
    k2: FuncKind,
    a2: Expr,
) -> Option<(Expr, Expr, bool)> {
    let half_pi = pi_expr(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    match (k1, k2) {
        (FuncKind::Tan, FuncKind::Tan) | (FuncKind::Cot, FuncKind::Cot) => Some((a1, a2, true)),
        (FuncKind::Tan, FuncKind::Cot) | (FuncKind::Cot, FuncKind::Tan) => {
            Some((a1, diff_expr(&half_pi, &a2), true))
        }
        (FuncKind::Sin, FuncKind::Sin) => Some((a1, a2, false)),
        (FuncKind::Cos, FuncKind::Cos) => {
            Some((diff_expr(&half_pi, &a1), diff_expr(&half_pi, &a2), false))
        }
        (FuncKind::Sin, FuncKind::Cos) => Some((a1, diff_expr(&half_pi, &a2), false)),
        (FuncKind::Cos, FuncKind::Sin) => Some((diff_expr(&half_pi, &a1), a2, false)),
        _ => None,
    }
}

fn parse_signed_outer(t: &Expr) -> Option<(FuncKind, Expr, i64)> {
    if let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot), a) = t
        && a.len() == 1
    {
        return Some((*k, a[0].clone(), 1));
    }
    if let Expr::Mul(xs) = t
        && xs.len() == 2
        && matches!(xs[0], Expr::Int(ref v) if v.to_i64() == Some(-1))
        && let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot), a) =
            &xs[1]
        && a.len() == 1
    {
        return Some((*k, a[0].clone(), -1));
    }
    None
}

fn extract_pi_inner_trig(arg: &Expr, var: &SymbolId) -> Option<(f64, Expr)> {
    let mut facs = Vec::new();
    flatten_mul(arg, &mut facs);
    let (mut trig, mut consts) = (None, Vec::new());
    for f in facs {
        if !f.free_symbols().contains(var) {
            consts.push(f);
        } else if trig.is_none()
            && let Expr::Func(FuncKind::Sin | FuncKind::Cos, a) = &f
            && a.len() == 1
            && linear_angle(&a[0], var).is_some()
        {
            trig = Some(f);
        } else {
            return None;
        }
    }
    let r = pi_multiple(&prod_expr(consts))?;
    Some((super::common::rat_f64(&r)?, trig?))
}

// ---- Route 2: Pair Sum-to-Product Common-Factor Extraction -------------

/// Extracts a common `sin`/`cos` factor produced by pairing two terms via
/// sum-to-product (e.g., `cos(7x)+cos(x) - 2*cos(3x)*(sin(2x)-1) = 0`,
/// `cos(5x)*cos(4x)+cos(4x)*cos(3x)-cos^2(2x)*cos(x)=0`).
pub(super) fn try_pair_factor_extract(diff: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let exp = canon_expand(&fold_trig_consts(diff)).ok()?;
    let mut terms = Vec::new();
    flatten_add(&exp, &mut terms);
    if !(3..=6).contains(&terms.len()) {
        return None;
    }
    for i in 0..terms.len() {
        for j in (i + 1)..terms.len() {
            let Some((f1, f2, scale_rest)) = pair_general_sum_to_prod(&terms[i], &terms[j], var)
            else {
                continue;
            };
            for (cand_fac, other_fac) in [(&f1, &f2), (&f2, &f1)] {
                if let Some(fams) =
                    divide_all_by_factor(&terms, (i, j), cand_fac, other_fac, &scale_rest, var)
                {
                    return Some(fams);
                }
            }
        }
    }
    None
}

fn pair_general_sum_to_prod(t1: &Expr, t2: &Expr, var: &SymbolId) -> Option<(Expr, Expr, Expr)> {
    let (mut fs1, mut fs2) = (Vec::new(), Vec::new());
    flatten_mul(t1, &mut fs1);
    flatten_mul(t2, &mut fs2);
    let mut shared = Vec::new();
    let (mut rem1, mut rem2) = (Vec::new(), fs2);
    for f in fs1 {
        if let Some(pos) = rem2.iter().position(|x| x == &f) {
            shared.push(f);
            rem2.remove(pos);
        } else {
            rem1.push(f);
        }
    }
    let ((c1, k1, a1), (c2, k2, a2)) =
        (single_signed_sc(&rem1, var)?, single_signed_sc(&rem2, var)?);
    if k1 != k2 || (c1 != c2 && c1 != ms_neg(&c2)) {
        return None;
    }
    let same = c1 == c2;
    let half_s = canon(&Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::add(vec![a1.clone(), a2.clone()]),
    ]))
    .ok()?;
    let half_d = canon(&Expr::mul(vec![Expr::rat(1, 2), diff_expr(&a1, &a2)])).ok()?;
    let (fm, fd, sgn) = match (k1, same) {
        (FuncKind::Sin, true) => (FuncKind::Sin, FuncKind::Cos, 2),
        (FuncKind::Sin, false) => (FuncKind::Cos, FuncKind::Sin, 2),
        (FuncKind::Cos, true) => (FuncKind::Cos, FuncKind::Cos, 2),
        _ => (FuncKind::Sin, FuncKind::Sin, -2),
    };
    shared.push(ms_to_expr(&ms_mul(&c1, &ms_i64(sgn))?));
    Some((
        Expr::func(fm, vec![half_s]),
        Expr::func(fd, vec![half_d]),
        prod_expr(shared),
    ))
}

fn single_signed_sc(fs: &[Expr], var: &SymbolId) -> Option<(Ms, FuncKind, Expr)> {
    let (mut c, mut found) = (ms_i64(1), None);
    for f in fs {
        if !f.free_symbols().contains(var) {
            c = ms_mul(&c, &ms_from_expr(f, 0)?)?;
        } else if found.is_none()
            && let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = f
            && a.len() == 1
        {
            found = Some((*k, a[0].clone()));
        } else {
            return None;
        }
    }
    let (k, a) = found?;
    Some((c, k, a))
}

fn divide_all_by_factor(
    terms: &[Expr],
    pair: (usize, usize),
    cand_fac: &Expr,
    other_fac: &Expr,
    scale_rest: &Expr,
    var: &SymbolId,
) -> Option<Vec<Family>> {
    let mut q_terms = vec![Expr::mul(vec![scale_rest.clone(), other_fac.clone()])];
    for (idx, t) in terms.iter().enumerate() {
        if idx == pair.0 || idx == pair.1 {
            continue;
        }
        q_terms.push(divide_term_by_expr(t, cand_fac)?);
    }
    let mut out = solve_periodic_eq(&Expr::rel(RelOp::Eq, cand_fac.clone(), Expr::int(0)), var)?;
    out.extend(solve_periodic_eq(
        &Expr::rel(RelOp::Eq, sum_expr(q_terms), Expr::int(0)),
        var,
    )?);
    Some(out)
}

fn divide_term_by_expr(term: &Expr, fac: &Expr) -> Option<Expr> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    if let Some(pos) = fs.iter().position(|x| x == fac) {
        fs.remove(pos);
        return Some(prod_expr(fs));
    }
    for (idx, x) in fs.iter().enumerate() {
        if let Expr::Pow(b, p) = x
            && b.as_ref() == fac
            && let Expr::Int(v) = p.as_ref()
            && let Some(n) = v.to_i64().filter(|&k| k >= 2)
        {
            fs[idx] = if n == 2 {
                fac.clone()
            } else {
                Expr::pow(fac.clone(), Expr::int(n - 1))
            };
            return Some(prod_expr(fs));
        }
    }
    None
}

// ---- Route 3: Multi-Group Modulated Cauchy-Schwarz Extrema Locks -------

struct ModAtom {
    coeff: Ms,
    kind: FuncKind,
    ang: AngleLin,
    modulated: bool,
}

/// Handles multi-group modulated Cauchy-Schwarz locks:
/// `sum_g (a_g*sin(u_g) + b_g*mod_g(v_g)*cos(u_g)) = c` with `|c| >= sum_g sqrt(a_g^2 + b_g^2)`.
pub(super) fn try_multi_group_cauchy_lock(
    input: &Expr,
    fl: &Expr,
    fr: &Expr,
    var: &SymbolId,
) -> Option<Solution> {
    let diff = canon_expand(&diff_expr(fl, fr)).ok()?;
    let prob_per = compute_period(&diff, var)?;
    let (groups, rhs_f) = parse_cauchy_groups(&diff, var)?;
    if groups.is_empty() {
        return None;
    }
    let mut amp_sum = 0.0f64;
    for (_, sa, cb, _) in &groups {
        let r2 = ms_add(&ms_mul(sa, sa)?, &ms_mul(cb, cb)?)?;
        amp_sum += ms_to_f64(&r2)?.max(0.0).sqrt();
    }
    if rhs_f.abs() > amp_sum + 1e-7 {
        return Some(build_no_sol(
            input,
            var,
            "trig_bounded_contradiction",
            Confidence::Numeric,
        ));
    }
    if (rhs_f.abs() - amp_sum).abs() > 1e-7 {
        return None;
    }
    let (ang, sa, cb, _) = groups.iter().find(|g| !g.3)?;
    let r2 = ms_add(&ms_mul(sa, sa)?, &ms_mul(cb, cb)?)?;
    let r = ms_sqrt_quad(&ms_to_quad(&r2)?)?;
    let phi = atan2_exact(
        &ms_to_quad(cb)?.checked_div(&r).ok()?,
        &ms_to_quad(sa)?.checked_div(&r).ok()?,
    )?;
    let shifted = AngleLin {
        slope: ang.slope.clone(),
        shift: canon(&Expr::add(vec![ang.shift.clone(), phi])).ok()?,
    };
    let sgn_target = if rhs_f >= 0.0 {
        Expr::int(1)
    } else {
        Expr::int(-1)
    };
    let fams = lift_trig_value(FuncKind::Sin, &sgn_target, &shifted)?;
    let kept = filter_and_dedup(input, var, &prob_per, fams)?;
    Some(build_periodic_sol(
        input,
        var,
        &kept,
        "trig_bounded_extrema_lock",
        Confidence::Numeric,
    ))
}

#[allow(clippy::type_complexity)]
fn parse_cauchy_groups(
    diff: &Expr,
    var: &SymbolId,
) -> Option<(Vec<(AngleLin, Ms, Ms, bool)>, f64)> {
    let mut raw = Vec::new();
    flatten_add(diff, &mut raw);
    let (mut c_sum, mut atoms) = (0.0, Vec::new());
    for item in raw {
        if !item.free_symbols().contains(var) {
            c_sum += eval_f64_const(&item)?;
        } else {
            atoms.push(parse_mod_atom(&item, var)?);
        }
    }
    let mut groups: Vec<(AngleLin, Ms, Ms, bool)> = Vec::new();
    for a in atoms {
        if let Some(g) = groups.iter_mut().find(|g| same_angle(&g.0, &a.ang)) {
            if a.kind == FuncKind::Sin {
                if !g.1.is_empty() {
                    return None;
                }
                g.1 = a.coeff;
            } else {
                if !g.2.is_empty() {
                    return None;
                }
                g.2 = a.coeff;
            }
            g.3 |= a.modulated;
        } else {
            let (sa, cb) = if a.kind == FuncKind::Sin {
                (a.coeff, BTreeMap::new())
            } else {
                (BTreeMap::new(), a.coeff)
            };
            groups.push((a.ang, sa, cb, a.modulated));
        }
    }
    Some((groups, -c_sum))
}

fn parse_mod_atom(item: &Expr, var: &SymbolId) -> Option<ModAtom> {
    let mut facs = Vec::new();
    flatten_mul(item, &mut facs);
    let (mut coeff, mut trigs) = (ms_i64(1), Vec::new());
    for f in facs {
        if !f.free_symbols().contains(var) {
            coeff = ms_mul(&coeff, &ms_from_expr(&f, 0)?)?;
        } else if let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = f
            && a.len() == 1
        {
            trigs.push((k, linear_angle(&a[0], var)?));
        } else {
            return None;
        }
    }
    if trigs.is_empty() || trigs.len() > 2 {
        return None;
    }
    let mag = |a: &AngleLin| match &a.slope {
        super::common::PeriodUnit::Rat(r) | super::common::PeriodUnit::Pi(r) => r.abs(),
    };
    let modulated = trigs.len() == 2;
    let (kind, ang) = trigs.into_iter().min_by(|a, b| mag(&a.1).cmp(&mag(&b.1)))?;
    Some(ModAtom {
        coeff,
        kind,
        ang,
        modulated,
    })
}
