//! TCB verifier for single-linear-combination exponential rows `P(b^(s*(x + r*y))) = 0`
//! reduced to linear factor product `prod_j (x + r*y - w_j) = 0`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;
use crate::verify::{exact_eval, exp_subst_eval};

use super::ext2::eq_equiv;
use super::trans_rows::flatten_signed_add;

/// Independently verifies `orig` (polynomial in `t = b^(s*(x + r*y))`) has exact positive-`t`
/// roots matching the linear factors `prod_j (x + r*y - w_j) = 0` of `alg`.
pub(super) fn check_single_combo_implication(
    orig: &Expr,
    alg: &Expr,
    vars: &[SymbolId; 2],
) -> bool {
    verify_single_combo_inner(orig, alg, vars).unwrap_or(false)
}

fn verify_single_combo_inner(orig: &Expr, alg: &Expr, vars: &[SymbolId; 2]) -> Option<bool> {
    let (r_ratio, base, step, q_poly) = extract_combo_t_poly(orig, vars)?;
    let w_roots = extract_alg_combo_roots(alg, vars, &r_ratio)?;
    if w_roots.is_empty() || w_roots.len() > 3 {
        return None;
    }
    let mut rem_poly = q_poly;
    for w in &w_roots {
        let exp = step.checked_mul(w).ok()?;
        let ei = i32::try_from(exp.is_integer().then(|| exp.numer().to_i64()).flatten()?).ok()?;
        let t_val = base.checked_pow(ei).ok()?;
        if !t_val.is_positive() {
            return Some(false);
        }
        let lin = UniPoly::from_coeffs(vec![t_val.neg_val(), Rat::one()]).ok()?;
        let (q, rem) = rem_poly.checked_div_rem(&lin).ok()?;
        if rem.degree().is_some() {
            return Some(false);
        }
        rem_poly = q;
    }
    Some(has_no_positive_roots(&rem_poly))
}

fn extract_combo_t_poly(orig: &Expr, vars: &[SymbolId; 2]) -> Option<(Rat, Rat, Rat, UniPoly)> {
    let Expr::Rel(RelOp::Eq, l, r) = orig else {
        return None;
    };
    let mut terms = Vec::new();
    flatten_signed_add(l, 1, &mut terms);
    flatten_signed_add(r, -1, &mut terms);
    let mut raw = Vec::new();
    let mut r_ratio: Option<Rat> = None;
    let mut base: Option<Rat> = None;
    for t in &terms {
        let (coeff, pow_opt) = split_const_pow(t)?;
        if let Some((b, exp_expr)) = pow_opt {
            let (eff_c, slope) =
                parse_pow_term(&coeff, &b, &exp_expr, vars, &mut r_ratio, &mut base)?;
            raw.push((eff_c, Some(slope)));
        } else {
            raw.push((coeff, None));
        }
    }
    let (r_ratio, base) = (r_ratio?, base?);
    let slopes: Vec<Rat> = raw
        .iter()
        .filter_map(|(_, s)| {
            s.as_ref().map(|v| {
                if v.is_negative() {
                    v.neg_val()
                } else {
                    v.clone()
                }
            })
        })
        .collect();
    let step = rat_gcd(&slopes)?;
    build_t_poly(raw, &step).map(|poly| (r_ratio, base, step, poly))
}

fn parse_pow_term(
    coeff: &Rat,
    b: &Expr,
    exp_expr: &Expr,
    vars: &[SymbolId; 2],
    r_ratio: &mut Option<Rat>,
    base: &mut Option<Rat>,
) -> Option<(Rat, Rat)> {
    let (a, bb, c) = affine_rat(exp_expr, vars)?;
    if a.is_zero() || bb.is_zero() {
        return None;
    }
    let ratio = bb.checked_div(&a).ok()?;
    match r_ratio {
        None => *r_ratio = Some(ratio),
        Some(prev) if *prev != ratio => return None,
        _ => {}
    }
    let br = exact_eval::constant_rational(b)?;
    if !br.is_positive() || br.is_one() {
        return None;
    }
    let b0 = match base {
        None => {
            *base = Some(br.clone());
            br.clone()
        }
        Some(prev) => prev.clone(),
    };
    let bratio = exp_subst_eval::vec_ratio(
        &exp_subst_eval::const_base_primes(&Expr::Rat(br.clone()))?,
        &exp_subst_eval::const_base_primes(&Expr::Rat(b0))?,
    )?;
    let ci = i32::try_from(c.is_integer().then(|| c.numer().to_i64()).flatten()?).ok()?;
    let eff_c = coeff.checked_mul(&br.checked_pow(ci).ok()?).ok()?;
    Some((eff_c, a.checked_mul(&bratio).ok()?))
}

fn build_t_poly(raw: Vec<(Rat, Option<Rat>)>, step: &Rat) -> Option<UniPoly> {
    let mut map: BTreeMap<i64, Rat> = BTreeMap::new();
    for (c, s_opt) in raw {
        let deg = match s_opt {
            None => 0,
            Some(s) => {
                let m = s.checked_div(step).ok()?;
                m.is_integer().then(|| m.numer().to_i64()).flatten()?
            }
        };
        let entry = map.entry(deg).or_insert_with(Rat::zero);
        *entry = entry.checked_add(&c).ok()?;
    }
    let min_d = *map.keys().next()?;
    let max_d = *map.keys().next_back()?;
    let shift = (-min_d).max(0);
    let len = usize::try_from(max_d + shift + 1).ok()?;
    if len > 6 {
        return None;
    }
    let mut coeffs = vec![Rat::zero(); len];
    for (d, c) in map {
        coeffs[usize::try_from(d + shift).ok()?] = c;
    }
    UniPoly::from_coeffs(coeffs).ok()
}

fn split_const_pow(t: &Expr) -> Option<(Rat, Option<(Expr, Expr)>)> {
    if let Some(c) = exact_eval::constant_rational(t) {
        return Some((c, None));
    }
    if let Expr::Pow(b, e) = t {
        return Some((Rat::one(), Some((b.as_ref().clone(), e.as_ref().clone()))));
    }
    if let Expr::Mul(xs) = t {
        let mut c = Rat::one();
        let mut pow = None;
        for x in xs {
            if let Some(r) = exact_eval::constant_rational(x) {
                c = c.checked_mul(&r).ok()?;
            } else if pow.is_none()
                && let Expr::Pow(b, e) = x
            {
                pow = Some((b.as_ref().clone(), e.as_ref().clone()));
            } else {
                return None;
            }
        }
        return Some((c, pow));
    }
    None
}

fn extract_alg_combo_roots(alg: &Expr, vars: &[SymbolId; 2], r_ratio: &Rat) -> Option<Vec<Rat>> {
    let Expr::Rel(RelOp::Eq, l, r) = alg else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let at_y0 = super::substitute_one(&diff, &vars[1], &Expr::int(0));
    let up = UniPoly::from_expr(&at_y0, &vars[0]).ok()??;
    let deg = up.degree()?;
    if deg == 0 || deg > 3 {
        return None;
    }
    let roots = small_rational_roots(&up)?;
    if roots.iter().map(|(_, m)| *m as usize).sum::<usize>() != deg {
        return None;
    }
    let l_expr = Expr::add(vec![
        Expr::Symbol(vars[0].clone()),
        Expr::mul(vec![
            Expr::Rat(r_ratio.clone()),
            Expr::Symbol(vars[1].clone()),
        ]),
    ]);
    let mut facs = Vec::new();
    let mut out = Vec::new();
    for (rt, mult) in roots {
        out.push(rt.clone());
        for _ in 0..mult {
            facs.push(Expr::add(vec![l_expr.clone(), Expr::Rat(rt.neg_val())]));
        }
    }
    let rebuilt = Expr::rel(
        RelOp::Eq,
        if facs.len() == 1 {
            facs.remove(0)
        } else {
            Expr::mul(facs)
        },
        Expr::int(0),
    );
    eq_equiv(alg, &rebuilt).then_some(out)
}

pub(super) fn small_rational_roots(p: &UniPoly) -> Option<Vec<(Rat, u32)>> {
    let deg = p.degree()?;
    let scale = Rat::from_i64(poly_denom_lcm(p)?);
    let mut rem = p.clone();
    let mut out = Vec::new();
    let zm = strip_root(&mut rem, &Rat::zero())?;
    if zm > 0 {
        out.push((Rat::zero(), zm));
    }
    let Some(rd) = rem.degree() else {
        return Some(out);
    };
    if rd == 0 || deg > 4 {
        return Some(out);
    }
    let c0 = scaled_abs_numer(&rem.coeff(0), &scale)?;
    let cl = scaled_abs_numer(&rem.coeff(rd), &scale)?;
    if c0 == 0 || cl == 0 || c0 > 10_000 || cl > 10_000 {
        return None;
    }
    for p_div in divisors(c0) {
        for q_div in divisors(cl) {
            for sgn in [1_i64, -1_i64] {
                let cand = Rat::new(Int::from_i64(sgn * p_div), Int::from_i64(q_div)).ok()?;
                if out.iter().any(|(r, _)| *r == cand) {
                    continue;
                }
                let mult = strip_root(&mut rem, &cand)?;
                if mult > 0 {
                    out.push((cand, mult));
                }
            }
        }
    }
    Some(out)
}

fn poly_denom_lcm(p: &UniPoly) -> Option<i64> {
    let mut lcm_d = 1_i64;
    for c in p.coeffs() {
        let d = c.denom().to_i64()?;
        let (mut a, mut b) = (lcm_d, d);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        lcm_d = (lcm_d / a).checked_mul(d)?;
    }
    Some(lcm_d)
}

fn scaled_abs_numer(c: &Rat, scale: &Rat) -> Option<i64> {
    Some(c.checked_mul(scale).ok()?.numer().to_i64()?.abs())
}

fn strip_root(rem: &mut UniPoly, root: &Rat) -> Option<u32> {
    let mut mult = 0_u32;
    while rem.degree().is_some_and(|d| d > 0) && rem.eval_rat(root).ok()?.is_zero() {
        let lin = UniPoly::from_coeffs(vec![root.neg_val(), Rat::one()]).ok()?;
        *rem = rem.checked_div_rem(&lin).ok()?.0;
        mult += 1;
    }
    Some(mult)
}

fn divisors(n: i64) -> Vec<i64> {
    let mut out = Vec::new();
    let mut i = 1_i64;
    while i * i <= n {
        if n % i == 0 {
            out.push(i);
            if i * i != n {
                out.push(n / i);
            }
        }
        i += 1;
    }
    out
}

fn has_no_positive_roots(p: &UniPoly) -> bool {
    let Some(deg) = p.degree() else {
        return false;
    };
    if deg == 0 {
        return true;
    }
    if deg == 1 {
        return p
            .coeff(0)
            .checked_div(&p.coeff(1))
            .is_ok_and(|r| !r.is_negative());
    }
    if deg == 2 {
        let (c0, c1, c2) = (p.coeff(0), p.coeff(1), p.coeff(2));
        if let (Ok(b2), Ok(ac4)) = (
            c1.checked_mul(&c1),
            Rat::from_i64(4)
                .checked_mul(&c2)
                .and_then(|v| v.checked_mul(&c0)),
        ) && b2.checked_sub(&ac4).is_ok_and(|d| d.is_negative())
        {
            return true;
        }
    }
    let mut sign: Option<bool> = None;
    for c in p.coeffs() {
        if c.is_zero() {
            continue;
        }
        let pos = c.is_positive();
        match sign {
            None => sign = Some(pos),
            Some(prev) if prev != pos => return false,
            _ => {}
        }
    }
    sign.is_some()
}

pub(super) fn affine_rat(e: &Expr, vars: &[SymbolId; 2]) -> Option<(Rat, Rat, Rat)> {
    let p = MultiPoly::from_expr(e).ok()??;
    if p.degree_in(&vars[0]) > 1 || p.degree_in(&vars[1]) > 1 {
        return None;
    }
    let z = BTreeMap::from([
        (vars[0].clone(), Rat::zero()),
        (vars[1].clone(), Rat::zero()),
    ]);
    let ex = BTreeMap::from([
        (vars[0].clone(), Rat::one()),
        (vars[1].clone(), Rat::zero()),
    ]);
    let ey = BTreeMap::from([
        (vars[0].clone(), Rat::zero()),
        (vars[1].clone(), Rat::one()),
    ]);
    let e11 = BTreeMap::from([(vars[0].clone(), Rat::one()), (vars[1].clone(), Rat::one())]);
    let c = p.eval(&z).ok()?;
    let a = p.eval(&ex).ok()?.checked_sub(&c).ok()?;
    let b = p.eval(&ey).ok()?.checked_sub(&c).ok()?;
    let xy = p
        .eval(&e11)
        .ok()?
        .checked_sub(&a)
        .ok()?
        .checked_sub(&b)
        .ok()?
        .checked_sub(&c)
        .ok()?;
    xy.is_zero().then_some((a, b, c))
}

pub(super) fn rat_gcd(vals: &[Rat]) -> Option<Rat> {
    let (mut ng, mut dl) = (0_i64, 1_i64);
    for v in vals {
        let (n, d) = (v.numer().to_i64()?.abs(), v.denom().to_i64()?);
        let (mut a, mut b) = (ng, n);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        ng = a;
        let (mut x, mut y) = (dl, d);
        while y != 0 {
            (x, y) = (y, x % y);
        }
        dl = (dl / x).checked_mul(d)?;
    }
    (ng > 0 && dl > 0)
        .then(|| Rat::new(Int::from_i64(ng), Int::from_i64(dl)).ok())
        .flatten()
}
