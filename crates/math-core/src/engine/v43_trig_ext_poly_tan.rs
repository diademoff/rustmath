//! Tangent-identity reductions (`tan A - tan B = tan(A-B)*(1 + tan A tan B)`),
//! special rational `tan`/`cot` simplifications, and rational `tan(u)` polynomials.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::super::poly_extract::rat_expr;
use super::common::{
    AngleLin, Family, PeriodUnit, diff_expr, flatten_add, flatten_mul, linear_angle, map_expr,
    neg_expr, prod_expr,
};
use super::ms::{Ms, ms_div, ms_from_expr, ms_i64, ms_mul, ms_neg, ms_to_expr};
use super::ms_poly::{MsPoly, lift_trig_value, poly_add, solve_ms_poly};
use super::poly::{
    build_angle_expr, find_base_angle, same_angle, solve_periodic_eq, split_ms_coeff,
};
use super::poly_sub::expand_pi_shifts;

/// Handles tangent triple identities, `tan*cot = +-1`, special rational
/// `tan`/`cot` simplifications, and rational polynomials in `tan(u)`.
pub(super) fn try_tan_identities(diff: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    if let Some(fams) = try_tan_diff_triple(diff, var) {
        return Some(fams);
    }
    if let Some(fams) = try_tan_cot_prod_one(diff, var) {
        return Some(fams);
    }
    let rw = rewrite_special_tan_ratios(&expand_pi_shifts(diff, var), var);
    try_rational_tan_poly(&rw, var)
}

/// Solves `tan(A) * cot(B) = +-1`.
fn try_tan_cot_prod_one(diff: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let exp = canon_expand(diff).ok()?;
    let mut terms = Vec::new();
    flatten_add(&exp, &mut terms);
    if terms.len() != 2 {
        return None;
    }
    for (p_i, c_i) in [(0, 1), (1, 0)] {
        let (Some(cv), Some((pc, core))) =
            (ms_from_expr(&terms[c_i], 0), split_ms_coeff(&terms[p_i]))
        else {
            continue;
        };
        let mut fs = Vec::new();
        flatten_mul(&core, &mut fs);
        if fs.len() != 2 {
            continue;
        }
        let (Expr::Func(k1, a1), Expr::Func(k2, a2)) = (&fs[0], &fs[1]) else {
            continue;
        };
        if a1.len() != 1 || a2.len() != 1 {
            continue;
        }
        let ratio = ms_div(&ms_neg(&cv), &pc)?;
        let sign = if ratio == ms_i64(1) {
            1i64
        } else if ratio == ms_i64(-1) {
            -1i64
        } else {
            continue;
        };
        if matches!(
            (*k1, *k2),
            (FuncKind::Tan, FuncKind::Cot) | (FuncKind::Cot, FuncKind::Tan)
        ) {
            let (ang1, ang2) = (linear_angle(&a1[0], var)?, linear_angle(&a2[0], var)?);
            let b2 = build_angle_expr(&ang2, var);
            let rhs_a = if sign > 0 { b2 } else { neg_expr(b2) };
            let lin = linear_angle(&diff_expr(&build_angle_expr(&ang1, var), &rhs_a), var)?;
            return lift_trig_value(FuncKind::Tan, &Expr::int(0), &lin);
        }
    }
    None
}

type TanTermList = (Vec<(Ms, AngleLin)>, Ms, Vec<AngleLin>);

fn parse_tan_triple_terms(exp: &Expr, var: &SymbolId) -> Option<TanTermList> {
    let mut terms = Vec::new();
    flatten_add(exp, &mut terms);
    if terms.len() != 4 {
        return None;
    }
    let mut singles = Vec::new();
    let mut triple = None;
    for t in terms {
        let (c, core) = split_ms_coeff(&t)?;
        let mut fs = Vec::new();
        flatten_mul(&core, &mut fs);
        if fs.len() == 1
            && let Expr::Func(FuncKind::Tan, a) = &fs[0]
            && a.len() == 1
        {
            singles.push((c, linear_angle(&a[0], var)?));
        } else if fs.len() == 3 && triple.is_none() {
            let mut angs = Vec::new();
            for f in fs {
                let Expr::Func(FuncKind::Tan, a) = f else {
                    return None;
                };
                if a.len() != 1 {
                    return None;
                }
                angs.push(linear_angle(&a[0], var)?);
            }
            triple = Some((c, angs));
        } else {
            return None;
        }
    }
    let (tc, tangs) = triple?;
    (singles.len() == 3).then_some((singles, tc, tangs))
}

/// Solves `c*(tan A - tan B) + d*tan C + d*tan A * tan B * tan C = 0`.
fn try_tan_diff_triple(diff: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let (singles, tc, tangs) = parse_tan_triple_terms(&canon_expand(diff).ok()?, var)?;
    for ci in 0..3 {
        let (ai, bi) = ((ci + 1) % 3, (ci + 2) % 3);
        let ((cc, ca), (ca_c, aa), (cb_c, ba)) = (&singles[ci], &singles[ai], &singles[bi]);
        if *cc != tc || *ca_c != ms_neg(cb_c) {
            continue;
        }
        if ![aa, ba, ca]
            .iter()
            .all(|x| tangs.iter().any(|y| same_angle(x, y)))
        {
            continue;
        }
        let ab = diff_expr(&build_angle_expr(aa, var), &build_angle_expr(ba, var));
        let f1 = Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::mul(vec![
                    ms_to_expr(ca_c),
                    Expr::func(FuncKind::Tan, vec![ab.clone()]),
                ]),
                Expr::mul(vec![
                    ms_to_expr(cc),
                    Expr::func(FuncKind::Tan, vec![build_angle_expr(ca, var)]),
                ]),
            ]),
            Expr::int(0),
        );
        let f2 = Expr::rel(RelOp::Eq, Expr::func(FuncKind::Cos, vec![ab]), Expr::int(0));
        let mut out = solve_periodic_eq(&f1, var)?;
        out.extend(solve_periodic_eq(&f2, var)?);
        return Some(out);
    }
    None
}

/// Simplifies `(sin u + cos u)^2 / cos(2u) -> (1 + tan u)/(1 - tan u)` and
/// `(1 + k*cot(u)*tan(v)) / (tan(u) + k*tan(v)) -> cot(u)`.
fn rewrite_special_tan_ratios(expr: &Expr, var: &SymbolId) -> Expr {
    map_expr(expr, &mut |e| {
        let Expr::Mul(xs) = e else { return None };
        let (mut num_f, mut den_f) = (Vec::new(), Vec::new());
        for x in xs {
            if let Expr::Pow(b, p) = x
                && matches!(p.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
            {
                den_f.push(b.as_ref().clone());
            } else {
                num_f.push(x.clone());
            }
        }
        let [den] = den_f.as_slice() else { return None };
        if let Some(u) = match_cos_double_ratio(&num_f, den, var) {
            let tu = Expr::func(FuncKind::Tan, vec![u]);
            let ratio = Expr::mul(vec![
                Expr::add(vec![Expr::int(1), tu.clone()]),
                Expr::pow(Expr::add(vec![Expr::int(1), neg_expr(tu)]), Expr::int(-1)),
            ]);
            let rest: Vec<Expr> = num_f
                .into_iter()
                .filter(|f| !f.free_symbols().contains(var))
                .chain(core::iter::once(ratio))
                .collect();
            return Some(prod_expr(rest));
        }
        if let Some((u, rest_const)) = match_cot_cancel_ratio(&num_f, den, var) {
            let cot_u = Expr::pow(Expr::func(FuncKind::Tan, vec![u]), Expr::int(-1));
            return Some(Expr::mul(vec![rest_const, cot_u]));
        }
        None
    })
}

fn match_cos_double_ratio(num_f: &[Expr], den: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Func(FuncKind::Cos, da) = den else {
        return None;
    };
    if da.len() != 1 {
        return None;
    }
    let d_ang = linear_angle(&da[0], var)?;
    let var_facs: Vec<&Expr> = num_f
        .iter()
        .filter(|f| f.free_symbols().contains(var))
        .collect();
    let [Expr::Pow(b, p)] = var_facs.as_slice() else {
        return None;
    };
    if !matches!(p.as_ref(), Expr::Int(v) if v.to_i64() == Some(2)) {
        return None;
    }
    let mut terms = Vec::new();
    flatten_add(b, &mut terms);
    if terms.len() != 2 {
        return None;
    }
    let (Expr::Func(k1, a1), Expr::Func(k2, a2)) = (&terms[0], &terms[1]) else {
        return None;
    };
    if a1.len() != 1 || a2.len() != 1 || a1[0] != a2[0] {
        return None;
    }
    if !matches!(
        (*k1, *k2),
        (FuncKind::Sin, FuncKind::Cos) | (FuncKind::Cos, FuncKind::Sin)
    ) {
        return None;
    }
    let lin2 = linear_angle(
        &canon(&Expr::mul(vec![Expr::int(2), a1[0].clone()])).ok()?,
        var,
    )?;
    same_angle(&lin2, &d_ang).then(|| a1[0].clone())
}

fn match_cot_cancel_ratio(num_f: &[Expr], den: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let (mut consts, mut vars) = (Vec::new(), Vec::new());
    for f in num_f {
        if f.free_symbols().contains(var) {
            vars.push(f);
        } else {
            consts.push(f.clone());
        }
    }
    let [num] = vars.as_slice() else { return None };
    let mut d_terms = Vec::new();
    flatten_add(den, &mut d_terms);
    if d_terms.len() != 2 {
        return None;
    }
    let u = d_terms.iter().find_map(|t| match t {
        Expr::Func(FuncKind::Tan, a) if a.len() == 1 => Some(a[0].clone()),
        _ => None,
    })?;
    let test = Expr::add(vec![
        Expr::mul(vec![
            Expr::func(FuncKind::Tan, vec![u.clone()]),
            (*num).clone(),
        ]),
        neg_expr(den.clone()),
    ]);
    let rw_cot = map_expr(&test, &mut |e| {
        if let Expr::Func(FuncKind::Cot, a) = e
            && a.len() == 1
            && a[0] == u
        {
            return Some(Expr::pow(
                Expr::func(FuncKind::Tan, vec![u.clone()]),
                Expr::int(-1),
            ));
        }
        None
    });
    (canon_expand(&rw_cot).ok() == Some(Expr::int(0))).then(|| (u, prod_expr(consts)))
}

/// Clears rational denominators in `tan(u)` (including `tan/cot(2u)` and `tan/cot(3u)`)
/// and solves the resulting `MsPoly`.
fn try_rational_tan_poly(expr: &Expr, var: &SymbolId) -> Option<Vec<Family>> {
    let ang = find_base_angle(expr, var)?;
    let t_sym = SymbolId::new("__t_tan_v43");
    let mut ok = true;
    let in_t = map_expr(expr, &mut |e| match e {
        Expr::Func(FuncKind::Sin | FuncKind::Cos | FuncKind::Sec | FuncKind::Csc, a)
            if a.iter().any(|x| x.free_symbols().contains(var)) =>
        {
            ok = false;
            None
        }
        Expr::Func(k @ (FuncKind::Tan | FuncKind::Cot), a)
            if a.len() == 1 && a[0].free_symbols().contains(var) =>
        {
            let Some(m) = linear_angle(&a[0], var).and_then(|al| int_angle_mult(&al, &ang)) else {
                ok = false;
                return None;
            };
            let Some(rw) = tan_mult_in_t(*k, m, &t_sym) else {
                ok = false;
                return None;
            };
            Some(rw)
        }
        _ => None,
    });
    if !ok || in_t.free_symbols().contains(var) || !in_t.free_symbols().contains(&t_sym) {
        return None;
    }
    let poly = extract_var_ms_poly(&clear_neg_pow_in(&in_t, &t_sym)?, &t_sym)?;
    let mut fams = Vec::new();
    for r in solve_ms_poly(&poly)? {
        fams.extend(lift_trig_value(FuncKind::Tan, &r, &ang)?);
    }
    Some(fams)
}

fn int_angle_mult(a: &AngleLin, base: &AngleLin) -> Option<i64> {
    let ratio = match (&a.slope, &base.slope) {
        (PeriodUnit::Rat(s1), PeriodUnit::Rat(s2)) => s1.checked_div(s2).ok()?,
        (PeriodUnit::Pi(s1), PeriodUnit::Pi(s2)) => s1.checked_div(s2).ok()?,
        _ => return None,
    };
    let m = ratio
        .is_integer()
        .then(|| ratio.numer().to_i64())
        .flatten()?;
    if !(-3..=3).contains(&m) || m == 0 {
        return None;
    }
    let expected = Expr::mul(vec![rat_expr(&Rat::from_i64(m)), base.shift.clone()]);
    (canon(&diff_expr(&a.shift, &expected)).ok() == Some(Expr::int(0))).then_some(m)
}

fn tan_mult_in_t(kind: FuncKind, m: i64, t_sym: &SymbolId) -> Option<Expr> {
    let t = Expr::Symbol(t_sym.clone());
    let t2 = Expr::pow(t.clone(), Expr::int(2));
    let t3 = Expr::pow(t.clone(), Expr::int(3));
    let (num, den) = match m.abs() {
        1 => (t, Expr::int(1)),
        2 => (
            Expr::mul(vec![Expr::int(2), t]),
            Expr::add(vec![Expr::int(1), neg_expr(t2)]),
        ),
        3 => (
            Expr::add(vec![Expr::mul(vec![Expr::int(3), t]), neg_expr(t3)]),
            Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-3), t2])]),
        ),
        _ => return None,
    };
    let (n, d) = if kind == FuncKind::Tan {
        (num, den)
    } else {
        (den, num)
    };
    let raw = if d == Expr::int(1) {
        n
    } else {
        Expr::mul(vec![n, Expr::pow(d, Expr::int(-1))])
    };
    Some(if m < 0 { neg_expr(raw) } else { raw })
}

pub(super) fn clear_neg_pow_in(expr: &Expr, sym: &SymbolId) -> Option<Expr> {
    let mut cur = expr.clone();
    for _ in 0..4 {
        let Some(den) = find_neg_pow_for(&cur, sym) else {
            return canon_expand(&cur).ok();
        };
        cur = canon_expand(&Expr::mul(vec![cur, den])).ok()?;
    }
    let out = canon_expand(&cur).ok()?;
    find_neg_pow_for(&out, sym).is_none().then_some(out)
}

fn find_neg_pow_for(expr: &Expr, sym: &SymbolId) -> Option<Expr> {
    if let Expr::Pow(b, e) = expr
        && let Expr::Int(v) = e.as_ref()
        && v.is_negative()
        && b.free_symbols().contains(sym)
    {
        return Some(b.as_ref().clone());
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_neg_pow_for(x, sym))
        }
        Expr::Pow(b, e) => find_neg_pow_for(b, sym).or_else(|| find_neg_pow_for(e, sym)),
        _ => None,
    }
}

pub(super) fn extract_var_ms_poly(expr: &Expr, sym: &SymbolId) -> Option<MsPoly> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let mut acc: MsPoly = BTreeMap::new();
    for term in terms {
        let mut facs = Vec::new();
        flatten_mul(&term, &mut facs);
        let (mut c, mut deg) = (ms_i64(1), 0u32);
        for f in facs {
            if !f.free_symbols().contains(sym) {
                c = ms_mul(&c, &ms_from_expr(&f, 0)?)?;
            } else if f == Expr::Symbol(sym.clone()) {
                deg += 1;
            } else if let Expr::Pow(b, e) = f
                && *b == Expr::Symbol(sym.clone())
                && let Expr::Int(n) = e.as_ref()
                && let Some(p) = n.to_i64().filter(|&v| (0..=6).contains(&v))
            {
                deg += p as u32;
            } else {
                return None;
            }
        }
        if deg > 6 {
            return None;
        }
        acc = poly_add(&acc, &BTreeMap::from([(deg, c)]))?;
    }
    (!acc.is_empty()).then_some(acc)
}
