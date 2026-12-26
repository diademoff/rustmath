//! Critical-equation decomposition for periodic unit-circle cell solving.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::cell_eq_ext::{expand_fams_mod, solve_eq_families};
use super::eval_num::{any_node, flatten_add, flatten_mul, is_circ};
use super::ext::{PeriodKind, diff_expr, neg_expr};

/// Collects exact roots (in `[0, T)`) of `eq` (`lhs = rhs`) for periodic cells.
pub(super) fn solve_crit_eq(
    eq: &Expr,
    var: &SymbolId,
    period: &PeriodKind,
    depth: usize,
) -> Vec<(Expr, f64)> {
    if depth > 3 {
        return Vec::new();
    }
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Vec::new();
    };
    let mut out = Vec::new();
    if let Some(sub_eqs) = decompose_crit_eq(l, r, var) {
        for sub in sub_eqs {
            out.extend(solve_crit_eq(&sub, var, period, depth + 1));
        }
        return out;
    }
    if let Some(fams) = solve_eq_families(eq, l, r, var) {
        expand_fams_mod(&fams, period, &mut out);
    }
    out
}

fn decompose_crit_eq(l: &Expr, r: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    if let Some(eqs) = decompose_radical_eq(l, r) {
        return Some(eqs);
    }
    if let Some(eqs) = decompose_product_eq(l, r, var) {
        return Some(eqs);
    }
    if let Some(cleared) = clear_simple_trig_eq(l, r) {
        return Some(vec![cleared]);
    }
    split_cos2_linear_combo(l, r, var).or_else(|| split_double_sin_combo(l, r))
}

fn decompose_radical_eq(l: &Expr, r: &Expr) -> Option<Vec<Expr>> {
    match (l, r) {
        (Expr::Func(FuncKind::Sqrt, a), Expr::Func(FuncKind::Sqrt, b))
            if a.len() == 1 && b.len() == 1 =>
        {
            return Some(vec![Expr::rel(RelOp::Eq, a[0].clone(), b[0].clone())]);
        }
        (Expr::Func(FuncKind::Sqrt, a), other) | (other, Expr::Func(FuncKind::Sqrt, a))
            if a.len() == 1 =>
        {
            return Some(vec![Expr::rel(
                RelOp::Eq,
                a[0].clone(),
                Expr::pow(other.clone(), Expr::int(2)),
            )]);
        }
        _ => {}
    }
    square_two_sqrts(l, r)
        .or_else(|| square_two_sqrts(r, l))
        .map(|eq| vec![eq])
}

fn decompose_product_eq(l: &Expr, r: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let prod = if is_zero_e(r) {
        l
    } else if is_zero_e(l) {
        r
    } else {
        return None;
    };
    let mut fs = Vec::new();
    flatten_mul(prod, &mut fs);
    let var_fs: Vec<&Expr> = fs
        .into_iter()
        .filter(|f| f.free_symbols().contains(var))
        .collect();
    if var_fs.len() < 2 {
        return None;
    }
    Some(
        var_fs
            .into_iter()
            .filter(|f| !matches!(f, Expr::Pow(_, e) if is_neg_int(e)))
            .map(|f| Expr::rel(RelOp::Eq, f.clone(), Expr::int(0)))
            .collect(),
    )
}

fn square_two_sqrts(sum: &Expr, c: &Expr) -> Option<Expr> {
    let Expr::Add(xs) = sum else {
        return None;
    };
    let [Expr::Func(FuncKind::Sqrt, a), Expr::Func(FuncKind::Sqrt, b)] = xs.as_slice() else {
        return None;
    };
    if a.len() != 1 || b.len() != 1 || !c.free_symbols().is_empty() {
        return None;
    }
    let lhs = Expr::pow(
        Expr::add(vec![
            a[0].clone(),
            b[0].clone(),
            neg_expr(Expr::pow(c.clone(), Expr::int(2))),
        ]),
        Expr::int(2),
    );
    let rhs = Expr::mul(vec![Expr::int(4), a[0].clone(), b[0].clone()]);
    Some(Expr::rel(RelOp::Eq, lhs, rhs))
}

fn clear_simple_trig_eq(l: &Expr, r: &Expr) -> Option<Expr> {
    let diff = diff_expr(l, r);
    let has_div = any_node(&diff, &|e| {
        matches!(e, Expr::Pow(_, p) if is_neg_int(p))
            || matches!(e, Expr::Func(FuncKind::Cot | FuncKind::Tan, _))
    });
    if !has_div {
        return None;
    }
    let (nl, dl) = as_trig_frac(l)?;
    let (nr, dr) = as_trig_frac(r)?;
    if dl == Expr::int(1) && dr == Expr::int(1) {
        return None;
    }
    let raw = diff_expr(&Expr::mul(vec![nl, dr]), &Expr::mul(vec![nr, dl]));
    let exp = canon_expand(&raw).ok()?;
    Some(Expr::rel(RelOp::Eq, fold_pythag_sum(&exp), Expr::int(0)))
}

fn as_trig_frac(e: &Expr) -> Option<(Expr, Expr)> {
    match e {
        Expr::Func(FuncKind::Cot, a) if a.len() == 1 => Some((
            Expr::func(FuncKind::Cos, a.clone()),
            Expr::func(FuncKind::Sin, a.clone()),
        )),
        Expr::Func(FuncKind::Tan, a) if a.len() == 1 => Some((
            Expr::func(FuncKind::Sin, a.clone()),
            Expr::func(FuncKind::Cos, a.clone()),
        )),
        Expr::Pow(b, p) if **p == Expr::int(-1) => {
            let (n, d) = as_trig_frac(b)?;
            Some((d, n))
        }
        Expr::Mul(xs) => xs
            .iter()
            .try_fold((Expr::int(1), Expr::int(1)), |(n, d), x| {
                let (xn, xd) = as_trig_frac(x)?;
                Some((Expr::mul(vec![n, xn]), Expr::mul(vec![d, xd])))
            }),
        _ => Some((e.clone(), Expr::int(1))),
    }
}

/// Replaces `sin(u)^2` with `1 - cos(u)^2` to simplify cleared trig sums.
pub(super) fn fold_pythag_sum(e: &Expr) -> Expr {
    let mut terms = Vec::new();
    flatten_add(e, &mut terms);
    let mut out = Vec::with_capacity(terms.len());
    for t in terms {
        if let Some((c, u)) = scaled_sin_sq(t) {
            out.push(c.clone());
            out.push(Expr::mul(vec![
                Expr::int(-1),
                c,
                Expr::pow(Expr::func(FuncKind::Cos, vec![u]), Expr::int(2)),
            ]));
        } else {
            out.push(t.clone());
        }
    }
    canon(&Expr::add(out)).unwrap_or_else(|_| e.clone())
}

fn scaled_sin_sq(t: &Expr) -> Option<(Expr, Expr)> {
    let mut fs = Vec::new();
    flatten_mul(t, &mut fs);
    let (mut coeff, mut u) = (Vec::new(), None);
    for f in fs {
        if let Expr::Pow(b, p) = f
            && **p == Expr::int(2)
            && let Expr::Func(FuncKind::Sin, a) = b.as_ref()
            && a.len() == 1
            && u.is_none()
        {
            u = Some(a[0].clone());
        } else {
            coeff.push(f.clone());
        }
    }
    let arg = u?;
    let c = match coeff.len() {
        0 => Expr::int(1),
        1 => coeff.remove(0),
        _ => Expr::mul(coeff),
    };
    Some((c, arg))
}

fn split_cos2_linear_combo(l: &Expr, r: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let (u, cs, cc, c2) = parse_cos2_combo(&canon_expand(&diff_expr(l, r)).ok()?, var)?;
    let neg_cs = cs
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()?;
    let (su, cu) = (
        Expr::func(FuncKind::Sin, vec![u.clone()]),
        Expr::func(FuncKind::Cos, vec![u]),
    );
    if cc == neg_cs && !cc.is_zero() {
        let f1 = diff_expr(&cu, &su);
        let f2 = Expr::add(vec![
            cc.to_expr(),
            Expr::mul(vec![c2.to_expr(), Expr::add(vec![cu, su])]),
        ]);
        return Some(vec![
            Expr::rel(RelOp::Eq, f1, Expr::int(0)),
            Expr::rel(RelOp::Eq, f2, Expr::int(0)),
        ]);
    }
    if cc == cs && !cc.is_zero() {
        let f1 = Expr::add(vec![cu.clone(), su.clone()]);
        let f2 = Expr::add(vec![
            cc.to_expr(),
            Expr::mul(vec![c2.to_expr(), diff_expr(&cu, &su)]),
        ]);
        return Some(vec![
            Expr::rel(RelOp::Eq, f1, Expr::int(0)),
            Expr::rel(RelOp::Eq, f2, Expr::int(0)),
        ]);
    }
    None
}

fn parse_cos2_combo(diff: &Expr, var: &SymbolId) -> Option<(Expr, QuadSurd, QuadSurd, QuadSurd)> {
    let mut terms = Vec::new();
    flatten_add(diff, &mut terms);
    let z = QuadSurd::from_rat(&Rat::zero());
    let (mut cs, mut cc, mut c2) = (z.clone(), z.clone(), z);
    let (mut u_opt, mut u2_opt): (Option<Expr>, Option<Expr>) = (None, None);
    for t in terms {
        let (coeff, k, arg) = scaled_single_circ(t)?;
        if !arg.free_symbols().contains(var) {
            return None;
        }
        match k {
            FuncKind::Sin => {
                if u_opt.as_ref().is_some_and(|p| *p != arg) {
                    return None;
                }
                u_opt.get_or_insert(arg);
                cs = cs.checked_add(&coeff).ok()?;
            }
            FuncKind::Cos => {
                if let Some(ref u) = u_opt
                    && canon(&Expr::mul(vec![Expr::int(2), u.clone()]))
                        .ok()
                        .as_ref()
                        == Some(&arg)
                {
                    u2_opt.get_or_insert(arg);
                    c2 = c2.checked_add(&coeff).ok()?;
                } else if u_opt.is_none() || u_opt.as_ref() == Some(&arg) {
                    u_opt.get_or_insert(arg);
                    cc = cc.checked_add(&coeff).ok()?;
                } else {
                    u2_opt.get_or_insert(arg);
                    c2 = c2.checked_add(&coeff).ok()?;
                }
            }
            _ => return None,
        }
    }
    let (u, u2) = (u_opt?, u2_opt?);
    (canon(&Expr::mul(vec![Expr::int(2), u.clone()])).ok() == Some(u2) && !c2.is_zero())
        .then_some((u, cs, cc, c2))
}

fn split_double_sin_combo(l: &Expr, r: &Expr) -> Option<Vec<Expr>> {
    let diff = canon_expand(&diff_expr(l, r)).ok()?;
    let mut terms = Vec::new();
    flatten_add(&diff, &mut terms);
    if terms.len() != 2 {
        return None;
    }
    let (c1, k1, a1) = scaled_single_circ(terms[0])?;
    let (c2, k2, a2) = scaled_single_circ(terms[1])?;
    let d1 = canon(&Expr::mul(vec![Expr::int(2), a1.clone()])).ok()?;
    let d2 = canon(&Expr::mul(vec![Expr::int(2), a2.clone()])).ok()?;
    let (base_c, base_k, base_u, dbl_c) = if d1 == a2 && k2 == FuncKind::Sin {
        (c1, k1, a1, c2)
    } else if d2 == a1 && k1 == FuncKind::Sin {
        (c2, k2, a2, c1)
    } else {
        return None;
    };
    let other_k = match base_k {
        FuncKind::Sin => FuncKind::Cos,
        FuncKind::Cos => FuncKind::Sin,
        _ => return None,
    };
    let two_dbl = dbl_c
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
        .ok()?;
    let f1 = Expr::func(base_k, vec![base_u.clone()]);
    let f2 = Expr::add(vec![
        base_c.to_expr(),
        Expr::mul(vec![two_dbl.to_expr(), Expr::func(other_k, vec![base_u])]),
    ]);
    Some(vec![
        Expr::rel(RelOp::Eq, f1, Expr::int(0)),
        Expr::rel(RelOp::Eq, f2, Expr::int(0)),
    ])
}

pub(super) fn scaled_single_circ(t: &Expr) -> Option<(QuadSurd, FuncKind, Expr)> {
    let mut fs = Vec::new();
    flatten_mul(t, &mut fs);
    let (mut coeff, mut trig) = (QuadSurd::from_rat(&Rat::one()), None);
    for f in fs {
        if f.free_symbols().is_empty() {
            coeff = coeff
                .checked_mul(&QuadSurd::try_from_expr(&canon(f).ok()?).ok()??)
                .ok()?;
        } else if let Expr::Func(k, a) = f
            && a.len() == 1
            && is_circ(*k)
            && trig.is_none()
        {
            trig = Some((*k, canon(&a[0]).ok()?));
        } else {
            return None;
        }
    }
    let (k, a) = trig?;
    Some((coeff, k, a))
}

fn is_zero_e(e: &Expr) -> bool {
    matches!(e, Expr::Int(v) if v.is_zero()) || matches!(e, Expr::Rat(r) if r.is_zero())
}

fn is_neg_int(e: &Expr) -> bool {
    crate::canon::eval::as_int(e).is_some_and(Int::is_negative)
}
