//! 4-var Vieta-power, infinite GP, and secant-line algebraic systems (A3c–A3e).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, RuleId, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::algsys::AlgSysAns;
use super::common::{
    clean, const_rat, dedup_tuples, diff_expr, exact_eq, func_args, poly_coeff_1, poly_coeff_2,
    poly_const, poly_total_degree, rat_expr, solve_quad_rat, tuple_ok,
};

/// A3c: 4-var Vieta-power `{x1+x2 = c1*p, x1*x2 = c2*q, x1^2 = p*x2, x2^2 = q*x1, x1 != x2}`.
pub(super) fn try_vieta_pow_4var(items: &[Expr], syms: &[SymbolId]) -> Option<AlgSysAns> {
    if syms.len() != 4 || items.len() != 5 {
        return None;
    }
    let (x1, x2) = find_neq_pair(items)?;
    let others: Vec<SymbolId> = syms
        .iter()
        .filter(|s| *s != &x1 && *s != &x2)
        .cloned()
        .collect();
    let eqs: Vec<MultiPoly> = items
        .iter()
        .filter_map(|e| match e {
            Expr::Rel(RelOp::Eq, l, r) => MultiPoly::from_expr(&diff_expr(l, r)).ok().flatten(),
            _ => None,
        })
        .collect();
    if others.len() != 2 || eqs.len() != 4 {
        return None;
    }
    for (pi, qi) in [(0, 1), (1, 0)] {
        let (p, q) = (&others[pi], &others[qi]);
        if let Some((c1, c2)) = match_vieta_pow_eqs(&eqs, &x1, &x2, p, q) {
            let tuples = build_vieta_pow_tuples(items, &x1, &x2, p, q, &c1, &c2)?;
            return Some(AlgSysAns {
                vars: syms.to_vec(),
                tuples: dedup_tuples(syms, tuples),
                rule: RuleId::new("sys_v43_sym_diff"),
            });
        }
    }
    None
}

fn build_vieta_pow_tuples(
    items: &[Expr],
    x1: &SymbolId,
    x2: &SymbolId,
    p: &SymbolId,
    q: &SymbolId,
    c1: &Rat,
    c2: &Rat,
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    let rhs_sum = c1.checked_mul(c2).ok()?;
    let c_term = rhs_sum.checked_mul(c2).ok()?.neg_val();
    let mut tuples = Vec::new();
    for x1v in solve_quad_rat(&Rat::one(), c2, &c_term)? {
        if exact_eq(&x1v, &Expr::int(0)) {
            continue;
        }
        let x2v = clean(&diff_expr(&rat_expr(&rhs_sum), &x1v));
        let qv = clean(&Expr::mul(vec![
            Expr::pow(x2v.clone(), Expr::int(2)),
            Expr::pow(x1v.clone(), Expr::int(-1)),
        ]));
        let env = BTreeMap::from([
            (x1.clone(), x1v),
            (x2.clone(), x2v),
            (p.clone(), rat_expr(c2)),
            (q.clone(), qv),
        ]);
        if tuple_ok(items, &env) {
            tuples.push(env);
        }
    }
    Some(tuples)
}

fn find_neq_pair(items: &[Expr]) -> Option<(SymbolId, SymbolId)> {
    for it in items {
        if let Expr::Rel(RelOp::Neq, l, r) = it
            && let (Expr::Symbol(a), Expr::Symbol(b)) = (l.as_ref(), r.as_ref())
            && a != b
        {
            return Some((a.clone(), b.clone()));
        }
    }
    None
}

fn match_vieta_pow_eqs(
    eqs: &[MultiPoly],
    x1: &SymbolId,
    x2: &SymbolId,
    p: &SymbolId,
    q: &SymbolId,
) -> Option<(Rat, Rat)> {
    let (mut has_p1, mut has_q2, mut c1, mut c2) = (false, false, None, None);
    let sq_p = MultiPoly::var(x1.clone())
        .checked_pow(2)
        .ok()?
        .checked_sub(
            &MultiPoly::var(p.clone())
                .checked_mul(&MultiPoly::var(x2.clone()))
                .ok()?,
        )
        .ok()?;
    let sq_q = MultiPoly::var(x2.clone())
        .checked_pow(2)
        .ok()?
        .checked_sub(
            &MultiPoly::var(q.clone())
                .checked_mul(&MultiPoly::var(x1.clone()))
                .ok()?,
        )
        .ok()?;
    for e in eqs {
        if e == &sq_p || e.checked_neg().ok().as_ref() == Some(&sq_p) {
            has_p1 = true;
        } else if e == &sq_q || e.checked_neg().ok().as_ref() == Some(&sq_q) {
            has_q2 = true;
        } else if poly_total_degree(e) == 1 && poly_const(e).is_zero() {
            let (a, b, cp) = (
                poly_coeff_1(e, x1, 1),
                poly_coeff_1(e, x2, 1),
                poly_coeff_1(e, p, 1),
            );
            if !a.is_zero() && a == b && !cp.is_zero() && poly_coeff_1(e, q, 1).is_zero() {
                c1 = Some(cp.neg_val().checked_div(&a).ok()?);
            }
        } else if poly_total_degree(e) == 2 && poly_const(e).is_zero() {
            let (m, cq) = (poly_coeff_2(e, x1, x2), poly_coeff_1(e, q, 1));
            if !m.is_zero() && !cq.is_zero() && e.terms().len() == 2 {
                c2 = Some(cq.neg_val().checked_div(&m).ok()?);
            }
        }
    }
    (has_p1 && has_q2).then(|| c1.zip(c2)).flatten()
}

/// A3d: Infinite GP `{n in N, |q| < 1, b1*q^(n-1) = C1, S_{n-1}/R_n = C2, b1/(1-q) = C3}`.
pub(super) fn try_inf_gp_3var(items: &[Expr], syms: &[SymbolId]) -> Option<AlgSysAns> {
    if syms.len() != 3 || items.len() != 5 {
        return None;
    }
    let (b1, n, q) = find_inf_gp_vars(items, syms)?;
    let (r1, r2, r3) = extract_inf_gp_consts(items, &b1, &n, &q)?;
    let q_val = r3
        .checked_sub(&r1)
        .ok()?
        .checked_div(&r3.checked_add(&r1.checked_mul(&r2).ok()?).ok()?)
        .ok()?;
    if q_val.is_zero() || q_val.abs() >= Rat::one() {
        return None;
    }
    let b1_val = r3.checked_mul(&Rat::one().checked_sub(&q_val).ok()?).ok()?;
    let p_val = r1.checked_div(&b1_val).ok()?;
    let n_found = (1i32..=30).find(|&k| q_val.checked_pow(k - 1).ok().as_ref() == Some(&p_val))?;
    let env = BTreeMap::from([
        (b1, rat_expr(&b1_val)),
        (n, Expr::int(i64::from(n_found))),
        (q, rat_expr(&q_val)),
    ]);
    let tuples = if tuple_ok(items, &env) {
        vec![env]
    } else {
        Vec::new()
    };
    Some(AlgSysAns {
        vars: syms.to_vec(),
        tuples,
        rule: RuleId::new("sys_v43_side_ineq"),
    })
}

fn find_inf_gp_vars(items: &[Expr], syms: &[SymbolId]) -> Option<(SymbolId, SymbolId, SymbolId)> {
    let (mut n_sym, mut q_sym) = (None, None);
    for it in items {
        if let Some([Expr::Symbol(s), set_e]) = func_args(it, "set_in", 2)
            && func_args(set_e, "set_N", 1).is_some()
        {
            n_sym = Some(s.clone());
        } else if let Expr::Rel(RelOp::Lt, l, r) = it
            && let Expr::Func(FuncKind::Abs, a) = l.as_ref()
            && a.len() == 1
            && let Expr::Symbol(s) = &a[0]
            && const_rat(r) == Some(Rat::one())
        {
            q_sym = Some(s.clone());
        }
    }
    let (n, q) = (n_sym?, q_sym?);
    let b1 = syms.iter().find(|s| *s != &n && *s != &q)?.clone();
    Some((b1, n, q))
}

fn extract_inf_gp_consts(
    items: &[Expr],
    b1: &SymbolId,
    n: &SymbolId,
    q: &SymbolId,
) -> Option<(Rat, Rat, Rat)> {
    let (mut c1, mut c2, mut c3) = (None, None, None);
    let p_sym = SymbolId::new("__gp");
    let t3 = Expr::mul(vec![
        Expr::Symbol(b1.clone()),
        Expr::pow(
            diff_expr(&Expr::int(1), &Expr::Symbol(q.clone())),
            Expr::int(-1),
        ),
    ]);
    let t1 = Expr::mul(vec![Expr::Symbol(b1.clone()), Expr::Symbol(p_sym.clone())]);
    let t2 = Expr::mul(vec![
        diff_expr(&Expr::int(1), &Expr::Symbol(p_sym.clone())),
        Expr::pow(
            Expr::mul(vec![Expr::Symbol(p_sym.clone()), Expr::Symbol(q.clone())]),
            Expr::int(-1),
        ),
    ]);
    for it in items {
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            continue;
        };
        let Some(rhs) = const_rat(r) else { continue };
        let fs = l.free_symbols();
        if fs.len() == 2 && fs.contains(b1) && fs.contains(q) && rat_zero_diff(l, &t3) {
            c3 = Some(rhs);
        } else if fs.len() == 3 {
            let rw = replace_q_pow_n(l, q, n, &p_sym);
            if !rw.free_symbols().contains(n) {
                if rat_zero_diff(&rw, &t1) {
                    c1 = Some(rhs);
                } else if rat_zero_diff(&rw, &t2) {
                    c2 = Some(rhs);
                }
            }
        }
    }
    Some((c1?, c2?, c3?))
}

fn rat_zero_diff(a: &Expr, b: &Expr) -> bool {
    extract_multivar_rational(&diff_expr(a, b))
        .ok()
        .flatten()
        .is_some_and(|(n, _)| n.is_zero())
}

fn replace_q_pow_n(e: &Expr, q: &SymbolId, n: &SymbolId, p_sym: &SymbolId) -> Expr {
    match e {
        Expr::Pow(b, ex) if matches!(b.as_ref(), Expr::Symbol(s) if s == q) => {
            if let Ok(Some(up)) = UniPoly::from_expr(ex, n)
                && up.degree() == Some(1)
                && up.coeff(1) == Rat::one()
            {
                if up.coeff(0) == Rat::from_i64(-1) {
                    return Expr::Symbol(p_sym.clone());
                }
                if up.coeff(0).is_zero() {
                    return Expr::mul(vec![Expr::Symbol(p_sym.clone()), Expr::Symbol(q.clone())]);
                }
            }
            e.clone()
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| replace_q_pow_n(c, q, n, p_sym)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| replace_q_pow_n(c, q, n, p_sym)).collect()),
        Expr::Pow(b, ex) => Expr::pow(
            replace_q_pow_n(b, q, n, p_sym),
            replace_q_pow_n(ex, q, n, p_sym),
        ),
        _ => e.clone(),
    }
}

/// A3e: Chained quadratic-line secant `{P(x1) = Q(x1) = a*x1 + b, P(x2) = Q(x2) = a*x2 + b, x1 != x2}`.
pub(super) fn try_secant_line_4var(items: &[Expr], syms: &[SymbolId]) -> Option<AlgSysAns> {
    if syms.len() != 4 || items.len() != 5 {
        return None;
    }
    let (x1, x2) = find_neq_pair(items)?;
    let ab: Vec<SymbolId> = syms
        .iter()
        .filter(|s| *s != &x1 && *s != &x2)
        .cloned()
        .collect();
    if ab.len() != 2 {
        return None;
    }
    let (d1, l1, l2) = split_secant_eqs(items, &x1, &x2)?;
    for (ai, bi) in [(0, 1), (1, 0)] {
        let (a, b) = (&ab[ai], &ab[bi]);
        let Some(p1) = extract_poly_eq_line(&l1.0, &l1.1, &x1, a, b) else {
            continue;
        };
        let Some(p2) = extract_poly_eq_line(&l2.0, &l2.1, &x2, a, b) else {
            continue;
        };
        if p1 != p2 {
            continue;
        }
        let (_, rem) = p1.checked_div_rem(&d1).ok()?;
        let roots = solve_quad_rat(&d1.coeff(2), &d1.coeff(1), &d1.coeff(0))?;
        let mut tuples = Vec::new();
        if roots.len() == 2 {
            for (r1, r2) in [(&roots[0], &roots[1]), (&roots[1], &roots[0])] {
                let env = BTreeMap::from([
                    (a.clone(), rat_expr(&rem.coeff(1))),
                    (b.clone(), rat_expr(&rem.coeff(0))),
                    (x1.clone(), r1.clone()),
                    (x2.clone(), r2.clone()),
                ]);
                if tuple_ok(items, &env) {
                    tuples.push(env);
                }
            }
        }
        return Some(AlgSysAns {
            vars: syms.to_vec(),
            tuples: dedup_tuples(syms, tuples),
            rule: RuleId::new("sys_v43_sym_diff"),
        });
    }
    None
}

type SecantEqs = (UniPoly, (Expr, Expr), (Expr, Expr));

fn split_secant_eqs(items: &[Expr], x1: &SymbolId, x2: &SymbolId) -> Option<SecantEqs> {
    let (mut q1, mut q2, mut l1, mut l2) = (None, None, None, None);
    for it in items {
        let Expr::Rel(RelOp::Eq, l, r) = it else {
            continue;
        };
        let fs = it.free_symbols();
        if fs.len() == 1 && fs.contains(x1) {
            q1 = UniPoly::from_expr(&diff_expr(l, r), x1).ok()?;
        } else if fs.len() == 1 && fs.contains(x2) {
            q2 = UniPoly::from_expr(&diff_expr(l, r), x2).ok()?;
        } else if fs.contains(x1) && !fs.contains(x2) {
            l1 = Some((l.as_ref().clone(), r.as_ref().clone()));
        } else if fs.contains(x2) && !fs.contains(x1) {
            l2 = Some((l.as_ref().clone(), r.as_ref().clone()));
        }
    }
    let (d1, d2) = (q1?, q2?);
    (d1.degree() == Some(2) && d1.monic().ok()? == d2.monic().ok()?).then_some((d1, l1?, l2?))
}

fn extract_poly_eq_line(
    l: &Expr,
    r: &Expr,
    x: &SymbolId,
    a: &SymbolId,
    b: &SymbolId,
) -> Option<UniPoly> {
    let line = Expr::add(vec![
        Expr::mul(vec![Expr::Symbol(a.clone()), Expr::Symbol(x.clone())]),
        Expr::Symbol(b.clone()),
    ]);
    let line_mp = MultiPoly::from_expr(&line).ok()??;
    for (p_side, l_side) in [(l, r), (r, l)] {
        if MultiPoly::from_expr(l_side).ok()?.as_ref() == Some(&line_mp) {
            return UniPoly::from_expr(p_side, x).ok()?;
        }
    }
    None
}
