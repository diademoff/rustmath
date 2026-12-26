//! 3-radical linear-dependency 2-var systems (RA1b).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, RuleId, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::common::{
    clean, dedup_tuples, diff_expr, exact_cmp, neg_expr, poly_coeff_1, poly_const,
    poly_total_degree, rat_expr, solve_quad_rat, sub_one, tuple_ok,
};
use super::radabs::RadSysAns;

/// RA1b: 2 linear equations in 3 `sqrt(L_i(x, y))` with linear radicands `L_i`.
pub(super) fn try_three_sqrt_dep(items: &[Expr], syms: &[SymbolId]) -> Option<RadSysAns> {
    let atoms = [
        SymbolId::new("__r0"),
        SymbolId::new("__r1"),
        SymbolId::new("__r2"),
    ];
    let (eq_polys, rad_mps) = parse_three_sqrt_system(items, syms, &atoms)?;
    let (x, y) = (&syms[0], &syms[1]);
    let (i, j, k, dep) = find_lin_dep(&rad_mps, x, y)?;
    let (_piv, line) = solve_3atom_lines(&eq_polys[0], &eq_polys[1], &atoms)?;
    let t = SymbolId::new("__rt");
    let sq: Vec<Expr> = (0..3)
        .map(|idx| Expr::pow(line[idx].clone(), Expr::int(2)))
        .collect();
    let comb = Expr::add(vec![
        Expr::mul(vec![rat_expr(&dep.0), sq[i].clone()]),
        Expr::mul(vec![rat_expr(&dep.1), sq[j].clone()]),
        neg_expr(sq[k].clone()),
        rat_expr(&dep.2),
    ]);
    let poly = UniPoly::from_expr(&comb, &t).ok()??;
    if poly.is_zero() || poly.degree()? > 2 {
        return None;
    }
    let roots = solve_quad_rat(&poly.coeff(2), &poly.coeff(1), &poly.coeff(0))?;
    let tuples = lift_three_sqrt_roots(items, &rad_mps, x, y, i, j, &t, &line, roots);
    Some(RadSysAns {
        vars: syms.to_vec(),
        tuples: dedup_tuples(syms, tuples),
        rule: RuleId::new("sys_v43_rad_iso"),
    })
}

fn parse_three_sqrt_system(
    items: &[Expr],
    syms: &[SymbolId],
    atoms: &[SymbolId; 3],
) -> Option<(Vec<MultiPoly>, Vec<MultiPoly>)> {
    let mut rads = Vec::new();
    for eq in items {
        collect_lin_sqrts(eq, &mut rads);
    }
    if rads.len() != 3 {
        return None;
    }
    let eq_polys = items
        .iter()
        .map(|eq| {
            let Expr::Rel(RelOp::Eq, l, r) = eq else {
                return None;
            };
            let rw = replace_sqrts(&diff_expr(l, r), &rads, atoms);
            let mp = MultiPoly::from_expr(&rw).ok()??;
            (poly_total_degree(&mp) == 1 && !mp.free_symbols_in(syms)).then_some(mp)
        })
        .collect::<Option<Vec<_>>>()?;
    let rad_mps = rads
        .iter()
        .map(|r| {
            MultiPoly::from_expr(r)
                .ok()
                .flatten()
                .filter(|p| poly_total_degree(p) == 1)
        })
        .collect::<Option<Vec<_>>>()?;
    Some((eq_polys, rad_mps))
}

#[allow(clippy::too_many_arguments)]
fn lift_three_sqrt_roots(
    items: &[Expr],
    rad_mps: &[MultiPoly],
    x: &SymbolId,
    y: &SymbolId,
    i: usize,
    j: usize,
    t: &SymbolId,
    line: &[Expr; 3],
    roots: Vec<Expr>,
) -> Vec<BTreeMap<SymbolId, Expr>> {
    let mut tuples = Vec::new();
    for rv in roots {
        let vals: Vec<Expr> = line.iter().map(|le| clean(&sub_one(le, t, &rv))).collect();
        if vals
            .iter()
            .any(|v| exact_cmp(v, &Expr::int(0)) == Some(Ordering::Less))
        {
            continue;
        }
        let li = clean(&Expr::pow(vals[i].clone(), Expr::int(2)));
        let lj = clean(&Expr::pow(vals[j].clone(), Expr::int(2)));
        if let Some((xv, yv)) = invert_2x2_lin(&rad_mps[i], &rad_mps[j], x, y, &li, &lj) {
            let env = BTreeMap::from([(x.clone(), xv), (y.clone(), yv)]);
            if tuple_ok(items, &env) {
                tuples.push(env);
            }
        }
    }
    tuples
}

trait FreeIn {
    fn free_symbols_in(&self, syms: &[SymbolId]) -> bool;
}

impl FreeIn for MultiPoly {
    fn free_symbols_in(&self, syms: &[SymbolId]) -> bool {
        self.terms()
            .keys()
            .any(|m| syms.iter().any(|s| m.contains_key(s)))
    }
}

fn collect_lin_sqrts(e: &Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && !a[0].free_symbols().is_empty() => {
            if !out.iter().any(|p| p == &a[0]) {
                out.push(a[0].clone());
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for x in xs {
                collect_lin_sqrts(x, out);
            }
        }
        Expr::Pow(b, ex) => {
            collect_lin_sqrts(b, out);
            collect_lin_sqrts(ex, out);
        }
        Expr::Rel(_, l, r) => {
            collect_lin_sqrts(l, out);
            collect_lin_sqrts(r, out);
        }
        _ => {}
    }
}

fn replace_sqrts(e: &Expr, rads: &[Expr], atoms: &[SymbolId; 3]) -> Expr {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            for (r, at) in rads.iter().zip(atoms) {
                if &a[0] == r {
                    return Expr::Symbol(at.clone());
                }
            }
            e.clone()
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| replace_sqrts(c, rads, atoms)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| replace_sqrts(c, rads, atoms)).collect()),
        Expr::Pow(b, ex) => Expr::pow(
            replace_sqrts(b, rads, atoms),
            replace_sqrts(ex, rads, atoms),
        ),
        _ => e.clone(),
    }
}

type LinDepSpec = (usize, usize, usize, (Rat, Rat, Rat));

/// Finds `(i, j, k, (alpha, beta, gamma))` with `alpha*L_i + beta*L_j + gamma == L_k`.
fn find_lin_dep(mps: &[MultiPoly], x: &SymbolId, y: &SymbolId) -> Option<LinDepSpec> {
    for (i, j, k) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] {
        let (a1, b1, c1) = (
            poly_coeff_1(&mps[i], x, 1),
            poly_coeff_1(&mps[i], y, 1),
            poly_const(&mps[i]),
        );
        let (a2, b2, c2) = (
            poly_coeff_1(&mps[j], x, 1),
            poly_coeff_1(&mps[j], y, 1),
            poly_const(&mps[j]),
        );
        let det = a1
            .checked_mul(&b2)
            .ok()?
            .checked_sub(&a2.checked_mul(&b1).ok()?)
            .ok()?;
        if det.is_zero() {
            continue;
        }
        let (ak, bk, ck) = (
            poly_coeff_1(&mps[k], x, 1),
            poly_coeff_1(&mps[k], y, 1),
            poly_const(&mps[k]),
        );
        let al = ak
            .checked_mul(&b2)
            .ok()?
            .checked_sub(&bk.checked_mul(&a2).ok()?)
            .ok()?
            .checked_div(&det)
            .ok()?;
        let be = a1
            .checked_mul(&bk)
            .ok()?
            .checked_sub(&b1.checked_mul(&ak).ok()?)
            .ok()?
            .checked_div(&det)
            .ok()?;
        let ga = ck
            .checked_sub(&al.checked_mul(&c1).ok()?)
            .ok()?
            .checked_sub(&be.checked_mul(&c2).ok()?)
            .ok()?;
        return Some((i, j, k, (al, be, ga)));
    }
    None
}

fn solve_3atom_lines(
    e1: &MultiPoly,
    e2: &MultiPoly,
    atoms: &[SymbolId; 3],
) -> Option<(usize, [Expr; 3])> {
    let t = SymbolId::new("__rt");
    for piv in 0..3 {
        let o1 = (piv + 1) % 3;
        let o2 = (piv + 2) % 3;
        let (a11, a12, p1, c1) = (
            poly_coeff_1(e1, &atoms[o1], 1),
            poly_coeff_1(e1, &atoms[o2], 1),
            poly_coeff_1(e1, &atoms[piv], 1),
            poly_const(e1),
        );
        let (a21, a22, p2, c2) = (
            poly_coeff_1(e2, &atoms[o1], 1),
            poly_coeff_1(e2, &atoms[o2], 1),
            poly_coeff_1(e2, &atoms[piv], 1),
            poly_const(e2),
        );
        let det = a11
            .checked_mul(&a22)
            .ok()?
            .checked_sub(&a12.checked_mul(&a21).ok()?)
            .ok()?;
        if det.is_zero() {
            continue;
        }
        let lin_e = |r1: &Rat, r2: &Rat, k1: &Rat, k2: &Rat| -> Option<Expr> {
            let s = k1
                .checked_mul(r1)
                .ok()?
                .checked_sub(&k2.checked_mul(r2).ok()?)
                .ok()?
                .neg_val()
                .checked_div(&det)
                .ok()?;
            Some(rat_expr(&s))
        };
        let m1 = lin_e(&a22, &a12, &p1, &p2)?;
        let q1 = lin_e(&a22, &a12, &c1, &c2)?;
        let m2 = lin_e(&a11, &a21, &p2, &p1)?;
        let q2 = lin_e(&a11, &a21, &c2, &c1)?;
        let mut out = [Expr::int(0), Expr::int(0), Expr::int(0)];
        out[piv] = Expr::Symbol(t.clone());
        out[o1] = Expr::add(vec![Expr::mul(vec![m1, Expr::Symbol(t.clone())]), q1]);
        out[o2] = Expr::add(vec![Expr::mul(vec![m2, Expr::Symbol(t)]), q2]);
        return Some((piv, out));
    }
    None
}

fn invert_2x2_lin(
    m1: &MultiPoly,
    m2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    v1: &Expr,
    v2: &Expr,
) -> Option<(Expr, Expr)> {
    let (a1, b1, c1) = (
        poly_coeff_1(m1, x, 1),
        poly_coeff_1(m1, y, 1),
        poly_const(m1),
    );
    let (a2, b2, c2) = (
        poly_coeff_1(m2, x, 1),
        poly_coeff_1(m2, y, 1),
        poly_const(m2),
    );
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let r1 = diff_expr(v1, &rat_expr(&c1));
    let r2 = diff_expr(v2, &rat_expr(&c2));
    let inv = rat_expr(&Rat::one().checked_div(&det).ok()?);
    let xv = clean(&Expr::mul(vec![
        inv.clone(),
        diff_expr(
            &Expr::mul(vec![rat_expr(&b2), r1.clone()]),
            &Expr::mul(vec![rat_expr(&b1), r2.clone()]),
        ),
    ]));
    let yv = clean(&Expr::mul(vec![
        inv,
        diff_expr(
            &Expr::mul(vec![rat_expr(&a1), r2]),
            &Expr::mul(vec![rat_expr(&a2), r1]),
        ),
    ]));
    Some((xv, yv))
}
