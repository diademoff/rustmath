//! Separable `(u, v)` 2-variable trigonometric system solver over `Ms`
//! with compound-before-bare atom replacement and unconditional `sin^2 -> 1 - cos^2`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::{canon, canon_expand};

use super::common::{diff_expr, flatten_add, fresh_params, is_circ, map_expr, neg_expr, sub_var};
use super::ms::{Ms, ms_add, ms_div, ms_mul, ms_neg, ms_sub, ms_to_expr};
use super::ms_poly::solve_ms_poly;
use super::poly::{solve_periodic_eq, split_ms_coeff};
use super::poly_tan::{clear_neg_pow_in, extract_var_ms_poly};
use super::sys::{SysOutcome, SysTuple, diff_expr_from_eq, family_expr};

pub(super) fn try_separable_uv_sys(
    eqs: &[Expr],
    vars: &[SymbolId],
    input: &Expr,
) -> Option<SysOutcome> {
    if eqs.len() != 2 {
        return None;
    }
    let (e0, e1) = unify_pyth_pair(&eqs[0], &eqs[1]);
    let atoms = collect_compound_atoms(&[&e0, &e1], vars);
    if atoms.len() != 2 {
        return None;
    }
    let (u_sym, v_sym) = (SymbolId::new("__u_sys"), SymbolId::new("__v_sys"));
    let repl = |e: &Expr| -> Expr {
        let mut sorted: Vec<(usize, &Expr)> = atoms.iter().enumerate().collect();
        sorted.sort_by_key(|(_, a)| core::cmp::Reverse(expr_size(a)));
        let mut cur = e.clone();
        for (idx, atom) in sorted {
            let sym = if idx == 0 { &u_sym } else { &v_sym };
            cur = map_expr(&cur, &mut |n| {
                (*n == *atom).then(|| Expr::Symbol(sym.clone()))
            });
        }
        cur
    };
    let (r0, r1) = (repl(&e0), repl(&e1));
    if vars
        .iter()
        .any(|v| r0.free_symbols().contains(v) || r1.free_symbols().contains(v))
    {
        return None;
    }
    let pairs = solve_2var_ms_alg(&r0, &r1, &u_sym, &v_sym)?;
    if pairs.is_empty() {
        return Some(SysOutcome::NoSolution);
    }
    lift_atom_pairs(&atoms[0], &atoms[1], &pairs, vars, input)
}

fn unify_pyth_pair(eq0: &Expr, eq1: &Expr) -> (Expr, Expr) {
    let (cos_args, sin_args) = collect_sc_args(&[eq0, eq1]);
    let double_pairs = |args: &[Expr]| -> Vec<(Expr, Expr)> {
        args.iter()
            .filter_map(|u| {
                let tu = canon(&Expr::mul(vec![Expr::int(2), u.clone()])).ok()?;
                Some((tu, u.clone()))
            })
            .collect()
    };
    let two_cos = double_pairs(&cos_args);
    let only_sin: Vec<Expr> = sin_args
        .into_iter()
        .filter(|u| !cos_args.contains(u))
        .collect();
    let two_sin = double_pairs(&only_sin);
    (
        rewrite_pyth_expr(eq0, &cos_args, &two_cos, &two_sin),
        rewrite_pyth_expr(eq1, &cos_args, &two_cos, &two_sin),
    )
}

fn collect_sc_args(exprs: &[&Expr]) -> (Vec<Expr>, Vec<Expr>) {
    let (mut cos_args, mut sin_args) = (Vec::new(), Vec::new());
    for expr in exprs {
        let _ = map_expr(expr, &mut |e| {
            if let Expr::Func(FuncKind::Cos, a) = e
                && a.len() == 1
                && !cos_args.contains(&a[0])
            {
                cos_args.push(a[0].clone());
            } else if let Expr::Func(FuncKind::Sin, a) = e
                && a.len() == 1
                && !sin_args.contains(&a[0])
            {
                sin_args.push(a[0].clone());
            }
            None
        });
    }
    (cos_args, sin_args)
}

fn rewrite_pyth_expr(
    expr: &Expr,
    cos_args: &[Expr],
    two_cos: &[(Expr, Expr)],
    two_sin: &[(Expr, Expr)],
) -> Expr {
    map_expr(expr, &mut |e| {
        if let Expr::Pow(b, p) = e
            && matches!(p.as_ref(), Expr::Int(v) if v.to_i64() == Some(2))
            && let Expr::Func(FuncKind::Sin, a) = b.as_ref()
            && a.len() == 1
            && cos_args.contains(&a[0])
        {
            let c = Expr::func(FuncKind::Cos, a.clone());
            return Some(Expr::add(vec![
                Expr::int(1),
                neg_expr(Expr::pow(c, Expr::int(2))),
            ]));
        }
        if let Expr::Func(FuncKind::Cos, a) = e
            && a.len() == 1
            && let Ok(ca) = canon(&a[0])
        {
            if let Some((_, u)) = two_cos.iter().find(|(tu, _)| *tu == ca) {
                let c = Expr::func(FuncKind::Cos, vec![u.clone()]);
                return Some(Expr::add(vec![
                    Expr::mul(vec![Expr::int(2), Expr::pow(c, Expr::int(2))]),
                    Expr::int(-1),
                ]));
            }
            if let Some((_, u)) = two_sin.iter().find(|(tu, _)| *tu == ca) {
                let s = Expr::func(FuncKind::Sin, vec![u.clone()]);
                return Some(Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-2), Expr::pow(s, Expr::int(2))]),
                ]));
            }
        }
        None
    })
}

fn collect_compound_atoms(exprs: &[&Expr], vars: &[SymbolId]) -> Vec<Expr> {
    let mut atoms = Vec::new();
    for e in exprs {
        collect_atoms_rec(e, vars, &mut atoms);
    }
    atoms
}

fn collect_atoms_rec(e: &Expr, vars: &[SymbolId], out: &mut Vec<Expr>) {
    match e {
        Expr::Func(k, a) if is_circ(*k) && a.len() == 1 && !a[0].free_symbols().is_empty() => {
            if !out.contains(e) {
                out.push(e.clone());
            }
        }
        Expr::Symbol(s) if vars.contains(s) => {
            if !out.contains(e) {
                out.push(e.clone());
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_atoms_rec(x, vars, out));
        }
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
            collect_atoms_rec(b, vars, out);
            collect_atoms_rec(ex, vars, out);
        }
        _ => {}
    }
}

fn expr_size(e: &Expr) -> usize {
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) | Expr::System(xs) => {
            1 + xs.iter().map(expr_size).sum::<usize>()
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => 1 + expr_size(a) + expr_size(b),
        _ => 1,
    }
}

fn solve_2var_ms_alg(
    eq1: &Expr,
    eq2: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Vec<(Expr, Expr)>> {
    let d1 = clear_neg_pow_in(&clear_neg_pow_in(&diff_expr_from_eq(eq1)?, u)?, v)?;
    let d2 = clear_neg_pow_in(&clear_neg_pow_in(&diff_expr_from_eq(eq2)?, u)?, v)?;
    if let (Some(l1), Some(l2)) = (parse_lin_uv(&d1, u, v), parse_lin_uv(&d2, u, v)) {
        return solve_2x2_lin_ms(&l1, &l2);
    }
    for (lin, other) in [(&d1, &d2), (&d2, &d1)] {
        if let Some(pairs) = elim_lin_into_poly(lin, other, u, v) {
            return Some(pairs);
        }
    }
    None
}

fn solve_2x2_lin_ms(l1: &(Ms, Ms, Ms), l2: &(Ms, Ms, Ms)) -> Option<Vec<(Expr, Expr)>> {
    let ((a1, b1, c1), (a2, b2, c2)) = (l1, l2);
    let det = ms_sub(&ms_mul(a1, b2)?, &ms_mul(a2, b1)?)?;
    if det.is_empty() {
        let rhs_det = ms_sub(&ms_mul(c1, b2)?, &ms_mul(c2, b1)?)?;
        return (!rhs_det.is_empty()).then(Vec::new);
    }
    let u_val = ms_div(
        &ms_sub(&ms_mul(&ms_neg(c1), b2)?, &ms_mul(&ms_neg(c2), b1)?)?,
        &det,
    )?;
    let v_val = ms_div(
        &ms_sub(&ms_mul(a1, &ms_neg(c2))?, &ms_mul(a2, &ms_neg(c1))?)?,
        &det,
    )?;
    Some(vec![(
        canon(&ms_to_expr(&u_val)).ok()?,
        canon(&ms_to_expr(&v_val)).ok()?,
    )])
}

fn elim_lin_into_poly(
    lin: &Expr,
    other: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Vec<(Expr, Expr)>> {
    let (a, b, c) = parse_lin_uv(lin, u, v)?;
    if a.is_empty() {
        return None;
    }
    let u_of_v = canon(&Expr::mul(vec![
        neg_expr(Expr::add(vec![
            Expr::mul(vec![ms_to_expr(&b), Expr::Symbol(v.clone())]),
            ms_to_expr(&c),
        ])),
        Expr::pow(ms_to_expr(&a), Expr::int(-1)),
    ]))
    .ok()?;
    let sub = clear_neg_pow_in(&canon_expand(&sub_var(other, u, &u_of_v)).ok()?, v)?;
    let mut pairs = Vec::new();
    for vv in solve_ms_poly(&extract_var_ms_poly(&sub, v)?)? {
        pairs.push((canon(&sub_var(&u_of_v, v, &vv)).ok()?, vv));
    }
    Some(pairs)
}

fn parse_lin_uv(d: &Expr, u: &SymbolId, v: &SymbolId) -> Option<(Ms, Ms, Ms)> {
    let mut terms = Vec::new();
    flatten_add(d, &mut terms);
    let (mut a, mut b, mut c) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for t in terms {
        let (mc, core) = split_ms_coeff(&t)?;
        if core == Expr::int(1) {
            c = ms_add(&c, &mc)?;
        } else if core == Expr::Symbol(u.clone()) {
            a = ms_add(&a, &mc)?;
        } else if core == Expr::Symbol(v.clone()) {
            b = ms_add(&b, &mc)?;
        } else {
            return None;
        }
    }
    Some((a, b, c))
}

fn lift_atom_pairs(
    atom1: &Expr,
    atom2: &Expr,
    pairs: &[(Expr, Expr)],
    vars: &[SymbolId],
    input: &Expr,
) -> Option<SysOutcome> {
    let params = fresh_params(input, 2);
    let (pk, pm) = (&params[0], &params[1]);
    let mut tuples = Vec::new();
    for (v1, v2) in pairs {
        let (s1, s2) = (atom1.free_symbols(), atom2.free_symbols());
        if s1.len() == 1 && s2.len() == 1 && s1 != s2 {
            let (x, y) = (s1.iter().next()?, s2.iter().next()?);
            lift_disjoint_pair(atom1, v1, x, atom2, v2, y, pk, pm, &mut tuples)?;
        } else if s1.len() == 1 && s2.len() == 2 {
            let x = s1.iter().next()?;
            let y = vars.iter().find(|v| *v != x)?;
            lift_nested_pair(atom1, v1, x, atom2, v2, y, pk, pm, &mut tuples)?;
        } else if s2.len() == 1 && s1.len() == 2 {
            let y = s2.iter().next()?;
            let x = vars.iter().find(|v| *v != y)?;
            lift_nested_pair(atom2, v2, y, atom1, v1, x, pm, pk, &mut tuples)?;
        } else {
            return None;
        }
    }
    Some(SysOutcome::Tuples(tuples, "trig_sys_separable"))
}

#[allow(clippy::too_many_arguments)]
fn lift_disjoint_pair(
    a1: &Expr,
    v1: &Expr,
    x: &SymbolId,
    a2: &Expr,
    v2: &Expr,
    y: &SymbolId,
    pk: &SymbolId,
    pm: &SymbolId,
    out: &mut Vec<SysTuple>,
) -> Option<()> {
    let xs = solve_atom_eq(a1, v1, x, pk)?;
    let ys = solve_atom_eq(a2, v2, y, pm)?;
    for xe in &xs {
        for ye in &ys {
            let mut t = BTreeMap::new();
            t.insert(x.clone(), xe.clone());
            t.insert(y.clone(), ye.clone());
            out.push(t);
        }
    }
    Some(())
}

#[allow(clippy::too_many_arguments)]
fn lift_nested_pair(
    a1: &Expr,
    v1: &Expr,
    x: &SymbolId,
    a2: &Expr,
    v2: &Expr,
    y: &SymbolId,
    pk: &SymbolId,
    pm: &SymbolId,
    out: &mut Vec<SysTuple>,
) -> Option<()> {
    for xe in solve_atom_eq(a1, v1, x, pk)? {
        let a2_sub = sub_var(a2, x, &xe);
        for ye in solve_atom_eq(&a2_sub, v2, y, pm)? {
            let mut t = BTreeMap::new();
            t.insert(x.clone(), xe.clone());
            t.insert(y.clone(), ye);
            out.push(t);
        }
    }
    Some(())
}

pub(super) fn solve_atom_eq(
    atom: &Expr,
    val: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Expr>> {
    if *atom == Expr::Symbol(var.clone()) {
        return Some(vec![val.clone()]);
    }
    if let Some(fams) = solve_periodic_eq(&Expr::rel(RelOp::Eq, atom.clone(), val.clone()), var) {
        return Some(fams.iter().map(|f| family_expr(f, param)).collect());
    }
    super::bounded::solve_linear_in_var(&diff_expr(atom, val), var).map(|x| vec![x])
}
