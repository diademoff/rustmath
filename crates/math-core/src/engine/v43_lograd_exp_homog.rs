//! Homogeneous two-atom exponential (`F(U, V) op 0` -> `w = U / V`) and
//! 4-term grouping factorization (`T1 + T2 + T3 + T4 -> (A + B)*(A + C) / A`)
//! helpers for `v43_lograd_exp`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::super::poly_extract::rat_expr;
use super::dom::{CritPt, RawSet, build_cells_from_crits};
use super::exp::{canonical_exp_base, extract_const_base_pow};
use super::log::collect_endpoints;
use super::norm::{exact_const_log_ratio, expr_same, presimplify};
use super::poly::{diff_expr, flatten_add, flatten_mul, mul_expr, sum_expr};
use super::solve_sub;

/// Attempts homogeneous two-atom exponential reduction or 4-term grouping.
pub(super) fn try_solve_exp_homog(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    if let Some(set) = try_two_atom_homog(raw_input, op, left, right, var, depth) {
        return Some(set);
    }
    try_four_term_grouping(raw_input, op, left, right, var, depth)
}

/// Rewrites homogeneous combinations of two positive exponential atoms `U = B1^f`, `V = B2^g`
/// (including inside `sqrt(...)` and quotients!) into a 1-var relation in `w = U / V > 0`.
fn try_two_atom_homog(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let pairs = collect_two_exp_candidates(left, right, var);
    let w_sym = SymbolId::new("__v43_w_exp");
    for ((b1, e1), (b2, e2)) in pairs {
        let (Some((lw, dl)), Some((rw, dr))) = (
            rewrite_homog_expr(left, &b1, &e1, &b2, &e2, var, &w_sym),
            rewrite_homog_expr(right, &b1, &e1, &b2, &e2, var, &w_sym),
        ) else {
            continue;
        };
        if dl != dr || lw.free_symbols().contains(var) || rw.free_symbols().contains(var) {
            continue;
        }
        let (lw, rw) = (presimplify(&lw, &w_sym), presimplify(&rw, &w_sym));
        let w_rel = Expr::rel(op, lw.clone(), rw.clone());
        let Some((w_set, _, _)) = solve_sub(&w_rel, op, &lw, &rw, &w_sym, depth + 1) else {
            continue;
        };
        let u_expr = Expr::pow(b1, e1);
        let v_expr = Expr::pow(b2, e2);
        let mut x_crits = Vec::new();
        for pt in collect_endpoints(&w_set) {
            if pt.approx <= 1e-12 {
                continue;
            }
            let rhs = Expr::mul(vec![pt.expr.clone(), v_expr.clone()]);
            if let Some((sub, _, _)) =
                solve_sub(raw_input, RelOp::Eq, &u_expr, &rhs, var, depth + 1)
            {
                x_crits.extend(collect_endpoints(&sub));
            }
        }
        if let Some(set) = build_cells_from_crits(raw_input, op, left, right, var, x_crits) {
            return Some(set);
        }
    }
    None
}

type AtomPair = ((Expr, Expr), (Expr, Expr));

fn collect_two_exp_candidates(left: &Expr, right: &Expr, var: &SymbolId) -> Vec<AtomPair> {
    let mut raw = Vec::new();
    walk_exp_atoms(left, var, &mut raw);
    walk_exp_atoms(right, var, &mut raw);
    let mut out = Vec::new();
    if raw.len() == 2 {
        out.push((raw[0].clone(), raw[1].clone()));
    }
    let mut bases = Vec::new();
    let mut common_e: Option<Expr> = None;
    for (b, e) in &raw {
        if let Some(r) = as_rat(b) {
            for part in [r.numer().to_i64(), r.denom().to_i64()]
                .into_iter()
                .flatten()
            {
                if (2..=100).contains(&part) {
                    for pf in prime_factors(part) {
                        let pe = Expr::int(pf);
                        if !bases.contains(&pe) {
                            bases.push(pe);
                        }
                    }
                }
            }
            if common_e.is_none() {
                common_e = Some(e.clone());
            }
        }
    }
    if bases.len() == 2
        && let Some(ce) = common_e
    {
        let (p0, p1) = (bases[0].clone(), bases[1].clone());
        let p0_sq = Expr::pow(p0.clone(), Expr::int(2));
        let p1_sq = Expr::pow(p1.clone(), Expr::int(2));
        out.push(((p0.clone(), ce.clone()), (p1.clone(), ce.clone())));
        out.push(((p0_sq, ce.clone()), (p1.clone(), ce.clone())));
        out.push(((p0, ce.clone()), (p1_sq, ce)));
    }
    out
}

fn walk_exp_atoms(expr: &Expr, var: &SymbolId, out: &mut Vec<(Expr, Expr)>) {
    if let Some((b, e)) = extract_const_base_pow(expr, var)
        && let Some((pb, _)) = canonical_exp_base(&b)
    {
        let mut add_terms = Vec::new();
        flatten_add(&e, &mut add_terms);
        for t in add_terms {
            if !t.free_symbols().contains(var) {
                continue;
            }
            let atom_e = strip_rat_coeff(t, var);
            if !out
                .iter()
                .any(|(ob, oe)| expr_same(ob, &pb, var) && expr_same(oe, &atom_e, var))
            {
                out.push((pb.clone(), atom_e));
            }
        }
        return;
    }
    let _ = expr.any_child(|c| {
        walk_exp_atoms(c, var, out);
        false
    });
}

fn strip_rat_coeff(term: &Expr, var: &SymbolId) -> Expr {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let vs: Vec<Expr> = fs
        .into_iter()
        .filter(|f| f.free_symbols().contains(var))
        .cloned()
        .collect();
    mul_expr(vs)
}

fn prime_factors(mut n: i64) -> Vec<i64> {
    let mut out = Vec::new();
    let mut d = 2i64;
    while d * d <= n {
        if n % d == 0 {
            out.push(d);
            while n % d == 0 {
                n /= d;
            }
        }
        d += 1;
    }
    if n > 1 {
        out.push(n);
    }
    out
}

/// Rewrites `expr` as `(expr_in_w, total_degree_in_U_and_V)` where `U = w*V`.
fn rewrite_homog_expr(
    expr: &Expr,
    b1: &Expr,
    e1: &Expr,
    b2: &Expr,
    e2: &Expr,
    var: &SymbolId,
    w_sym: &SymbolId,
) -> Option<(Expr, Rat)> {
    if !expr.free_symbols().contains(var) {
        return Some((expr.clone(), Rat::zero()));
    }
    if let Some((b, e)) = extract_const_base_pow(expr, var) {
        return rewrite_homog_pow(&b, &e, b1, e1, b2, e2, var, w_sym);
    }
    match expr {
        Expr::Add(xs) => rewrite_homog_add(xs, b1, e1, b2, e2, var, w_sym),
        Expr::Mul(xs) => rewrite_homog_mul(xs, b1, e1, b2, e2, var, w_sym),
        Expr::Pow(b, e) if !e.free_symbols().contains(var) => {
            let r = as_rat(e)?;
            let (wb, db) = rewrite_homog_expr(b, b1, e1, b2, e2, var, w_sym)?;
            Some((Expr::pow(wb, e.as_ref().clone()), db.checked_mul(&r).ok()?))
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let (wa, da) = rewrite_homog_expr(&a[0], b1, e1, b2, e2, var, w_sym)?;
            let half = Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2)).ok()?;
            Some((
                Expr::func(FuncKind::Sqrt, vec![wa]),
                da.checked_mul(&half).ok()?,
            ))
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn rewrite_homog_add(
    xs: &[Expr],
    b1: &Expr,
    e1: &Expr,
    b2: &Expr,
    e2: &Expr,
    var: &SymbolId,
    w_sym: &SymbolId,
) -> Option<(Expr, Rat)> {
    let mut items = Vec::with_capacity(xs.len());
    let mut deg: Option<Rat> = None;
    for x in xs {
        let (wx, dx) = rewrite_homog_expr(x, b1, e1, b2, e2, var, w_sym)?;
        match &deg {
            None => deg = Some(dx),
            Some(prev) if *prev == dx => {}
            Some(_) => return None,
        }
        items.push(wx);
    }
    Some((Expr::add(items), deg?))
}

#[allow(clippy::too_many_arguments)]
fn rewrite_homog_mul(
    xs: &[Expr],
    b1: &Expr,
    e1: &Expr,
    b2: &Expr,
    e2: &Expr,
    var: &SymbolId,
    w_sym: &SymbolId,
) -> Option<(Expr, Rat)> {
    let mut items = Vec::with_capacity(xs.len());
    let mut deg = Rat::zero();
    for x in xs {
        let (wx, dx) = rewrite_homog_expr(x, b1, e1, b2, e2, var, w_sym)?;
        deg = deg.checked_add(&dx).ok()?;
        items.push(wx);
    }
    Some((Expr::mul(items), deg))
}

#[allow(clippy::too_many_arguments)]
fn rewrite_homog_pow(
    b: &Expr,
    e: &Expr,
    b1: &Expr,
    e1: &Expr,
    b2: &Expr,
    e2: &Expr,
    var: &SymbolId,
    w_sym: &SymbolId,
) -> Option<(Expr, Rat)> {
    let same_base = exact_const_log_ratio(b1, b2).is_some_and(|r| r.is_one());
    let (p, q) = if same_base {
        let k = exact_const_log_ratio(b, b1)?;
        (k.clone(), k)
    } else {
        decompose_base_two(b, b1, b2)?
    };
    let (deg_u, deg_v, const_exps) = split_homog_exp_terms(e, &p, &q, same_base, e1, e2, var)?;
    let total = deg_u.checked_add(&deg_v).ok()?;
    let c_fac = if const_exps.is_empty() {
        Expr::int(1)
    } else {
        Expr::pow(b.clone(), sum_expr(const_exps))
    };
    let w_part = if deg_u.is_zero() {
        Expr::int(1)
    } else if deg_u.is_one() {
        Expr::Symbol(w_sym.clone())
    } else {
        Expr::pow(Expr::Symbol(w_sym.clone()), rat_expr(&deg_u))
    };
    Some((canon(&Expr::mul(vec![c_fac, w_part])).ok()?, total))
}

fn split_homog_exp_terms(
    e: &Expr,
    p: &Rat,
    q: &Rat,
    same_base: bool,
    e1: &Expr,
    e2: &Expr,
    var: &SymbolId,
) -> Option<(Rat, Rat, Vec<Expr>)> {
    let mut terms = Vec::new();
    flatten_add(e, &mut terms);
    let (mut deg_u, mut deg_v) = (Rat::zero(), Rat::zero());
    let mut const_exps = Vec::new();
    for t in terms {
        if !t.free_symbols().contains(var) {
            const_exps.push(t.clone());
            continue;
        }
        if !p.is_zero()
            && let Some(k1) = rat_ratio(t, e1, var)
        {
            deg_u = deg_u.checked_add(&k1.checked_mul(p).ok()?).ok()?;
            if !same_base && !q.is_zero() && expr_same(e1, e2, var) {
                deg_v = deg_v.checked_add(&k1.checked_mul(q).ok()?).ok()?;
            }
        } else if !q.is_zero()
            && let Some(k2) = rat_ratio(t, e2, var)
        {
            deg_v = deg_v.checked_add(&k2.checked_mul(q).ok()?).ok()?;
        } else {
            return None;
        }
    }
    Some((deg_u, deg_v, const_exps))
}

fn decompose_base_two(b: &Expr, b1: &Expr, b2: &Expr) -> Option<(Rat, Rat)> {
    if let Some(p) = exact_const_log_ratio(b, b1) {
        return Some((p, Rat::zero()));
    }
    if let Some(q) = exact_const_log_ratio(b, b2) {
        return Some((Rat::zero(), q));
    }
    // Check `b == b1^p * b2^q` for small integers `p, q in -2..=2` (e.g. `6 = 2*3`, `5/4 = 5*4^-1`).
    let rb = as_rat(b)?;
    let (r1, r2) = (as_rat(b1)?, as_rat(b2)?);
    for p in -2i64..=2 {
        for q in -2i64..=2 {
            if p == 0 && q == 0 {
                continue;
            }
            let v1 = rat_pow_i64(&r1, p)?;
            let v2 = rat_pow_i64(&r2, q)?;
            if v1.checked_mul(&v2).ok()? == rb {
                return Some((Rat::from_i64(p), Rat::from_i64(q)));
            }
        }
    }
    None
}

fn rat_pow_i64(r: &Rat, e: i64) -> Option<Rat> {
    let exp = i32::try_from(e).ok()?;
    r.checked_pow(exp).ok()
}

fn rat_ratio(a: &Expr, b: &Expr, var: &SymbolId) -> Option<Rat> {
    super::poly::exact_rat_ratio(a, b, var)
}

/// Factors 4-term sums `T0 + T1 + T2 + T3 op 0` whenever `Ti * Tl == Tj * Tk`,
/// reducing to `(Ti + Tj) * (Ti + Tk) / Ti op 0`.
fn try_four_term_grouping(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let diff = diff_expr(left, right);
    let mut terms = Vec::new();
    flatten_add(&diff, &mut terms);
    if terms.len() != 4 {
        return None;
    }
    let pairings = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)];
    for (i, j, k, l) in pairings {
        let p1 = Expr::mul(vec![terms[i].clone(), terms[l].clone()]);
        let p2 = Expr::mul(vec![terms[j].clone(), terms[k].clone()]);
        if !prod_equal_probe(&p1, &p2, var) {
            continue;
        }
        let f1 = presimplify(&Expr::add(vec![terms[i].clone(), terms[j].clone()]), var);
        let f2 = presimplify(&Expr::add(vec![terms[i].clone(), terms[k].clone()]), var);
        let mut crits: Vec<CritPt> = Vec::new();
        for f in [&f1, &f2] {
            let (sub, _, _) = solve_sub(raw_input, RelOp::Eq, f, &Expr::int(0), var, depth + 1)?;
            crits.extend(collect_endpoints(&sub));
        }
        if let Some(set) = build_cells_from_crits(raw_input, op, left, right, var, crits) {
            return Some(set);
        }
    }
    None
}

fn prod_equal_probe(a: &Expr, b: &Expr, var: &SymbolId) -> bool {
    let mut hits = 0usize;
    for x in [-1.17_f64, -0.37, 0.23, 0.73, 1.31] {
        let (Some(va), Some(vb)) = (
            super::dom::eval_at_f64(a, var, x),
            super::dom::eval_at_f64(b, var, x),
        ) else {
            continue;
        };
        if (va - vb).abs() > 1e-9 * (1.0 + va.abs() + vb.abs()) {
            return false;
        }
        hits += 1;
    }
    hits >= 2
}
