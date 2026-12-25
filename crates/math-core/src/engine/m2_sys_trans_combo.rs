//! Single-linear-combination row reduction and 2-atom exponential change of variables
//! for 2x2 transcendental systems (e.g. `sk_7_145`, `sk_7_149`, `sk_7_154`, `sk_7_280`).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, Completeness, Confidence, Constraint, Expr, Opts, RelOp, SubProof, SubProofRole,
    SymbolId,
};
use crate::canon::canon;
use crate::num::{Int, Rat};

use super::exp_subst_common::{const_base_primes, vec_ratio};
use super::kernels::KernelOutcome;
use super::m2_sys_nonlinear_ext2::Tuple;
use super::m2_sys_trans::{build_outcome, extract_tuples, trans_row_holds};
use super::poly_extract::rat_expr;

/// If a transcendental row depends only on a single linear form `a*x + b*y` (up to scalar
/// multiples), solves it in 1 variable `w_s` and returns `prod_j (L(x, y) - r_j) = 0`.
pub(super) fn reduce_single_combo_row(
    row: &Expr,
    vars: &[SymbolId; 2],
    _guards: &mut Vec<Constraint>,
) -> Option<Expr> {
    let combo = detect_single_linear_combo(row, vars)?;
    let w = SymbolId::new("w_s");
    if vars.contains(&w) {
        return None;
    }
    let in_w = replace_linear_combo(row, vars, &combo, &w)?;
    if in_w.free_symbols().iter().any(|s| s != &w) {
        return None;
    }
    let sol = crate::solve(&in_w, &Opts::new().with_target_var(w.clone())).ok()?;
    if sol.confidence != Confidence::Proved {
        return None;
    }
    let Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    } = sol.answer
    else {
        return None;
    };
    if roots.is_empty() || roots.len() > 3 {
        return None;
    }
    let l_expr = Expr::add(vec![
        Expr::mul(vec![rat_expr(&combo.0), Expr::Symbol(vars[0].clone())]),
        Expr::mul(vec![rat_expr(&combo.1), Expr::Symbol(vars[1].clone())]),
    ]);
    let mut facs: Vec<Expr> = roots
        .into_iter()
        .map(|rt| {
            Expr::add(vec![
                l_expr.clone(),
                Expr::mul(vec![Expr::int(-1), rt.expr]),
            ])
        })
        .collect();
    let lhs = if facs.len() == 1 {
        facs.remove(0)
    } else {
        Expr::mul(facs)
    };
    canon(&Expr::rel(RelOp::Eq, lhs, Expr::int(0))).ok()
}

fn detect_single_linear_combo(row: &Expr, vars: &[SymbolId; 2]) -> Option<(Rat, Rat)> {
    let mut exps = Vec::new();
    collect_exp_exponents(row, vars, &mut exps);
    if exps.is_empty() {
        return None;
    }
    let mut base: Option<(Rat, Rat)> = None;
    for e in exps {
        let (a, b, _) = super::m2_sys_nonlinear_atoms_rw::affine_coeffs(&e, vars)?;
        if a.is_zero() || b.is_zero() {
            return None;
        }
        let norm = (Rat::one(), b.checked_div(&a).ok()?);
        match &base {
            None => base = Some(norm),
            Some(prev) if *prev != norm => return None,
            _ => {}
        }
    }
    base
}

fn collect_exp_exponents(e: &Expr, vars: &[SymbolId; 2], out: &mut Vec<Expr>) {
    if let Expr::Pow(_, exp) = e
        && exp.free_symbols().iter().any(|s| vars.contains(s))
    {
        out.push(exp.as_ref().clone());
        return;
    }
    let _ = e.any_child(|c| {
        collect_exp_exponents(c, vars, out);
        false
    });
}

fn replace_linear_combo(
    e: &Expr,
    vars: &[SymbolId; 2],
    combo: &(Rat, Rat),
    w: &SymbolId,
) -> Option<Expr> {
    if let Some((a, b, c)) = super::m2_sys_nonlinear_atoms_rw::affine_coeffs(e, vars)
        && (!a.is_zero() || !b.is_zero())
    {
        if b != a.checked_mul(&combo.1).ok()? {
            return None;
        }
        let aw = if a.is_one() {
            Expr::Symbol(w.clone())
        } else {
            Expr::mul(vec![rat_expr(&a), Expr::Symbol(w.clone())])
        };
        return Some(if c.is_zero() {
            aw
        } else {
            Expr::add(vec![aw, rat_expr(&c)])
        });
    }
    match e {
        Expr::Symbol(s) if vars.contains(s) => None,
        Expr::Add(xs) => xs
            .iter()
            .map(|x| replace_linear_combo(x, vars, combo, w))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| replace_linear_combo(x, vars, combo, w))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, exp) => Some(Expr::pow(
            replace_linear_combo(b, vars, combo, w)?,
            replace_linear_combo(exp, vars, combo, w)?,
        )),
        Expr::Func(k, xs) => xs
            .iter()
            .map(|x| replace_linear_combo(x, vars, combo, w))
            .collect::<Option<Vec<_>>>()
            .map(|a| Expr::func(*k, a)),
        Expr::Rel(op, l, r) => Some(Expr::rel(
            *op,
            replace_linear_combo(l, vars, combo, w)?,
            replace_linear_combo(r, vars, combo, w)?,
        )),
        other => Some(other.clone()),
    }
}

/// Solves a 2x2 system via bijective 2-atom exponential map `u = b1^(s1*x), v = b2^(s2*y)`.
pub(super) fn solve_exp_atoms(
    rows: &[Expr],
    vars: &[SymbolId; 2],
    u: &SymbolId,
    v: &SymbolId,
) -> Option<KernelOutcome> {
    let (b1, s1, b2, s2) = detect_exp_atoms(rows, vars)?;
    let uv_rows: Vec<Expr> = rows
        .iter()
        .map(|r| {
            rewrite_exp_atoms(r, vars, (&b1, &s1), (&b2, &s2), u, v).and_then(|e| canon(&e).ok())
        })
        .collect::<Option<Vec<_>>>()?;
    let uv_sys = Expr::system(uv_rows);
    if uv_sys.free_symbols().iter().any(|s| s != u && s != v) {
        return None;
    }
    let sub_sol = crate::solve(&uv_sys, &Opts::new()).ok()?;
    if sub_sol.confidence != Confidence::Proved {
        return None;
    }
    let uv_tuples = extract_tuples(&sub_sol.answer, &[u.clone(), v.clone()])?;
    let mut kept = BTreeSet::new();
    for t in uv_tuples {
        let uval = crate::verify::constant_expr_surd(t.get(u)?)?;
        let vval = crate::verify::constant_expr_surd(t.get(v)?)?;
        if !uval.b().is_zero() || !vval.b().is_zero() {
            continue;
        }
        let (ur, vr) = (uval.a(), vval.a());
        if !ur.is_positive() || !vr.is_positive() {
            continue;
        }
        let xr = rat_log(ur, &b1)?.checked_div(&s1).ok()?;
        let yr = rat_log(vr, &b2)?.checked_div(&s2).ok()?;
        let mut xy = Tuple::new();
        xy.insert(vars[0].clone(), rat_expr(&xr));
        xy.insert(vars[1].clone(), rat_expr(&yr));
        if rows.iter().all(|r| trans_row_holds(r, &xy)) {
            kept.insert(xy);
        }
    }
    let uv_prob = sub_sol.problem.clone();
    let subproof = SubProof {
        role: SubProofRole::SystemEliminated,
        problem: sub_sol.problem,
        method: sub_sol.method,
        target_vars: sub_sol.target_vars,
        domain: sub_sol.domain,
        steps: sub_sol.steps,
        answer: sub_sol.answer,
        confidence: sub_sol.confidence,
    };
    Some(build_outcome(
        uv_prob,
        u,
        subproof,
        Vec::new(),
        vars,
        kept.into_iter().collect(),
    ))
}

fn detect_exp_atoms(rows: &[Expr], vars: &[SymbolId; 2]) -> Option<(Rat, Rat, Rat, Rat)> {
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for r in rows {
        collect_var_exps(r, vars, &mut xs, &mut ys)?;
    }
    let (b1, s1) = common_atom(&xs)?;
    let (b2, s2) = common_atom(&ys)?;
    Some((b1, s1, b2, s2))
}

fn collect_var_exps(
    e: &Expr,
    vars: &[SymbolId; 2],
    xs: &mut Vec<(Rat, Rat)>,
    ys: &mut Vec<(Rat, Rat)>,
) -> Option<()> {
    if let Expr::Pow(b, exp) = e
        && exp.free_symbols().iter().any(|s| vars.contains(s))
    {
        let br = super::exp_subst_common::eval_const_rat(b)?;
        if !br.is_positive() || br.is_one() {
            return None;
        }
        let (a, bb, _) = super::m2_sys_nonlinear_atoms_rw::affine_coeffs(exp, vars)?;
        if !a.is_zero() && bb.is_zero() {
            xs.push((br, a));
            return Some(());
        }
        if a.is_zero() && !bb.is_zero() {
            ys.push((br, bb));
            return Some(());
        }
        return None;
    }
    match e {
        Expr::Symbol(s) if vars.contains(s) => None,
        Expr::Add(v) | Expr::Mul(v) => v.iter().try_for_each(|c| collect_var_exps(c, vars, xs, ys)),
        Expr::Pow(b, exp) => {
            collect_var_exps(b, vars, xs, ys)?;
            collect_var_exps(exp, vars, xs, ys)
        }
        Expr::Rel(_, l, r) => {
            collect_var_exps(l, vars, xs, ys)?;
            collect_var_exps(r, vars, xs, ys)
        }
        Expr::Int(_) | Expr::Rat(_) => Some(()),
        _ => None,
    }
}

fn common_atom(items: &[(Rat, Rat)]) -> Option<(Rat, Rat)> {
    let base = items.first()?.0.clone();
    let bpv = const_base_primes(&rat_expr(&base))?;
    let mut effs = Vec::new();
    for (b, s) in items {
        let pv = const_base_primes(&rat_expr(b))?;
        let r = vec_ratio(&pv, &bpv)?;
        let v = s.checked_mul(&r).ok()?;
        effs.push(if v.is_negative() { v.neg_val() } else { v });
    }
    let step = rat_gcd(&effs)?;
    (!step.is_zero()).then_some((base, step))
}

fn rewrite_exp_atoms(
    e: &Expr,
    vars: &[SymbolId; 2],
    x_atom: (&Rat, &Rat),
    y_atom: (&Rat, &Rat),
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    if let Expr::Pow(b, exp) = e
        && exp.free_symbols().iter().any(|s| vars.contains(s))
    {
        let br = super::exp_subst_common::eval_const_rat(b)?;
        let (a, bb, c) = super::m2_sys_nonlinear_atoms_rw::affine_coeffs(exp, vars)?;
        let (atom_b, atom_s, coeff, sym) = if !a.is_zero() && bb.is_zero() {
            (x_atom.0, x_atom.1, a, u)
        } else if a.is_zero() && !bb.is_zero() {
            (y_atom.0, y_atom.1, bb, v)
        } else {
            return None;
        };
        let ratio = vec_ratio(
            &const_base_primes(&rat_expr(&br))?,
            &const_base_primes(&rat_expr(atom_b))?,
        )?;
        let m = coeff.checked_mul(&ratio).ok()?.checked_div(atom_s).ok()?;
        let mi = m.is_integer().then(|| m.numer().to_i64()).flatten()?;
        if !(-4..=4).contains(&mi) || mi == 0 {
            return None;
        }
        let u_pow = if mi == 1 {
            Expr::Symbol(sym.clone())
        } else {
            Expr::pow(Expr::Symbol(sym.clone()), Expr::int(mi))
        };
        if c.is_zero() {
            return Some(u_pow);
        }
        let ci = i32::try_from(c.is_integer().then(|| c.numer().to_i64()).flatten()?).ok()?;
        return Some(Expr::mul(vec![rat_expr(&br.checked_pow(ci).ok()?), u_pow]));
    }
    match e {
        Expr::Symbol(s) if vars.contains(s) => None,
        Expr::Add(xs) => xs
            .iter()
            .map(|c| rewrite_exp_atoms(c, vars, x_atom, y_atom, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|c| rewrite_exp_atoms(c, vars, x_atom, y_atom, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, exp) => Some(Expr::pow(
            rewrite_exp_atoms(b, vars, x_atom, y_atom, u, v)?,
            rewrite_exp_atoms(exp, vars, x_atom, y_atom, u, v)?,
        )),
        Expr::Rel(op, l, r) => Some(Expr::rel(
            *op,
            rewrite_exp_atoms(l, vars, x_atom, y_atom, u, v)?,
            rewrite_exp_atoms(r, vars, x_atom, y_atom, u, v)?,
        )),
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        _ => None,
    }
}

fn rat_log(val: &Rat, base: &Rat) -> Option<Rat> {
    if val.is_one() {
        return Some(Rat::zero());
    }
    vec_ratio(
        &const_base_primes(&rat_expr(val))?,
        &const_base_primes(&rat_expr(base))?,
    )
}

fn rat_gcd(vals: &[Rat]) -> Option<Rat> {
    let mut num_g: i64 = 0;
    let mut den_l: i64 = 1;
    for v in vals {
        let n = v.numer().to_i64()?.abs();
        let d = v.denom().to_i64()?;
        num_g = gcd_i64(num_g, n);
        let g = gcd_i64(den_l, d);
        den_l = (den_l / g).checked_mul(d)?;
    }
    (num_g > 0 && den_l > 0)
        .then(|| Rat::new(Int::from_i64(num_g), Int::from_i64(den_l)).ok())
        .flatten()
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}
