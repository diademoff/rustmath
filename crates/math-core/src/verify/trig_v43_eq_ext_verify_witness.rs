//! Independent TCB verification for witness-certified trigonometric polynomial
//! factorizations, irreducible multi-surd quadratics, and sum-to-product routes.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, PeriodicFamily, Step, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use crate::verify::obligations::VerificationContext;
use crate::verify::{exact_eval, trig_equiv};

use super::common::{
    PiFamily, diff_expr, flatten_mul, general_families_match, intersect_pi, norm_pi_family,
    one_surd, pi_families_match, tcb_const_surd, tcb_expand_sum, tcb_linear_pi_arg,
    tcb_pi_multiple, z_surd, zero_extremum,
};
use super::{
    Ms, ms_add, ms_mul, ms_rat, ms_to_quad, shift_tcb_branch, tcb_ms_from_expr, tcb_solve_trig_val,
};

/// Proves `NoSolution` when `step.args[0]` is a verified witness with 0 real branches.
pub(super) fn verify_witness_no_sol(
    ctx: &VerificationContext<'_>,
    step: &Step,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> bool {
    extract_witness_branches(ctx, step, left, right, var).is_some_and(|b| b.is_empty())
}

/// Proves `PeriodicSet` soundness and completeness via a verified witness in `step.args[0]`.
pub(super) fn verify_witness_periodic(
    ctx: &VerificationContext<'_>,
    step: &Step,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    claimed: &[PeriodicFamily],
) -> bool {
    let Some(expected) = extract_witness_branches(ctx, step, left, right, var) else {
        return false;
    };
    !expected.is_empty() && general_families_match(&expected, claimed)
}

fn extract_witness_branches(
    ctx: &VerificationContext<'_>,
    step: &Step,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<(Expr, Rat)>> {
    let witness = step.args.first()?;
    let orig = diff_expr(left, right);
    if !witness_equivalent(&orig, witness, var) {
        return None;
    }
    let mut factors = Vec::new();
    flatten_mul(witness, &mut factors);
    let mut poles = Vec::new();
    collect_orig_poles(ctx.original_problem, &mut poles);
    let mut core_factors = Vec::new();
    for f in factors {
        if f.free_symbols().is_empty() {
            if tcb_ms_from_expr(&f, 0)?.is_empty() {
                return None;
            }
        } else if let Some((pk, pu)) = parse_neg_pole(&f) {
            poles.push((pk, pu));
        } else {
            core_factors.push(f);
        }
    }
    if core_factors.is_empty() {
        return Some(Vec::new());
    }
    let pole_fams = compile_pole_families(&poles, var)?;
    let mut branches = Vec::new();
    for f in core_factors {
        let base = strip_pos_int_pow(&f)?;
        if is_irreducible_ms_quad(base, var) {
            continue;
        }
        let (fk, tk, tb, r) = parse_linear_trig_factor(base, var)?;
        for (ub, up_pi) in tcb_solve_trig_val(fk, &r)? {
            let (xb, xp_pi) = shift_tcb_branch(&ub, &up_pi, &tk, &tb)?;
            if !branch_hits_pole(&xb, &xp_pi, fk, &r, &tk, &tb, &pole_fams, &poles, var)? {
                branches.push((xb, xp_pi));
            }
        }
    }
    Some(branches)
}

fn witness_equivalent(orig: &Expr, witness: &Expr, var: &SymbolId) -> bool {
    if trig_equiv::equivalent(orig, witness) {
        return true;
    }
    if let Some(terms) = tcb_expand_sum(witness, 0)
        && trig_equiv::equivalent(orig, &Expr::add(terms))
    {
        return true;
    }
    tcb_sq_diff_equiv(orig, witness, var)
}

fn parse_sq_term(e: &Expr, var: &SymbolId) -> Option<(QuadSurd, FuncKind, Rat, Rat)> {
    let mut fs = Vec::new();
    flatten_mul(e, &mut fs);
    let (mut c, mut found) = (one_surd(), None);
    for f in fs {
        if let Some(v) = tcb_const_surd(&f) {
            c = c.checked_mul(&v).ok()?;
        } else if found.is_none()
            && let Expr::Pow(b, ex) = f
            && exact_eval::constant_rational(&ex) == Some(Rat::from_i64(2))
            && let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = b.as_ref()
            && a.len() == 1
        {
            let (sl, sh) = tcb_linear_pi_arg(&a[0], var)?;
            found = Some((*k, sl, sh));
        } else {
            return None;
        }
    }
    let (k, sl, sh) = found?;
    Some((c, k, sl, sh))
}

/// Direct TCB check for `c * (k1(u)^2 - k2(v)^2) == +-c * kind(u+v) * kind(u-v)`.
fn tcb_sq_diff_equiv(orig: &Expr, witness: &Expr, var: &SymbolId) -> bool {
    let Some(terms) = tcb_expand_sum(orig, 0) else {
        return false;
    };
    let [t1, t2] = terms.as_slice() else {
        return false;
    };
    let (Some((c1, k1, ka, ba)), Some((c2, k2, kb, bb))) =
        (parse_sq_term(t1, var), parse_sq_term(t2, var))
    else {
        return false;
    };
    if !c1.checked_add(&c2).ok().is_some_and(|s| s.is_zero()) {
        return false;
    }
    let kind = if k1 != k2 {
        FuncKind::Cos
    } else {
        FuncKind::Sin
    };
    let exp_scale = if k2 == FuncKind::Cos {
        let Ok(neg) = z_surd().checked_sub(&c1) else {
            return false;
        };
        neg
    } else {
        c1
    };
    let mut wfs = Vec::new();
    flatten_mul(witness, &mut wfs);
    let (mut wc, mut calls) = (one_surd(), Vec::new());
    for f in wfs {
        if let Some(v) = tcb_const_surd(&f) {
            let Ok(next) = wc.checked_mul(&v) else {
                return false;
            };
            wc = next;
        } else if let Expr::Func(fk, a) = f
            && fk == kind
            && a.len() == 1
            && let Some(lin) = tcb_linear_pi_arg(&a[0], var)
        {
            calls.push(lin);
        } else {
            return false;
        }
    }
    if calls.len() != 2 || wc != exp_scale {
        return false;
    }
    let (Ok(s1), Ok(b1), Ok(s2), Ok(b2)) = (
        ka.checked_add(&kb),
        ba.checked_add(&bb),
        ka.checked_sub(&kb),
        ba.checked_sub(&bb),
    ) else {
        return false;
    };
    calls.as_slice() == [(s1.clone(), b1.clone()), (s2.clone(), b2.clone())]
        || calls.as_slice() == [(s2, b2), (s1, b1)]
}

fn collect_orig_poles(expr: &Expr, out: &mut Vec<(FuncKind, Expr)>) {
    match expr {
        Expr::Func(FuncKind::Tan | FuncKind::Sec, a) if a.len() == 1 => {
            out.push((FuncKind::Cos, a[0].clone()));
            collect_orig_poles(&a[0], out);
        }
        Expr::Func(FuncKind::Cot | FuncKind::Csc, a) if a.len() == 1 => {
            out.push((FuncKind::Sin, a[0].clone()));
            collect_orig_poles(&a[0], out);
        }
        Expr::Pow(b, e) => {
            if let Some((k, u)) = parse_neg_pole(expr) {
                out.push((k, u));
            }
            collect_orig_poles(b, out);
            collect_orig_poles(e, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_orig_poles(x, out));
        }
        Expr::Rel(_, l, r) => {
            collect_orig_poles(l, out);
            collect_orig_poles(r, out);
        }
        _ => {}
    }
}

fn parse_neg_pole(expr: &Expr) -> Option<(FuncKind, Expr)> {
    let Expr::Pow(b, e) = expr else {
        return None;
    };
    let n = exact_eval::constant_rational(e)?;
    if !n.is_integer() || !n.is_negative() {
        return None;
    }
    let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), a) = b.as_ref() else {
        return None;
    };
    (a.len() == 1).then(|| (*k, a[0].clone()))
}

fn compile_pole_families(
    poles: &[(FuncKind, Expr)],
    var: &SymbolId,
) -> Option<Vec<(FuncKind, PiFamily)>> {
    let mut out = Vec::new();
    for (k, u) in poles {
        let zero_k = if *k == FuncKind::Tan {
            FuncKind::Sin
        } else {
            *k
        };
        for pf in zero_extremum(zero_k, u, var)? {
            out.push((*k, pf));
        }
    }
    Some(out)
}

#[allow(clippy::too_many_arguments)]
fn branch_hits_pole(
    xb: &Expr,
    xp_pi: &Rat,
    fk: FuncKind,
    r: &QuadSurd,
    tk: &Rat,
    tb: &Rat,
    pole_fams: &[(FuncKind, PiFamily)],
    poles: &[(FuncKind, Expr)],
    var: &SymbolId,
) -> Option<bool> {
    if pole_fams.is_empty() {
        return Some(false);
    }
    if let Some(br) = tcb_pi_multiple(xb) {
        let fam = norm_pi_family(&br, xp_pi)?;
        for (_, pf) in pole_fams {
            if let Some(inter) = intersect_pi(&fam, pf) {
                return if pi_families_match(&[fam], &[inter]) == Some(true) {
                    Some(true)
                } else {
                    None
                };
            }
        }
        return Some(false);
    }
    // Non-special real value `r` never hits 0 or +-1, so cannot hit poles at `u` or `u/2`.
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    if r.is_zero() || *r == one_surd() || *r == neg_one {
        return None;
    }
    let two = Rat::from_i64(2);
    for (_, pu) in poles {
        let (pk, pb) = tcb_linear_pi_arg(pu, var)?;
        let same = pk == *tk && pb == *tb;
        let half = fk == FuncKind::Cos
            && pk.checked_mul(&two).ok()? == *tk
            && pb.checked_mul(&two).ok()? == *tb;
        if !same && !half {
            return None;
        }
    }
    Some(false)
}

fn strip_pos_int_pow(f: &Expr) -> Option<&Expr> {
    if let Expr::Pow(b, e) = f {
        let r = exact_eval::constant_rational(e)?;
        return (r.is_integer() && r.is_positive()).then_some(b.as_ref());
    }
    Some(f)
}

fn parse_linear_trig_factor(f: &Expr, var: &SymbolId) -> Option<(FuncKind, Rat, Rat, QuadSurd)> {
    let terms = tcb_expand_sum(f, 0)?;
    let (mut trig, mut csum) = (None, z_surd());
    for t in terms {
        if t.free_symbols().is_empty() {
            csum = csum.checked_add(&tcb_const_surd(&t)?).ok()?;
            continue;
        }
        if trig.is_some() {
            return None;
        }
        let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), a) = t else {
            return None;
        };
        if a.len() != 1 {
            return None;
        }
        let (tk, tb) = tcb_linear_pi_arg(&a[0], var)?;
        trig = Some((k, tk, tb));
    }
    let (k, tk, tb) = trig?;
    Some((k, tk, tb, z_surd().checked_sub(&csum).ok()?))
}

fn is_trig_atom(e: &Expr) -> bool {
    matches!(e, Expr::Func(FuncKind::Sin | FuncKind::Cos | FuncKind::Tan, a) if a.len() == 1)
}

/// Checks if `f` is `A*t^2 + B*t + C` in one trig atom `t` with exact `B^2 - 4AC < 0`.
fn is_irreducible_ms_quad(f: &Expr, var: &SymbolId) -> bool {
    let Some(terms) = tcb_expand_sum(f, 0) else {
        return false;
    };
    let (mut atom, mut cs) = (
        None::<Expr>,
        [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()],
    );
    for term in terms {
        let Some((sc, deg)) = parse_quad_term(&term, var, &mut atom) else {
            return false;
        };
        let Some(sum) = ms_add(&cs[deg], &sc) else {
            return false;
        };
        cs[deg] = sum;
    }
    if atom.is_none() || cs[2].is_empty() {
        return false;
    }
    let Some(b2) = ms_mul(&cs[1], &cs[1]) else {
        return false;
    };
    let Some(four_ac) = ms_mul(&ms_rat(Rat::from_i64(-4)), &cs[2]).and_then(|v| ms_mul(&v, &cs[0]))
    else {
        return false;
    };
    ms_add(&b2, &four_ac)
        .and_then(|d| ms_to_quad(&d))
        .and_then(|q| q.sign_real().ok())
        == Some(Ordering::Less)
}

fn parse_quad_term(term: &Expr, var: &SymbolId, atom: &mut Option<Expr>) -> Option<(Ms, usize)> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut sc, mut deg) = (ms_rat(Rat::one()), 0usize);
    for x in fs {
        if !x.free_symbols().contains(var) {
            sc = ms_mul(&sc, &tcb_ms_from_expr(&x, 0)?)?;
        } else if is_trig_atom(&x) {
            if atom.as_ref().is_some_and(|p| p != &x) {
                return None;
            }
            atom.get_or_insert(x);
            deg += 1;
        } else if let Expr::Pow(b, e) = &x
            && exact_eval::constant_rational(e) == Some(Rat::from_i64(2))
            && is_trig_atom(b)
        {
            if atom.as_ref().is_some_and(|p| p != b.as_ref()) {
                return None;
            }
            atom.get_or_insert_with(|| (**b).clone());
            deg += 2;
        } else {
            return None;
        }
    }
    (deg <= 2).then_some((sc, deg))
}
