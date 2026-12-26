//! Family D2 (bare opt): Bare parametric `opt_min`/`opt_max`/`tuple_expr` case splits
//! and strictly monotone rational optimization.
#![forbid(unsafe_code)]

use crate::ast::{Answer, Condition, Expr, MethodId, RelOp, Report, Solution, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::{
    RawBranch, finalize_conditional, finalize_expr_ans, linear_guard,
};
use super::v43_param_ext_opt::{eval_quad_poly, parse_compact_opt_binder};
use super::v43_param_ext_util::{
    certified_uni_roots, clean_expr, func_call_args, mp_to_uni, rat_expr, subst_expr,
};

#[derive(Clone)]
struct OptSpec {
    is_min: bool,
    var: SymbolId,
    param: SymbolId,
    lo: UniPoly,
    hi: UniPoly,
    body: Expr,
}

/// Candidate value polynomial `v(a)` active when `lo(a) <= x(a) <= hi(a)`.
struct OptCand {
    val: UniPoly,
    guard_lo: Option<UniPoly>,
    guard_hi: Option<UniPoly>,
    expr: Expr,
}

/// Solves bare `opt_min`/`opt_max` or `tuple_expr(opt_max, opt_min)` into `Conditional` / `Expr`.
pub(super) fn try_bare_opt_or_tuple(
    input: &Expr,
    opt_tv: Option<&SymbolId>,
) -> Option<(Solution, Report)> {
    if opt_tv.is_some() {
        return None;
    }
    if let Some(res) = try_monotone_rat_opt(input) {
        return Some(res);
    }
    if let Some([e1, e2]) = func_call_args(input, "tuple_expr", 2) {
        let s1 = parse_bare_opt(e1)?;
        let s2 = parse_bare_opt(e2)?;
        if s1.param != s2.param {
            return None;
        }
        let param = s1.param.clone();
        return solve_bare_opt_list(input, &param, &[s1, s2], true);
    }
    let spec = parse_bare_opt(input)?;
    let param = spec.param.clone();
    solve_bare_opt_list(input, &param, &[spec], false)
}

fn parse_bare_opt(expr: &Expr) -> Option<OptSpec> {
    let (is_min, args) = match (
        func_call_args(expr, "opt_min", 2),
        func_call_args(expr, "opt_max", 2),
    ) {
        (Some(a), None) => (true, a),
        (None, Some(a)) => (false, a),
        _ => return None,
    };
    let (var, lo, hi, param) = parse_compact_opt_binder(&args[0], &args[1], &Expr::int(0), None)?;
    Some(OptSpec {
        is_min,
        var,
        param,
        lo,
        hi,
        body: args[1].clone(),
    })
}

/// Handles strictly monotone `opt_min/max(x in [lo, hi], sum c_i/(x - p_i))`.
fn try_monotone_rat_opt(input: &Expr) -> Option<(Solution, Report)> {
    let spec = parse_bare_opt(input)?;
    if spec.lo.degree().unwrap_or(0) > 0 || spec.hi.degree().unwrap_or(0) > 0 {
        return None;
    }
    let (lo_r, hi_r) = (spec.lo.coeff(0), spec.hi.coeff(0));
    if lo_r >= hi_r {
        return None;
    }
    let terms = match &spec.body {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut dir: Option<i8> = None;
    for t in terms {
        let d = monotone_recip_term_dir(t, &spec.var, &spec.param, &lo_r, &hi_r)?;
        if dir.is_some_and(|prev| prev != d) {
            return None;
        }
        dir = Some(d);
    }
    let d = dir?;
    let pick_x = if (d < 0) == spec.is_min { hi_r } else { lo_r };
    let val = clean_expr(subst_expr(&spec.body, &spec.var, &rat_expr(&pick_x)));
    finalize_expr_ans(input, val)
}

fn monotone_recip_term_dir(
    term: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    lo: &Rat,
    hi: &Rat,
) -> Option<i8> {
    let (num, den) = extract_multivar_rational(term).ok()??;
    if num.degree_in(var) != 0 || den.degree_in(var) != 1 {
        return None;
    }
    let den_u = UniPoly::from_expr(&den.to_expr(), var).ok()??;
    let slope = den_u.coeff(1);
    let pole = den_u.coeff(0).neg_val().checked_div(&slope).ok()?;
    if pole >= *lo && pole <= *hi {
        return None;
    }
    let num_u = UniPoly::from_expr(&num.to_expr(), param).ok()??;
    let num_sign = definite_poly_sign(&num_u)?;
    Some(if (num_sign > 0) ^ slope.is_positive() {
        1
    } else {
        -1
    })
}

fn definite_poly_sign(u: &UniPoly) -> Option<i8> {
    if u.is_zero() {
        return None;
    }
    let deg = u.degree()?;
    if deg == 0 {
        return Some(if u.coeff(0).is_positive() { 1 } else { -1 });
    }
    if deg == 2 && u.coeff(1).is_zero() && u.coeff(0).is_zero() {
        return Some(if u.coeff(2).is_positive() { 1 } else { -1 });
    }
    None
}

fn solve_bare_opt_list(
    problem: &Expr,
    param: &SymbolId,
    specs: &[OptSpec],
    as_tuple: bool,
) -> Option<(Solution, Report)> {
    let mut cands_per_spec = Vec::with_capacity(specs.len());
    let mut crit_rats = Vec::new();
    for sp in specs {
        let (cands, crits) = build_poly_opt_candidates(sp)?;
        crit_rats.extend(crits);
        cands_per_spec.push(cands);
    }
    crit_rats.sort();
    crit_rats.dedup();
    if crit_rats.len() > 10 {
        return None;
    }
    let probes = open_rat_probes(&crit_rats)?;
    let mut open_ans = Vec::with_capacity(probes.len());
    for pr in &probes {
        let mut exprs = Vec::with_capacity(specs.len());
        for (sp, cands) in specs.iter().zip(&cands_per_spec) {
            if sp.lo.eval_rat(pr).ok()? > sp.hi.eval_rat(pr).ok()? {
                return None;
            }
            exprs.push(pick_winning_expr(cands, pr, sp.is_min)?);
        }
        let ans_e = if as_tuple {
            Expr::func_call(SymbolId::new("tuple_expr"), 0, exprs)
        } else {
            exprs.remove(0)
        };
        open_ans.push(ans_e);
    }
    if open_ans.iter().all(|e| e == &open_ans[0]) {
        return finalize_expr_ans(problem, open_ans.remove(0));
    }
    let branches = merge_continuous_opt_branches(param, &crit_rats, &open_ans)?;
    finalize_conditional(
        problem,
        Vec::new(),
        MethodId::InequalityParametric,
        branches,
    )
}

fn build_poly_opt_candidates(sp: &OptSpec) -> Option<(Vec<OptCand>, Vec<Rat>)> {
    let mp = MultiPoly::from_expr(&sp.body).ok()??;
    let deg = mp.degree_in(&sp.var);
    if deg == 4 && is_even_quartic(&mp, &sp.var) {
        return build_even_quartic_cands(sp, &mp);
    }
    if deg == 3 {
        return build_cubic_cands(sp, &mp);
    }
    if deg > 2 {
        return None;
    }
    let cs = mp.coeffs_in(&sp.var);
    let c2 = mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), &sp.param)?;
    let c1 = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &sp.param)?;
    let c0 = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &sp.param)?;
    build_quad_cands_raw(&sp.param, &c2, &c1, &c0, &sp.lo, &sp.hi)
}

fn is_even_quartic(mp: &MultiPoly, x: &SymbolId) -> bool {
    let cs = mp.coeffs_in(x);
    cs.get(&3).is_none_or(MultiPoly::is_zero) && cs.get(&1).is_none_or(MultiPoly::is_zero)
}

fn build_even_quartic_cands(sp: &OptSpec, mp: &MultiPoly) -> Option<(Vec<OptCand>, Vec<Rat>)> {
    if sp.lo.degree().unwrap_or(0) > 0 || sp.hi.degree().unwrap_or(0) > 0 {
        return None;
    }
    let (l, r) = (sp.lo.coeff(0), sp.hi.coeff(0));
    if l > r {
        return None;
    }
    let t_lo = if !l.is_positive() && !r.is_negative() {
        Rat::zero()
    } else {
        l.checked_mul(&l).ok()?.min(r.checked_mul(&r).ok()?)
    };
    let t_hi = l.checked_mul(&l).ok()?.max(r.checked_mul(&r).ok()?);
    let cs = mp.coeffs_in(&sp.var);
    let c2 = mp_to_uni(cs.get(&4).unwrap_or(&MultiPoly::zero()), &sp.param)?;
    let c1 = mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), &sp.param)?;
    let c0 = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &sp.param)?;
    build_quad_cands_raw(
        &sp.param,
        &c2,
        &c1,
        &c0,
        &UniPoly::constant(t_lo),
        &UniPoly::constant(t_hi),
    )
}

fn build_quad_cands_raw(
    param: &SymbolId,
    c2: &UniPoly,
    c1: &UniPoly,
    c0: &UniPoly,
    lo: &UniPoly,
    hi: &UniPoly,
) -> Option<(Vec<OptCand>, Vec<Rat>)> {
    let c2_const = if c2.is_zero() {
        None
    } else if c2.degree() == Some(0) {
        Some(c2.coeff(0))
    } else {
        return None;
    };
    let v_lo = eval_quad_poly(c2, c1, c0, lo)?;
    let v_hi = eval_quad_poly(c2, c1, c0, hi)?;
    let mut cands = vec![
        OptCand {
            expr: clean_expr(v_lo.to_expr(param)),
            val: v_lo,
            guard_lo: None,
            guard_hi: None,
        },
        OptCand {
            expr: clean_expr(v_hi.to_expr(param)),
            val: v_hi,
            guard_lo: None,
            guard_hi: None,
        },
    ];
    if let Some(a) = c2_const {
        let two_a = a.checked_mul(&Rat::from_i64(2)).ok()?;
        let xv = c1
            .checked_neg()
            .ok()?
            .checked_scale(&two_a.checked_recip().ok()?)
            .ok()?;
        let v_v = eval_quad_poly(c2, c1, c0, &xv)?;
        cands.push(OptCand {
            expr: clean_expr(v_v.to_expr(param)),
            val: v_v,
            guard_lo: Some(xv.checked_sub(lo).ok()?),
            guard_hi: Some(hi.checked_sub(&xv).ok()?),
        });
    }
    let crits = collect_cand_rat_crits(&cands)?;
    Some((cands, crits))
}

/// Handles `c3*x^3 + c2(a)*x^2 + c0(a)` where `f'(x) = x*(3*c3*x + 2*c2(a))`.
fn build_cubic_cands(sp: &OptSpec, mp: &MultiPoly) -> Option<(Vec<OptCand>, Vec<Rat>)> {
    let cs = mp.coeffs_in(&sp.var);
    let c3 = cs.get(&3)?.as_constant()?.clone();
    if !cs.get(&1).is_none_or(MultiPoly::is_zero) {
        return None;
    }
    let c2 = mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), &sp.param)?;
    let c0 = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &sp.param)?;
    let eval_f = |x: &UniPoly| -> Option<UniPoly> {
        let x2 = x.checked_mul(x).ok()?;
        let x3 = x2.checked_mul(x).ok()?;
        x3.checked_scale(&c3)
            .ok()?
            .checked_add(&c2.checked_mul(&x2).ok()?)
            .ok()?
            .checked_add(&c0)
            .ok()
    };
    let s1 = UniPoly::zero();
    let s2 = c2
        .checked_scale(
            &Rat::from_i64(-2)
                .checked_div(&c3.checked_mul(&Rat::from_i64(3)).ok()?)
                .ok()?,
        )
        .ok()?;
    let mut cands = Vec::new();
    for (pt, bounded) in [(&sp.lo, false), (&sp.hi, false), (&s1, true), (&s2, true)] {
        let val = eval_f(pt)?;
        cands.push(OptCand {
            expr: clean_expr(val.to_expr(&sp.param)),
            val,
            guard_lo: bounded.then(|| pt.checked_sub(&sp.lo).ok()).flatten(),
            guard_hi: bounded.then(|| sp.hi.checked_sub(pt).ok()).flatten(),
        });
    }
    let crits = collect_cand_rat_crits(&cands)?;
    Some((cands, crits))
}

fn collect_cand_rat_crits(cands: &[OptCand]) -> Option<Vec<Rat>> {
    let mut polys = Vec::new();
    for c in cands {
        if let Some(g) = &c.guard_lo {
            polys.push(g.clone());
        }
        if let Some(g) = &c.guard_hi {
            polys.push(g.clone());
        }
    }
    for i in 0..cands.len() {
        for j in (i + 1)..cands.len() {
            polys.push(cands[i].val.checked_sub(&cands[j].val).ok()?);
        }
    }
    let mut out = Vec::new();
    for p in &polys {
        for r in certified_uni_roots(p)? {
            if !r.b().is_zero() {
                return None;
            }
            out.push(r.a().clone());
        }
    }
    out.sort();
    out.dedup();
    Some(out)
}

fn open_rat_probes(crit: &[Rat]) -> Option<Vec<Rat>> {
    if crit.is_empty() {
        return Some(vec![Rat::zero()]);
    }
    let two = Rat::from_i64(2);
    let mut out = Vec::with_capacity(crit.len() + 1);
    out.push(crit[0].checked_sub(&Rat::one()).ok()?);
    for pair in crit.windows(2) {
        out.push(pair[0].checked_add(&pair[1]).ok()?.checked_div(&two).ok()?);
    }
    out.push(crit.last()?.checked_add(&Rat::one()).ok()?);
    Some(out)
}

fn pick_winning_expr(cands: &[OptCand], p: &Rat, is_min: bool) -> Option<Expr> {
    let mut best: Option<(Rat, &Expr)> = None;
    for c in cands {
        if let Some(gl) = &c.guard_lo
            && gl.eval_rat(p).ok()?.is_negative()
        {
            continue;
        }
        if let Some(gh) = &c.guard_hi
            && gh.eval_rat(p).ok()?.is_negative()
        {
            continue;
        }
        let v = c.val.eval_rat(p).ok()?;
        let take = match &best {
            None => true,
            Some((bv, _)) => (is_min && v < *bv) || (!is_min && v > *bv),
        };
        if take {
            best = Some((v, &c.expr));
        }
    }
    best.map(|(_, e)| e.clone())
}

fn merge_continuous_opt_branches(
    param: &SymbolId,
    crit: &[Rat],
    open_ans: &[Expr],
) -> Option<Vec<RawBranch>> {
    let mut runs: Vec<(Option<usize>, Option<usize>, Expr)> = Vec::new();
    for (i, ans) in open_ans.iter().enumerate() {
        let hi = (i < crit.len()).then_some(i);
        if let Some(last) = runs.last_mut()
            && last.2 == *ans
        {
            last.1 = hi;
        } else {
            let lo = i.checked_sub(1);
            runs.push((lo, hi, ans.clone()));
        }
    }
    let mut out = Vec::with_capacity(runs.len());
    for (idx, (lo_i, hi_i, ans)) in runs.into_iter().enumerate() {
        let mut guards = Vec::new();
        if let Some(li) = lo_i {
            let op = if idx % 2 == 0 { RelOp::Ge } else { RelOp::Gt };
            guards.push(linear_guard(param, op, &crit[li]));
        }
        if let Some(hi) = hi_i {
            let op = if idx % 2 == 0 { RelOp::Le } else { RelOp::Lt };
            guards.push(linear_guard(param, op, &crit[hi]));
        }
        out.push(RawBranch {
            condition: Condition::from_guards(guards),
            answer: Answer::Expr(ans),
            rule: "param_v43_sys_deriv_expr",
        });
    }
    Some(out)
}
