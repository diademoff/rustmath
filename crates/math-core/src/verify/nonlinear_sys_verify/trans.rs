//! Independent TCB verification for 2x2 transcendental (exp/log) systems:
//! row-wise algebraic reduction, bijective log-atom map, and bijective exp-atom map.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, Step, StepDetail, SubProofRole,
    SymbolId,
};
use crate::num::Rat;
use crate::verify::{exact_eval, exp_subst_eval};

use super::ext2::{
    Tuple, eq_equiv, verify_answer_exact, verify_answer_soundness, verify_back_sub_gate,
};
use super::trans_combo::{affine_rat, rat_gcd};
use super::trans_rows::{derive_log_sum_alg, row_implies_alg};
use super::{VerificationContext, check_guards, satisfies, substitute, tuples_equivalent};

pub(super) fn check_trans(
    ctx: &VerificationContext<'_>,
    step: &Step,
    rows: &[Expr],
    after_rows: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<()> {
    if after_rows.len() != 2 {
        return None;
    }
    let u = SymbolId::new("u_s");
    let v = SymbolId::new("v_s");
    if let Some(bases) = infer_log_atom_map(rows, after_rows, vars, &u, &v) {
        return check_log_atom_steps(ctx, step, rows, vars, (&u, &v), (&bases.0, &bases.1));
    }
    if let Some(exp_map) = infer_exp_atom_map(rows, after_rows, vars, &u, &v) {
        return check_exp_atom_steps(ctx, step, rows, vars, &u, &v, &exp_map);
    }
    if !rows
        .iter()
        .zip(after_rows)
        .all(|(orig, alg)| row_implies_alg(orig, alg, vars))
    {
        return None;
    }
    check_rowwise_steps(ctx, step, rows, vars)
}

fn check_rowwise_steps(
    ctx: &VerificationContext<'_>,
    step: &Step,
    rows: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<()> {
    match step.rule.as_str() {
        "kernel_eliminate_variable" => {
            if !crate::verify::is_no_op(&step.before, ctx.original_problem) || !step.args.is_empty()
            {
                return None;
            }
            verify_answer_soundness(ctx, vars)
        }
        "system_nonlinear_solve_reduced" => {
            let Some(StepDetail::SubProof(proof)) = &step.detail else {
                return None;
            };
            if step.before != step.after
                || step.args != [Expr::Symbol(vars[0].clone())]
                || proof.problem != step.after
                || proof.role != SubProofRole::SystemEliminated
                || proof.confidence != Confidence::Proved
            {
                return None;
            }
            let candidates = extract_tuples(&proof.answer, vars)?;
            let expected = filter_valid_tuples(ctx, rows, vars, candidates);
            verify_answer_exact(ctx, vars, &expected)
        }
        "system_nonlinear_back_sub" => verify_back_sub_gate(ctx, step, vars),
        _ => None,
    }
}

fn check_log_atom_steps(
    ctx: &VerificationContext<'_>,
    step: &Step,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    uv: (&SymbolId, &SymbolId),
    bases: (&Rat, &Rat),
) -> Option<()> {
    let (u, v) = uv;
    let (b1, b2) = bases;
    match step.rule.as_str() {
        "kernel_eliminate_variable" => {
            if !crate::verify::is_no_op(&step.before, ctx.original_problem) || !step.args.is_empty()
            {
                return None;
            }
            verify_answer_soundness(ctx, vars)
        }
        "system_nonlinear_solve_reduced" => {
            let Some(StepDetail::SubProof(proof)) = &step.detail else {
                return None;
            };
            if step.before != step.after
                || step.args != [Expr::Symbol(u.clone())]
                || proof.problem != step.after
                || proof.role != SubProofRole::SystemEliminated
                || proof.confidence != Confidence::Proved
            {
                return None;
            }
            let uv_tuples = extract_tuples(&proof.answer, &[u.clone(), v.clone()])?;
            let mut cands = Vec::new();
            for t in uv_tuples {
                let ue = exact_eval::constant_rational(t.get(u)?)?;
                let ve = exact_eval::constant_rational(t.get(v)?)?;
                let xi =
                    i32::try_from(ue.is_integer().then(|| ue.numer().to_i64()).flatten()?).ok()?;
                let yi =
                    i32::try_from(ve.is_integer().then(|| ve.numer().to_i64()).flatten()?).ok()?;
                let mut xy = Tuple::new();
                xy.insert(vars[0].clone(), Expr::Rat(b1.checked_pow(xi).ok()?));
                xy.insert(vars[1].clone(), Expr::Rat(b2.checked_pow(yi).ok()?));
                cands.push(xy);
            }
            let expected = filter_valid_tuples(ctx, rows, vars, cands);
            verify_answer_exact(ctx, vars, &expected)
        }
        "system_nonlinear_back_sub" => verify_back_sub_gate(ctx, step, vars),
        _ => None,
    }
}

struct ExpAtomMap {
    b1: Rat,
    s1: Rat,
    b2: Rat,
    s2: Rat,
}

fn check_exp_atom_steps(
    ctx: &VerificationContext<'_>,
    step: &Step,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    u: &SymbolId,
    v: &SymbolId,
    map: &ExpAtomMap,
) -> Option<()> {
    match step.rule.as_str() {
        "kernel_eliminate_variable" => {
            if !crate::verify::is_no_op(&step.before, ctx.original_problem) || !step.args.is_empty()
            {
                return None;
            }
            verify_answer_soundness(ctx, vars)
        }
        "system_nonlinear_solve_reduced" => {
            let Some(StepDetail::SubProof(proof)) = &step.detail else {
                return None;
            };
            if step.before != step.after
                || step.args != [Expr::Symbol(u.clone())]
                || proof.problem != step.after
                || proof.role != SubProofRole::SystemEliminated
                || proof.confidence != Confidence::Proved
            {
                return None;
            }
            let uv_tuples = extract_tuples(&proof.answer, &[u.clone(), v.clone()])?;
            let mut cands = Vec::new();
            for t in uv_tuples {
                let Some(ur) = exact_eval::constant_rational(t.get(u)?) else {
                    continue;
                };
                let Some(vr) = exact_eval::constant_rational(t.get(v)?) else {
                    continue;
                };
                if !ur.is_positive() || !vr.is_positive() {
                    continue;
                }
                let xr = rat_log(&ur, &map.b1)?.checked_div(&map.s1).ok()?;
                let yr = rat_log(&vr, &map.b2)?.checked_div(&map.s2).ok()?;
                let mut xy = Tuple::new();
                xy.insert(vars[0].clone(), Expr::Rat(xr));
                xy.insert(vars[1].clone(), Expr::Rat(yr));
                cands.push(xy);
            }
            let expected = filter_valid_tuples(ctx, rows, vars, cands);
            verify_answer_exact(ctx, vars, &expected)
        }
        "system_nonlinear_back_sub" => verify_back_sub_gate(ctx, step, vars),
        _ => None,
    }
}

fn infer_exp_atom_map(
    rows: &[Expr],
    uv_rows: &[Expr],
    vars: &[SymbolId; 2],
    u: &SymbolId,
    v: &SymbolId,
) -> Option<ExpAtomMap> {
    if uv_rows
        .iter()
        .any(|r| r.free_symbols().iter().any(|s| s != u && s != v))
    {
        return None;
    }
    let (mut xs, mut ys) = (Vec::new(), Vec::new());
    for r in rows {
        collect_var_exps(r, vars, &mut xs, &mut ys)?;
    }
    let (b1, s1) = common_atom(&xs)?;
    let (b2, s2) = common_atom(&ys)?;
    let ok = rows.iter().zip(uv_rows).all(|(orig, uvr)| {
        let rebuilt = rewrite_exp_row(orig, vars, (&b1, &s1), (&b2, &s2), u, v);
        rebuilt.is_some_and(|r| eq_equiv(&r, uvr))
    });
    ok.then_some(ExpAtomMap { b1, s1, b2, s2 })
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
        let br = exact_eval::constant_rational(b)?;
        if !br.is_positive() || br.is_one() {
            return None;
        }
        let (a, bb, _) = affine_rat(exp, vars)?;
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
    let bpv = exp_subst_eval::const_base_primes(&Expr::Rat(base.clone()))?;
    let mut effs = Vec::new();
    for (b, s) in items {
        let pv = exp_subst_eval::const_base_primes(&Expr::Rat(b.clone()))?;
        let r = exp_subst_eval::vec_ratio(&pv, &bpv)?;
        let v = s.checked_mul(&r).ok()?;
        effs.push(if v.is_negative() { v.neg_val() } else { v });
    }
    let step = rat_gcd(&effs)?;
    (!step.is_zero()).then_some((base, step))
}

fn rewrite_exp_row(
    e: &Expr,
    vars: &[SymbolId; 2],
    xa: (&Rat, &Rat),
    ya: (&Rat, &Rat),
    u: &SymbolId,
    v: &SymbolId,
) -> Option<Expr> {
    if let Expr::Pow(b, exp) = e
        && exp.free_symbols().iter().any(|s| vars.contains(s))
    {
        let br = exact_eval::constant_rational(b)?;
        let (a, bb, c) = affine_rat(exp, vars)?;
        let (ab, as_, coeff, sym) = if !a.is_zero() && bb.is_zero() {
            (xa.0, xa.1, a, u)
        } else if a.is_zero() && !bb.is_zero() {
            (ya.0, ya.1, bb, v)
        } else {
            return None;
        };
        let ratio = exp_subst_eval::vec_ratio(
            &exp_subst_eval::const_base_primes(&Expr::Rat(br.clone()))?,
            &exp_subst_eval::const_base_primes(&Expr::Rat(ab.clone()))?,
        )?;
        let m = coeff.checked_mul(&ratio).ok()?.checked_div(as_).ok()?;
        let mi = m.is_integer().then(|| m.numer().to_i64()).flatten()?;
        if !(-4..=4).contains(&mi) || mi == 0 {
            return None;
        }
        let up = if mi == 1 {
            Expr::Symbol(sym.clone())
        } else {
            Expr::pow(Expr::Symbol(sym.clone()), Expr::int(mi))
        };
        if c.is_zero() {
            return Some(up);
        }
        let ci = i32::try_from(c.is_integer().then(|| c.numer().to_i64()).flatten()?).ok()?;
        return Some(Expr::mul(vec![Expr::Rat(br.checked_pow(ci).ok()?), up]));
    }
    match e {
        Expr::Symbol(s) if vars.contains(s) => None,
        Expr::Add(xs) => xs
            .iter()
            .map(|c| rewrite_exp_row(c, vars, xa, ya, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|c| rewrite_exp_row(c, vars, xa, ya, u, v))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, exp) => Some(Expr::pow(
            rewrite_exp_row(b, vars, xa, ya, u, v)?,
            rewrite_exp_row(exp, vars, xa, ya, u, v)?,
        )),
        Expr::Rel(op, l, r) => Some(Expr::rel(
            *op,
            rewrite_exp_row(l, vars, xa, ya, u, v)?,
            rewrite_exp_row(r, vars, xa, ya, u, v)?,
        )),
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        _ => None,
    }
}

fn filter_valid_tuples(
    ctx: &VerificationContext<'_>,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    cands: Vec<Tuple>,
) -> Vec<Tuple> {
    let mut out: Vec<Tuple> = Vec::new();
    for t in cands {
        if check_guards(ctx, &t).is_ok()
            && rows.iter().all(|r| satisfies(r, &t))
            && !out.iter().any(|p| tuples_equivalent(p, &t, vars))
        {
            out.push(t);
        }
    }
    out
}

fn extract_tuples(ans: &Answer, vars: &[SymbolId; 2]) -> Option<Vec<Tuple>> {
    match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } if free_vars.is_empty() => {
            let mut t = Tuple::new();
            t.insert(vars[0].clone(), assignments.get(&vars[0])?.clone());
            t.insert(vars[1].clone(), assignments.get(&vars[1])?.clone());
            Some(vec![t])
        }
        Answer::SolutionTuples {
            tuples,
            completeness: Completeness::Complete,
            ..
        } => Some(tuples.clone()),
        _ => None,
    }
}

fn infer_log_atom_map(
    rows: &[Expr],
    uv_rows: &[Expr],
    vars: &[SymbolId; 2],
    u: &SymbolId,
    v: &SymbolId,
) -> Option<(Rat, Rat)> {
    if uv_rows
        .iter()
        .any(|r| r.free_symbols().iter().any(|s| s != u && s != v))
    {
        return None;
    }
    let (mut b1, mut b2) = (None, None);
    for r in rows {
        walk_bases(r, vars, &mut b1, &mut b2);
    }
    let (b1, b2) = (b1?, b2?);
    let mut bind = BTreeMap::new();
    bind.insert(
        u.clone(),
        Expr::func(
            FuncKind::Log,
            vec![Expr::Symbol(vars[0].clone()), Expr::Rat(b1.clone())],
        ),
    );
    bind.insert(
        v.clone(),
        Expr::func(
            FuncKind::Log,
            vec![Expr::Symbol(vars[1].clone()), Expr::Rat(b2.clone())],
        ),
    );
    let ok = rows.iter().zip(uv_rows).all(|(orig, uvr)| {
        let back = substitute(uvr, &bind);
        match (derive_log_sum_alg(orig), derive_log_sum_alg(&back)) {
            (Some(oa), Some(ba)) => eq_equiv(&oa, &ba),
            _ => eq_equiv(orig, &back),
        }
    });
    ok.then_some((b1, b2))
}

fn walk_bases(e: &Expr, vars: &[SymbolId; 2], b1: &mut Option<Rat>, b2: &mut Option<Rat>) {
    if let Expr::Func(FuncKind::Log, a) = e
        && a.len() == 2
        && let Some(r) = exact_eval::constant_rational(&a[1])
        && r.is_positive()
        && !r.is_one()
    {
        if a[0] == Expr::Symbol(vars[0].clone()) && b1.is_none() {
            *b1 = Some(r);
        } else if a[0] == Expr::Symbol(vars[1].clone()) && b2.is_none() {
            *b2 = Some(r);
        }
    }
    let _ = e.any_child(|c| {
        walk_bases(c, vars, b1, b2);
        false
    });
}

fn rat_log(val: &Rat, base: &Rat) -> Option<Rat> {
    if val.is_one() {
        return Some(Rat::zero());
    }
    exp_subst_eval::vec_ratio(
        &exp_subst_eval::const_base_primes(&Expr::Rat(val.clone()))?,
        &exp_subst_eval::const_base_primes(&Expr::Rat(base.clone()))?,
    )
}
