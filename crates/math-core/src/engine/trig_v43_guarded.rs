//! Compositional guarded trigonometric equation solver (v4.3.0):
//! product-with-radical, radical, absolute-value, rational, and exp/log trig.

#![forbid(unsafe_code)]

#[path = "trig_v43_guarded_forms.rs"]
mod forms;

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, FuncKind, MathConst, MethodId,
    Obligation, Opts, PeriodicFamily, RelOp, Report, RuleId, Solution, Step, StepKind, SymbolId,
    Unsupported, VerifyFailure,
};
use crate::canon::{canon, canon_expand};
use crate::num::Rat;
use crate::verify::verify;

use super::alg_eq::difference;
use super::exp_subst_common::{eval_const_rat, has_var_exp};
use super::log_eq_reduce_parse::contains_log;
use super::poly_extract::rat_expr;
use super::trig_v43_guarded_log::{
    collect_intrinsic_guards, compute_period_pi, split_and_filter, try_exp_log_sub_branches,
    try_solve_exp_log,
};

/// Attempts compositional guarded trigonometric equation solving.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex() {
        return Ok(None);
    }
    let Expr::Rel(RelOp::Eq, left, right) = input else {
        return Ok(None);
    };
    let syms = input.free_symbols();
    let Some(var) = (syms.len() == 1).then(|| syms.into_iter().next()).flatten() else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|t| t != &var)
        || !has_var_trig(input, &var)
        || !is_guarded_trig(input, &var)
    {
        return Ok(None);
    }
    if let Some(res) = try_solve_exp_log(input, &var)? {
        return Ok(Some(res));
    }
    let branches = forms::try_product_branches(left, right, &var)
        .or_else(|| forms::try_abs_branches(input, left, right, &var))
        .or_else(|| forms::try_radical_branches(left, right, &var))
        .or_else(|| forms::try_rational_branches(left, right, &var));
    let Some(branches) = branches else {
        return Ok(None);
    };
    solve_trig_branches(input, branches, None, &var)
}

/// Solves candidate trig branches, filters against intrinsic guards, and verifies.
pub(super) fn solve_trig_branches(
    input: &Expr,
    branches: Vec<Expr>,
    witness: Option<Expr>,
    var: &SymbolId,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some(period_pi) = compute_period_pi(input, var) else {
        return Ok(None);
    };
    let mut raw = Vec::new();
    for branch in &branches {
        let Some(fams) = solve_sub_eq(branch, var, 0) else {
            return Ok(None);
        };
        raw.extend(fams);
    }
    let mut intrinsic = BTreeSet::new();
    collect_intrinsic_guards(input, &mut intrinsic);
    let Some((kept, disc)) = split_and_filter(input, var, raw, &period_pi, &intrinsic) else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    intrinsic.into_iter().for_each(|g| domain.insert(g));
    let wit = witness.or_else(|| (branches.len() == 1).then(|| branches[0].clone()));
    let spec = SolSpec {
        input,
        var,
        kept: &kept,
        disc: &disc,
        witness: wit.as_ref(),
    };
    let sol = build_sol(&spec, domain.clone(), Confidence::Proved);
    let rep = verify(&sol);
    if rep.passed() {
        return Ok(Some((sol, rep)));
    }
    let only_downgrade = rep
        .step_reports
        .iter()
        .any(|s| s.failure == Some(VerifyFailure::FalseProvedDowngrade));
    if !kept.is_empty() && only_downgrade {
        let sol_n = build_sol(&spec, domain, Confidence::Numeric);
        let rep_n = verify(&sol_n);
        if rep_n.passed() {
            return Ok(Some((sol_n, rep_n)));
        }
    }
    Ok(None)
}

fn solve_sub_eq(eq: &Expr, var: &SymbolId, depth: usize) -> Option<Vec<(Expr, Expr)>> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let fold = |e: &Expr| {
        super::m3_trig_steps::substitute_table_leaves(e)
            .ok()
            .flatten()
            .and_then(|x| canon(&x).ok())
            .unwrap_or_else(|| canon(e).unwrap_or_else(|_| e.clone()))
    };
    let (nl, nr) = (fold(l), fold(r));
    let diff = canon(&difference(&nl, &nr)).ok()?;
    if diff.free_symbols().is_empty() {
        return (!is_zero_lit(&diff)).then_some(Vec::new());
    }
    let sub_opts = Opts::new()
        .with_target_var(var.clone())
        .with_preview_only(true);
    let exp_diff = canon_expand(&diff).unwrap_or_else(|_| diff.clone());
    for cand in [
        Expr::rel(RelOp::Eq, nl.clone(), nr.clone()),
        Expr::rel(RelOp::Eq, diff, Expr::int(0)),
        Expr::rel(RelOp::Eq, exp_diff, Expr::int(0)),
    ] {
        if let Ok((sol, _)) = super::api::solve_inner(&cand, &sub_opts)
            .or_else(|e| super::trig_v43_eq_ext::try_solve(&cand, &sub_opts)?.ok_or(e))
        {
            match sol.answer {
                Answer::PeriodicSet { families, .. } => {
                    return Some(families.into_iter().map(|f| (f.base, f.period)).collect());
                }
                Answer::NoSolution { .. } => return Some(Vec::new()),
                _ => {}
            }
        }
    }
    let cur = Expr::rel(RelOp::Eq, nl.clone(), nr.clone());
    if depth < 2
        && let Some(sub) = try_exp_log_sub_branches(&cur, var)
            .or_else(|| forms::try_product_branches(&nl, &nr, var))
            .or_else(|| forms::try_abs_branches(&cur, &nl, &nr, var))
            .or_else(|| forms::try_radical_branches(&nl, &nr, var))
            .or_else(|| forms::try_rational_branches(&nl, &nr, var))
    {
        let mut out = Vec::new();
        for b in &sub {
            out.extend(solve_sub_eq(b, var, depth + 1)?);
        }
        return Some(out);
    }
    None
}

struct SolSpec<'a> {
    input: &'a Expr,
    var: &'a SymbolId,
    kept: &'a [(Expr, Expr)],
    disc: &'a [(Expr, Expr)],
    witness: Option<&'a Expr>,
}

fn build_answer_meta(spec: &SolSpec<'_>) -> (Answer, Obligation, &'static str) {
    if spec.kept.is_empty() {
        return (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
            "trig_eq_no_solution",
        );
    }
    let used = spec.input.free_symbols();
    let mut name = String::from("k");
    while used.contains(&SymbolId::new(&name)) {
        name.push('1');
    }
    let param = SymbolId::new(name);
    let families = spec
        .kept
        .iter()
        .map(|(b, p)| PeriodicFamily {
            base: b.clone(),
            period: p.clone(),
            param: param.clone(),
        })
        .collect();
    let rule = if spec.disc.is_empty() {
        "trig_eq_basic"
    } else {
        "kernel_filter_domain_roots"
    };
    (
        Answer::PeriodicSet {
            var: spec.var.clone(),
            families,
            completeness: Completeness::Complete,
        },
        Obligation::TrigEquationProof,
        rule,
    )
}

fn build_sol(spec: &SolSpec<'_>, domain: Domain, confidence: Confidence) -> Solution {
    let mut args = Vec::with_capacity(spec.disc.len() * 2 + usize::from(spec.witness.is_some()));
    if let Some(w) = spec.witness {
        args.push(w.clone());
    }
    for (b, p) in spec.disc {
        args.push(b.clone());
        args.push(p.clone());
    }
    let (answer, obligation, rule) = build_answer_meta(spec);
    Solution {
        problem: spec.input.clone(),
        method: MethodId::TrigEquation,
        target_vars: vec![spec.var.clone()],
        steps: vec![Step {
            rule: RuleId::new(rule),
            before: spec.input.clone(),
            after: spec.input.clone(),
            obligation,
            confidence,
            args,
            kind: StepKind::Conclusion,
            detail: None,
            substeps: Vec::new(),
        }],
        answer,
        domain,
        confidence,
        alternatives: Vec::new(),
        alternative_eligible_count: 1,
    }
}

/// Builds `r * pi` in canonical form.
pub(super) fn pi_mul_expr(r: &Rat) -> Expr {
    if r.is_zero() {
        Expr::int(0)
    } else if r.is_one() {
        Expr::constant(MathConst::Pi)
    } else {
        Expr::mul(vec![rat_expr(r), Expr::constant(MathConst::Pi)])
    }
}

fn any_node(e: &Expr, p: &impl Fn(&Expr) -> bool) -> bool {
    p(e) || e.any_child(|c| any_node(c, p))
}

fn has_var_trig(e: &Expr, v: &SymbolId) -> bool {
    use FuncKind::{Cos, Cot, Csc, Sec, Sin, Tan};
    any_node(e, &|x| {
        matches!(x, Expr::Func(Sin | Cos | Tan | Cot | Sec | Csc, a)
            if a.len() == 1 && a[0].free_symbols().contains(v))
    })
}

fn has_var_kind(e: &Expr, v: &SymbolId, kind: FuncKind) -> bool {
    any_node(e, &|x| {
        matches!(x, Expr::Func(k, a)
            if *k == kind && a.len() == 1 && a[0].free_symbols().contains(v))
    })
}

fn neg_int_exp(p: &Expr) -> Option<i64> {
    let r = eval_const_rat(p)?;
    (r.is_integer() && r.is_negative())
        .then(|| r.numer().to_i64().map(i64::abs))
        .flatten()
}

fn has_var_neg_pow(e: &Expr, v: &SymbolId) -> bool {
    any_node(
        e,
        &|x| matches!(x, Expr::Pow(b, p) if b.free_symbols().contains(v) && neg_int_exp(p).is_some()),
    )
}

fn is_zero_lit(e: &Expr) -> bool {
    matches!(e, Expr::Int(v) if v.is_zero()) || matches!(e, Expr::Rat(r) if r.is_zero())
}

fn is_guarded_trig(e: &Expr, v: &SymbolId) -> bool {
    has_var_kind(e, v, FuncKind::Sqrt)
        || has_var_kind(e, v, FuncKind::Abs)
        || contains_log(e)
        || has_var_exp(e, v)
        || has_var_neg_pow(e, v)
        || matches!(e, Expr::Rel(RelOp::Eq, l, r) if (is_zero_lit(l) || is_zero_lit(r)) && {
            let mut fs = Vec::new();
            flatten_mul(if is_zero_lit(r) { l } else { r }, &mut fs);
            fs.iter().filter(|f| f.free_symbols().contains(v)).count() >= 2
        })
}

fn flatten_mul<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        o => out.push(o),
    }
}

fn flatten_add(e: &Expr, s: i64, out: &mut Vec<Expr>) {
    match e {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_add(x, s, out)),
        o if s == 1 => out.push(o.clone()),
        o => out.push(Expr::mul(vec![Expr::int(s), o.clone()])),
    }
}

fn sum_expr(mut xs: Vec<Expr>) -> Expr {
    match xs.len() {
        0 => Expr::int(0),
        1 => xs.remove(0),
        _ => Expr::add(xs),
    }
}
