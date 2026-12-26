//! Extended v4.3.0 trigonometric equation solver:
//! 1. Boundedness / extrema-lock (via `trig_v43_bounded`).
//! 2. Inverse-trig & nested trig equations (via `trig_v43_eq_ext_inv`).
//! 3. Phase-shift normalization, multi-surd polynomial reduction (`sin`/`cos`/`tan`),
//!    and sum-to-product factorization (via `trig_v43_eq_ext_sumprod`).
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Domain, Expr, FuncKind, MethodId,
    Obligation, Opts, RelOp, Report, Root, RuleId, Solution, Step, SymbolId, Unsupported,
    VerifyFailure,
};
use crate::canon::canon_expand;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::verify::verify;

use super::alg_eq::difference;
use super::m3_trig_eq::periodic_answer;
use super::m3_trig_eq_forms::within_unit;
use super::m3_trig_eq_values::{self, ValueFamilies};
use super::trig_v43_bounded::common::{
    fold_const_trig, linear_pi_arg, map_expr, pi_expr, shift_family_expr,
};
use super::trig_v43_bounded::ms::{DenomInfo, extract_trig_ms_poly, solve_and_witness_poly};
use super::trig_v43_bounded::{self, BoundedResult};

#[path = "trig_v43_eq_ext_inv.rs"]
mod inv;
#[path = "trig_v43_eq_ext_sumprod.rs"]
mod sumprod;

/// Attempts all v4.3.0 extended trigonometric equation fallback routes.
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
    if opts.target_var().is_some_and(|t| t != &var) {
        return Ok(None);
    }
    let candidate = match trig_v43_bounded::try_solve_bounded(left, right, &var) {
        Some(BoundedResult::NoSolution) => Some(mk_no_sol(input, &var, Vec::new())),
        Some(BoundedResult::Periodic(f)) => {
            Some(mk_per(input, &var, f, "trig_eq_basic", Vec::new()))
        }
        None => inv::try_outer_nested(input, left, right, &var)
            .or_else(|| inv::try_inv_complementary(input, left, right, &var))
            .or_else(|| inv::try_inv_two_term(input, left, right, &var))
            .or_else(|| try_normalized_poly(input, left, right, &var))
            .or_else(|| sumprod::try_sum_to_product(input, left, right, &var)),
    };
    let Some(mut solution) = candidate else {
        return Ok(None);
    };
    let report = verify(&solution);
    if report.passed() {
        return Ok(Some((solution, report)));
    }
    let only_downgrade = report
        .step_reports
        .iter()
        .any(|s| s.failure == Some(VerifyFailure::FalseProvedDowngrade));
    if only_downgrade && !matches!(solution.answer, Answer::NoSolution { .. }) {
        solution.confidence = Confidence::Numeric;
        solution
            .steps
            .iter_mut()
            .for_each(|s| s.confidence = Confidence::Numeric);
        let rep_n = verify(&solution);
        if rep_n.passed() {
            return Ok(Some((solution, rep_n)));
        }
    }
    Ok(None)
}

// ---- Route D: Phase-Shift + MultiSurd Poly (tan/sin/cos) ---------------

fn try_normalized_poly(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Solution> {
    let shifted = sumprod::phase_shift_normalize(&fold_const_trig(&difference(left, right)), var);
    if let Some(sol) = try_tan_poly(input, &shifted, var) {
        return Some(sol);
    }
    let (norm, info) = sumprod::clear_sin_cos_denoms(&shifted)?;
    let expanded = canon_expand(&sumprod::linearize_products(&norm)).ok()?;
    let mut angles = Vec::new();
    let _ = map_expr(&expanded, &mut |e| {
        if let Expr::Func(FuncKind::Sin | FuncKind::Cos, a) = e
            && a.len() == 1
            && let Some(lin) = linear_pi_arg(&a[0], var)
        {
            angles.push(lin);
        }
        None
    });
    let (base_k, base_b) = angles
        .into_iter()
        .min_by(|a, b| a.0.abs().cmp(&b.0.abs()))?;
    if let Some(ref pa) = info.arg
        && linear_pi_arg(pa, var)? != (base_k.clone(), base_b.clone())
    {
        return None;
    }
    for target in [FuncKind::Cos, FuncKind::Sin] {
        for mult in [1i64, 2i64] {
            let tk = base_k.checked_mul(&Rat::from_i64(mult)).ok()?;
            let tb = base_b.checked_mul(&Rat::from_i64(mult)).ok()?;
            let Some(coeffs) = extract_trig_ms_poly(&expanded, var, target, &tk, &tb) else {
                continue;
            };
            let Some((roots, witness)) =
                solve_and_witness_poly(&coeffs, target, &tk, &tb, var, &info)
            else {
                continue;
            };
            return solve_poly_roots(input, var, target, mult, &tk, &tb, &roots, witness, &info);
        }
    }
    None
}

fn try_tan_poly(input: &Expr, shifted: &Expr, var: &SymbolId) -> Option<Solution> {
    let (rw, mut info) = rewrite_tan_cot(shifted)?;
    let u = info.arg.clone()?;
    let mut ok = true;
    let _ = map_expr(&rw, &mut |e| {
        if let Expr::Pow(b, ex) = e
            && let Expr::Int(v) = ex.as_ref()
            && v.is_negative()
        {
            let Some(k) = v.to_i64().map(i64::abs).filter(|&n| n <= 2) else {
                ok = false;
                return None;
            };
            if matches!(b.as_ref(), Expr::Func(FuncKind::Tan, a) if a.as_slice() == [u.clone()]) {
                info.tan_pow = info.tan_pow.max(k);
            } else {
                ok = false;
            }
        }
        None
    });
    if !ok {
        return None;
    }
    let cleared = if info.tan_pow > 0 {
        let den = Expr::pow(
            Expr::func(FuncKind::Tan, vec![u.clone()]),
            Expr::int(info.tan_pow),
        );
        Expr::mul(vec![rw, den])
    } else {
        rw
    };
    let expanded = canon_expand(&cleared).ok()?;
    let (tk, tb) = linear_pi_arg(&u, var)?;
    let coeffs = extract_trig_ms_poly(&expanded, var, FuncKind::Tan, &tk, &tb)?;
    let (roots, witness) = solve_and_witness_poly(&coeffs, FuncKind::Tan, &tk, &tb, var, &info)?;
    solve_poly_roots(
        input,
        var,
        FuncKind::Tan,
        1,
        &tk,
        &tb,
        &roots,
        witness,
        &info,
    )
}

fn rewrite_tan_cot(shifted: &Expr) -> Option<(Expr, DenomInfo)> {
    let mut info = DenomInfo::default();
    let (mut ok, mut saw_tan) = (true, false);
    let rw = map_expr(shifted, &mut |e| match e {
        Expr::Func(FuncKind::Sin | FuncKind::Cos, _) => {
            ok = false;
            None
        }
        Expr::Func(FuncKind::Tan, a) if a.len() == 1 => {
            saw_tan = true;
            info.has_tan = true;
            if info.arg.as_ref().is_some_and(|p| p != &a[0]) {
                ok = false;
            }
            info.arg.get_or_insert_with(|| a[0].clone());
            None
        }
        Expr::Func(FuncKind::Cot, a) if a.len() == 1 => {
            saw_tan = true;
            info.has_cot = true;
            if info.arg.as_ref().is_some_and(|p| p != &a[0]) {
                ok = false;
            }
            info.arg.get_or_insert_with(|| a[0].clone());
            Some(Expr::pow(
                Expr::func(FuncKind::Tan, a.clone()),
                Expr::int(-1),
            ))
        }
        _ => None,
    });
    (ok && saw_tan).then_some((rw, info))
}

#[allow(clippy::too_many_arguments)]
fn solve_poly_roots(
    input: &Expr,
    var: &SymbolId,
    target: FuncKind,
    mult: i64,
    tk: &Rat,
    tb: &Rat,
    roots: &[QuadSurd],
    witness: Expr,
    info: &DenomInfo,
) -> Option<Solution> {
    let mut fams = Vec::new();
    for r in roots {
        if (target != FuncKind::Tan && !within_unit(r)) || root_hits_pole(target, r, mult, info) {
            continue;
        }
        let ValueFamilies::Families(raw) = m3_trig_eq_values::solve_value(target, r) else {
            continue;
        };
        push_shifted(&mut fams, raw, tk, &pi_expr(tb))?;
    }
    Some(if fams.is_empty() {
        mk_no_sol(input, var, vec![witness])
    } else {
        mk_per(input, var, fams, "trig_eq_quadratic", vec![witness])
    })
}

// ---- Helpers & Solution builders ---------------------------------------

pub(super) fn qrat(n: i64) -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(n))
}

pub(super) fn push_shifted(
    out: &mut Vec<(Expr, Expr)>,
    raw: Vec<(Expr, Expr)>,
    k: &Rat,
    b: &Expr,
) -> Option<()> {
    for (ub, up) in raw {
        let p = shift_family_expr(ub, up, k, b)?;
        if !out.contains(&p) {
            out.push(p);
        }
    }
    Some(())
}

fn root_hits_pole(target: FuncKind, r: &QuadSurd, mult: i64, info: &DenomInfo) -> bool {
    let (z, one, neg) = (qrat(0), qrat(1), qrat(-1));
    if target == FuncKind::Tan {
        return (info.has_cot || info.tan_pow > 0) && *r == z;
    }
    let s_hit = (mult == 1
        && ((target == FuncKind::Sin && *r == z)
            || (target == FuncKind::Cos && (*r == one || *r == neg))))
        || (mult == 2 && target == FuncKind::Cos && *r == one);
    let c_hit = (mult == 1
        && ((target == FuncKind::Cos && *r == z)
            || (target == FuncKind::Sin && (*r == one || *r == neg))))
        || (mult == 2 && target == FuncKind::Cos && *r == neg);
    ((info.sin_pow > 0 || info.has_cot) && s_hit) || ((info.cos_pow > 0 || info.has_tan) && c_hit)
}

pub(super) fn mk_no_sol(input: &Expr, var: &SymbolId, args: Vec<Expr>) -> Solution {
    mk_sol(
        input,
        var,
        Answer::NoSolution {
            base_set: BaseSet::Real,
        },
        Obligation::NoSolutionProof,
        "trig_eq_no_solution",
        args,
    )
}

pub(super) fn mk_roots(input: &Expr, var: &SymbolId, roots: Vec<Expr>) -> Solution {
    if roots.is_empty() {
        return mk_no_sol(input, var, Vec::new());
    }
    let ans = Answer::RootSet {
        roots: roots
            .into_iter()
            .map(|expr| Root {
                expr,
                multiplicity: 1,
            })
            .collect(),
        completeness: Completeness::Complete,
    };
    mk_sol(
        input,
        var,
        ans,
        Obligation::RootIsolation { degree: 1 },
        "trig_eq_basic",
        Vec::new(),
    )
}

pub(super) fn mk_per(
    input: &Expr,
    var: &SymbolId,
    fams: Vec<(Expr, Expr)>,
    rule: &str,
    args: Vec<Expr>,
) -> Solution {
    let ans = periodic_answer(input, var, &fams);
    mk_sol(input, var, ans, Obligation::TrigEquationProof, rule, args)
}

fn mk_sol(
    input: &Expr,
    var: &SymbolId,
    answer: Answer,
    obligation: Obligation,
    rule: &str,
    args: Vec<Expr>,
) -> Solution {
    let mut dom = Domain::real();
    for g in super::m3_trig_eq::trig_domain_guards(input) {
        dom.insert(g);
    }
    let _ = map_expr(input, &mut |e| {
        match e {
            Expr::Func(FuncKind::Asin | FuncKind::Acos, a)
                if a.len() == 1 && !a[0].free_symbols().is_empty() =>
            {
                let rad = Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-1), Expr::pow(a[0].clone(), Expr::int(2))]),
                ]);
                dom.insert(Constraint::non_negative(rad));
            }
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && !a[0].free_symbols().is_empty() => {
                dom.insert(Constraint::non_negative(a[0].clone()));
            }
            _ => {}
        }
        None
    });
    let step = Step::conclusion(
        RuleId::new(rule),
        input.clone(),
        input.clone(),
        obligation,
        Confidence::Proved,
        args,
    );
    Solution {
        problem: input.clone(),
        method: MethodId::TrigEquation,
        target_vars: vec![var.clone()],
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: dom,
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    }
}
