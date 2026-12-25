//! Strictly monotone 1-variable equation solver (`gal_8_185_a/b`, `gal_8_187_a/b`).
//!
//! When `h(x) = lhs(x) - rhs(x)` is provably strictly increasing or strictly decreasing
//! on its intrinsic real domain `[lo, hi]`, any exact rational root `x_0 in [lo, hi]`
//! with `h(x_0) = 0` is provably the UNIQUE real solution.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Completeness, Confidence, Constraint, Domain, Expr, FuncKind,
    MethodId, Obligation, Opts, RelOp, Report, Root, RuleId, Solution, Step, StepDetail, SymbolId,
    Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;
use crate::verify::verify;

use super::poly_extract::rat_expr;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mono {
    Const,
    Inc,
    Dec,
}

/// Attempts to solve a 1-variable equation via strict monotonicity + exact rational root.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex() {
        return Ok(None);
    }
    let Expr::Rel(RelOp::Eq, lhs, rhs) = input else {
        return Ok(None);
    };
    let syms = input.free_symbols();
    if syms.len() != 1 {
        return Ok(None);
    }
    let Some(var) = syms.into_iter().next() else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|t| t != &var) {
        return Ok(None);
    }
    let mut guards = Vec::new();
    let (lo, hi) = intrinsic_interval(input, &var, &mut guards);
    if lo.as_ref().zip(hi.as_ref()).is_some_and(|(a, b)| a > b) {
        return Ok(None);
    }
    let diff = Expr::add(vec![
        lhs.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()]),
    ]);
    let Some(dir) = mono_dir(&diff, &var, lo.as_ref(), hi.as_ref()) else {
        return Ok(None);
    };
    if dir == Mono::Const {
        return Ok(None);
    }
    let Some(root_r) = search_rational_root(&diff, &var, lo.as_ref(), hi.as_ref()) else {
        return Ok(None);
    };
    Ok(build_monotone_solution(input, var, &root_r, guards))
}

fn build_monotone_solution(
    input: &Expr,
    var: SymbolId,
    root_r: &Rat,
    guards: Vec<Constraint>,
) -> Option<(Solution, Report)> {
    let root_expr = rat_expr(root_r);
    let label = SymbolId::new(format!("{}_0", var.as_str()));
    let step = Step::conclusion(
        RuleId::new("radical_eq_isolate_square"),
        input.clone(),
        input.clone(),
        Obligation::RootIsolation { degree: 1 },
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(Expr::Symbol(label)),
        formula: None,
        var: None,
        chain: vec![root_expr.clone()],
        confidence: Confidence::Proved,
    }]));
    let mut domain = Domain::real();
    for g in guards {
        domain.insert(g);
    }
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::RadicalEqIsolateSquare,
        target_vars: vec![var],
        steps: vec![step],
        answer: Answer::RootSet {
            roots: vec![Root {
                expr: root_expr,
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        },
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn search_rational_root(
    diff: &Expr,
    var: &SymbolId,
    lo: Option<&Rat>,
    hi: Option<&Rat>,
) -> Option<Rat> {
    let mut cands: Vec<Rat> = (-12..=12).map(Rat::from_i64).collect();
    for den in [2_i64, 3, 4] {
        for num in -9..=9 {
            if let Ok(r) = Rat::new(Int::from_i64(num), Int::from_i64(den)) {
                cands.push(r);
            }
        }
    }
    for r in cands {
        if lo.is_some_and(|l| &r < l) || hi.is_some_and(|h| &r > h) {
            continue;
        }
        if eval_exact_rat_point(diff, var, &r).is_some_and(|v| v.is_zero()) {
            return Some(r);
        }
    }
    None
}

fn intrinsic_interval(
    e: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
) -> (Option<Rat>, Option<Rat>) {
    let (mut lo, mut hi) = (None, None);
    walk_bounds(e, var, &mut lo, &mut hi, guards);
    (lo, hi)
}

fn walk_bounds(
    e: &Expr,
    var: &SymbolId,
    lo: &mut Option<Rat>,
    hi: &mut Option<Rat>,
    guards: &mut Vec<Constraint>,
) {
    if let Expr::Func(FuncKind::Sqrt, args) = e
        && let [rad] = args.as_slice()
        && rad.free_symbols().contains(var)
    {
        let g = Constraint::non_negative(rad.clone());
        if !guards.contains(&g) {
            guards.push(g);
        }
        if let Ok(Some(up)) = UniPoly::from_expr(rad, var)
            && up.degree() == Some(1)
            && let Ok(root) = up.coeff(0).neg_val().checked_div(&up.coeff(1))
        {
            if up.coeff(1).is_positive() {
                if lo.as_ref().is_none_or(|prev| &root > prev) {
                    *lo = Some(root);
                }
            } else if hi.as_ref().is_none_or(|prev| &root < prev) {
                *hi = Some(root);
            }
        }
    }
    let _ = e.any_child(|c| {
        walk_bounds(c, var, lo, hi, guards);
        false
    });
}

fn combine_add(a: Mono, b: Mono) -> Option<Mono> {
    match (a, b) {
        (Mono::Const, x) | (x, Mono::Const) => Some(x),
        (Mono::Inc, Mono::Inc) => Some(Mono::Inc),
        (Mono::Dec, Mono::Dec) => Some(Mono::Dec),
        _ => None,
    }
}

fn flip_mono(m: Mono) -> Mono {
    match m {
        Mono::Const => Mono::Const,
        Mono::Inc => Mono::Dec,
        Mono::Dec => Mono::Inc,
    }
}

fn mono_dir(e: &Expr, var: &SymbolId, lo: Option<&Rat>, hi: Option<&Rat>) -> Option<Mono> {
    if !e.free_symbols().contains(var) {
        return Some(Mono::Const);
    }
    match e {
        Expr::Symbol(s) if s == var => Some(Mono::Inc),
        Expr::Add(xs) => xs.iter().try_fold(Mono::Const, |acc, x| {
            combine_add(acc, mono_dir(x, var, lo, hi)?)
        }),
        Expr::Mul(xs) => {
            let mut coeff = Rat::one();
            let mut var_item: Option<&Expr> = None;
            for x in xs {
                if let Some(r) = super::exp_subst_common::eval_const_rat(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if var_item.is_none() {
                    var_item = Some(x);
                } else {
                    return None;
                }
            }
            if coeff.is_zero() {
                return Some(Mono::Const);
            }
            let inner = mono_dir(var_item?, var, lo, hi)?;
            Some(if coeff.is_positive() {
                inner
            } else {
                flip_mono(inner)
            })
        }
        Expr::Pow(b, exp) => {
            if let Expr::Int(k) = exp.as_ref()
                && let Some(ki) = k.to_i64()
                && ki > 0
                && ki % 2 != 0
            {
                return mono_dir(b, var, lo, hi);
            }
            if let Some(br) = super::exp_subst_common::eval_const_rat(b)
                && br.is_positive()
                && !br.is_one()
            {
                let em = mono_dir(exp, var, lo, hi)?;
                return Some(if br > Rat::one() { em } else { flip_mono(em) });
            }
            None
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => poly_mono_on(&args[0], var, lo, hi),
        _ => None,
    }
}

fn poly_mono_on(e: &Expr, var: &SymbolId, lo: Option<&Rat>, hi: Option<&Rat>) -> Option<Mono> {
    if let Some(m) = mono_dir(e, var, lo, hi) {
        return Some(m);
    }
    let up = UniPoly::from_expr(e, var).ok()??;
    if up.degree() != Some(2) {
        return None;
    }
    let (a, b) = (up.coeff(2), up.coeff(1));
    let two_a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    let vertex = b.neg_val().checked_div(&two_a).ok()?;
    if a.is_positive() {
        if lo.is_some_and(|l| l >= &vertex) {
            return Some(Mono::Inc);
        }
        if hi.is_some_and(|h| h <= &vertex) {
            return Some(Mono::Dec);
        }
    } else if a.is_negative() {
        if lo.is_some_and(|l| l >= &vertex) {
            return Some(Mono::Dec);
        }
        if hi.is_some_and(|h| h <= &vertex) {
            return Some(Mono::Inc);
        }
    }
    None
}

fn eval_exact_rat_point(e: &Expr, var: &SymbolId, val: &Rat) -> Option<QuadSurd> {
    match e {
        Expr::Int(n) => Some(QuadSurd::from_rat(&Rat::from_int(n.clone()))),
        Expr::Rat(r) => Some(QuadSurd::from_rat(r)),
        Expr::Symbol(s) if s == var => Some(QuadSurd::from_rat(val)),
        Expr::Add(xs) => {
            let mut acc = QuadSurd::from_rat(&Rat::zero());
            for x in xs {
                acc = acc.checked_add(&eval_exact_rat_point(x, var, val)?).ok()?;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut acc = QuadSurd::from_rat(&Rat::one());
            for x in xs {
                acc = acc.checked_mul(&eval_exact_rat_point(x, var, val)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(b, exp) => {
            let bv = eval_exact_rat_point(b, var, val)?;
            let Expr::Int(k) = exp.as_ref() else {
                return None;
            };
            let ki = k.to_i64()?;
            if bv.b().is_zero() {
                let r = bv.a();
                if r.is_zero() && ki > 0 {
                    return Some(QuadSurd::from_rat(&Rat::zero()));
                }
                if r.is_one() {
                    return Some(QuadSurd::from_rat(&Rat::one()));
                }
                if *r == Rat::from_i64(-1) {
                    return Some(QuadSurd::from_rat(&Rat::from_i64(if ki % 2 == 0 {
                        1
                    } else {
                        -1
                    })));
                }
            }
            if !(-12..=12).contains(&ki) {
                return None;
            }
            if ki >= 0 {
                bv.checked_pow(ki as u32).ok()
            } else {
                QuadSurd::from_rat(&Rat::one())
                    .checked_div(&bv.checked_pow(ki.unsigned_abs() as u32).ok()?)
                    .ok()
            }
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let inner = eval_exact_rat_point(&args[0], var, val)?;
            if !inner.b().is_zero() || inner.a().is_negative() {
                return None;
            }
            QuadSurd::from_sqrt_rat(inner.a()).ok()
        }
        _ => None,
    }
}
