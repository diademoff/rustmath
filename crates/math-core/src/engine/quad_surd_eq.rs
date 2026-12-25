//! Quadratic equations with irrational `QuadSurd` coefficients (`a*x^2 + b*x + c = 0`,
//! e.g., `x^2 - 3*sqrt(2)*x + 4 = 0`, `x^2 + 2*(1 + sqrt(8))*x + 8*sqrt(2) = 0`).
//!
//! Uses exact arithmetic in `Q(sqrt(d))` with exact square-root denesting for `sqrt(D)`
//! and delegates all verification to the independent `verify` TCB (`RootIsolation` /
//! `NoSolutionProof`).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, CalcKind, CalcLine, Completeness, Confidence, Domain, Expr, MethodId,
    Obligation, Opts, RelOp, Report, Root, RuleId, Solution, Step, StepDetail, SymbolId,
    Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::verify::verify;

/// Attempts to solve a univariate quadratic equation whose coefficients lie in `Q(sqrt(d))`.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, left, right) = input else {
        return Ok(None);
    };
    let syms = input.free_symbols();
    if syms.len() != 1 {
        return Ok(None);
    }
    let Some(var) = opts
        .target_var()
        .cloned()
        .or_else(|| syms.into_iter().next())
    else {
        return Ok(None);
    };
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    let Some(coeffs) = extract_surd_poly(&residual, &var) else {
        return Ok(None);
    };
    let max_deg = coeffs.keys().next_back().copied().unwrap_or(0);
    if max_deg != 2 {
        return Ok(None);
    }
    let zero = QuadSurd::from_rat(&Rat::zero());
    let a = coeffs.get(&2).cloned().unwrap_or_else(|| zero.clone());
    let b = coeffs.get(&1).cloned().unwrap_or_else(|| zero.clone());
    let c = coeffs.get(&0).cloned().unwrap_or(zero);
    if a.is_zero() || (a.b().is_zero() && b.b().is_zero() && c.b().is_zero()) {
        return Ok(None);
    }
    solve_surd_quadratic(input, &var, &a, &b, &c)
}

fn solve_surd_quadratic(
    input: &Expr,
    var: &SymbolId,
    a: &QuadSurd,
    b: &QuadSurd,
    c: &QuadSurd,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some(disc) = compute_discriminant(a, b, c) else {
        return Ok(None);
    };
    let Ok(sign) = disc.sign_real() else {
        return Ok(None);
    };
    let std_eq = build_standard_eq(var, a, b, c)?;
    let mut steps = Vec::new();
    let mut cur = input.clone();
    if std_eq != cur
        && !crate::verify::is_no_op(&cur, &std_eq)
        && crate::display_ast::expr_to_display(&cur) != crate::display_ast::expr_to_display(&std_eq)
    {
        steps.push(Step::transform(
            RuleId::new("quad_standard_form"),
            cur,
            std_eq.clone(),
            Obligation::EqAddSub,
            Confidence::Proved,
            Vec::new(),
        ));
        cur = std_eq;
    }
    let Some((answer, obligation, final_expr)) = build_quad_outcome(var, a, b, &disc, sign, &cur)?
    else {
        return Ok(None);
    };
    steps.push(final_quad_step(
        var, &disc, &answer, obligation, cur, final_expr,
    ));
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::QuadraticFormula,
        target_vars: vec![var.clone()],
        steps,
        answer,
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    if !report.passed() {
        return Ok(None);
    }
    Ok(Some((solution, report)))
}

fn compute_discriminant(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<QuadSurd> {
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let b_sq = b.checked_mul(b).ok()?;
    let ac4 = four.checked_mul(a).ok()?.checked_mul(c).ok()?;
    b_sq.checked_sub(&ac4).ok()
}

fn build_quad_outcome(
    var: &SymbolId,
    a: &QuadSurd,
    b: &QuadSurd,
    disc: &QuadSurd,
    sign: Ordering,
    cur: &Expr,
) -> Result<Option<(Answer, Obligation, Expr)>, Unsupported> {
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    match sign {
        Ordering::Less => Ok(Some((
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
            cur.clone(),
        ))),
        Ordering::Equal => {
            let neg_b = QuadSurd::from_rat(&Rat::zero()).checked_sub(b)?;
            let root = neg_b.checked_div(&two.checked_mul(a)?)?;
            let r_expr = canon(&root.to_expr())?;
            let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), r_expr.clone());
            Ok(Some((
                Answer::RootSet {
                    roots: vec![Root {
                        expr: r_expr,
                        multiplicity: 2,
                    }],
                    completeness: Completeness::Complete,
                },
                Obligation::RootIsolation { degree: 2 },
                after,
            )))
        }
        Ordering::Greater => {
            let Some(sqrt_d) = sqrt_quad_surd(disc) else {
                return Ok(None);
            };
            let neg_b = QuadSurd::from_rat(&Rat::zero()).checked_sub(b)?;
            let denom = two.checked_mul(a)?;
            let r1 = neg_b.checked_sub(&sqrt_d)?.checked_div(&denom)?;
            let r2 = neg_b.checked_add(&sqrt_d)?.checked_div(&denom)?;
            let mut roots = vec![
                Root {
                    expr: canon(&r1.to_expr())?,
                    multiplicity: 1,
                },
                Root {
                    expr: canon(&r2.to_expr())?,
                    multiplicity: 1,
                },
            ];
            roots.sort_by(|x, y| x.expr.cmp(&y.expr));
            Ok(Some((
                Answer::RootSet {
                    roots,
                    completeness: Completeness::Complete,
                },
                Obligation::RootIsolation { degree: 2 },
                cur.clone(),
            )))
        }
    }
}

fn final_quad_step(
    var: &SymbolId,
    disc: &QuadSurd,
    answer: &Answer,
    obligation: Obligation,
    cur: Expr,
    final_expr: Expr,
) -> Step {
    if matches!(answer, Answer::NoSolution { .. }) {
        Step::conclusion(
            RuleId::new("quad_no_real_roots"),
            cur,
            final_expr,
            obligation,
            Confidence::Proved,
            Vec::new(),
        )
    } else {
        let rule_name = match answer {
            Answer::RootSet { roots, .. } if roots.len() == 1 => "quad_formula_double_root",
            _ => "quad_formula_two_real",
        };
        let detail = quad_calc_detail(var, disc, answer);
        let step = if matches!(obligation, Obligation::RootIsolation { .. }) && final_expr != cur {
            Step::transform(
                RuleId::new(rule_name),
                cur,
                final_expr,
                obligation,
                Confidence::Proved,
                Vec::new(),
            )
        } else {
            Step::conclusion(
                RuleId::new(rule_name),
                cur,
                final_expr,
                obligation,
                Confidence::Proved,
                Vec::new(),
            )
        };
        step.with_detail(detail)
    }
}

fn quad_calc_detail(var: &SymbolId, disc: &QuadSurd, answer: &Answer) -> StepDetail {
    let d_sym = if var.as_str() == "D" {
        SymbolId::new("Delta")
    } else {
        SymbolId::new("D")
    };
    let mut lines = vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(Expr::Symbol(d_sym)),
        formula: None,
        var: None,
        chain: vec![disc.to_expr()],
        confidence: Confidence::Proved,
    }];
    if let Answer::RootSet { roots, .. } = answer {
        for (i, rt) in roots.iter().enumerate() {
            let name = if roots.len() == 1 {
                format!("{}_0", var.as_str())
            } else {
                format!("{}_{}", var.as_str(), i + 1)
            };
            lines.push(CalcLine {
                kind: CalcKind::ExprChain,
                lhs: Some(Expr::Symbol(SymbolId::new(name))),
                formula: None,
                var: None,
                chain: vec![rt.expr.clone()],
                confidence: Confidence::Proved,
            });
        }
    }
    StepDetail::Calculations(lines)
}

fn build_standard_eq(
    var: &SymbolId,
    a: &QuadSurd,
    b: &QuadSurd,
    c: &QuadSurd,
) -> Result<Expr, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let mut terms = vec![Expr::mul(vec![
        a.to_expr(),
        Expr::pow(x.clone(), Expr::int(2)),
    ])];
    if !b.is_zero() {
        terms.push(Expr::mul(vec![b.to_expr(), x]));
    }
    if !c.is_zero() {
        terms.push(c.to_expr());
    }
    let lhs = canon(&Expr::add(terms))?;
    Ok(Expr::rel(RelOp::Eq, lhs, Expr::int(0)))
}

/// Computes `sqrt(p + q*sqrt(d))` in `Q(sqrt(d))` when exact or denestable.
fn sqrt_quad_surd(val: &QuadSurd) -> Option<QuadSurd> {
    if val.b().is_zero() {
        return QuadSurd::from_sqrt_rat(val.a()).ok();
    }
    // Denest `p + q*sqrt(d)`: need `s = sqrt(p^2 - q^2*d)` rational so
    // `sqrt(p + q*sqrt(d)) = sqrt((p+s)/2) + sign(q)*sqrt((p-s)/2)`.
    let p = val.a();
    let q = val.b();
    let d_rat = Rat::from_int(val.d().clone());
    let norm = p
        .checked_mul(p)
        .ok()?
        .checked_sub(&q.checked_mul(q).ok()?.checked_mul(&d_rat).ok()?)
        .ok()?;
    if norm.is_negative() {
        return None;
    }
    let s_surd = QuadSurd::from_sqrt_rat(&norm).ok()?;
    if !s_surd.b().is_zero() {
        return None;
    }
    let s = s_surd.a();
    let two = Rat::from_i64(2);
    let u = p.checked_add(s).ok()?.checked_div(&two).ok()?;
    let v = p.checked_sub(s).ok()?.checked_div(&two).ok()?;
    if u.is_negative() || v.is_negative() {
        return None;
    }
    let su = QuadSurd::from_sqrt_rat(&u).ok()?;
    let sv = QuadSurd::from_sqrt_rat(&v).ok()?;
    if q.is_negative() {
        su.checked_sub(&sv).ok()
    } else {
        su.checked_add(&sv).ok()
    }
}

/// Extracts univariate polynomial coefficients in `Q(sqrt(d))` up to degree 2.
fn extract_surd_poly(expr: &Expr, var: &SymbolId) -> Option<BTreeMap<u32, QuadSurd>> {
    if !expr.free_symbols().contains(var) {
        let c = canon(expr).ok()?;
        let s = QuadSurd::try_from_expr(&c).ok()??;
        let mut map = BTreeMap::new();
        if !s.is_zero() {
            map.insert(0, s);
        }
        return Some(map);
    }
    match expr {
        Expr::Symbol(sym) if sym == var => {
            let mut map = BTreeMap::new();
            map.insert(1, QuadSurd::from_rat(&Rat::one()));
            Some(map)
        }
        Expr::Add(items) => {
            let mut acc: BTreeMap<u32, QuadSurd> = BTreeMap::new();
            for item in items {
                let sub = extract_surd_poly(item, var)?;
                for (deg, coeff) in sub {
                    let next = match acc.get(&deg) {
                        Some(prev) => prev.checked_add(&coeff).ok()?,
                        None => coeff,
                    };
                    if next.is_zero() {
                        acc.remove(&deg);
                    } else {
                        acc.insert(deg, next);
                    }
                }
            }
            Some(acc)
        }
        Expr::Mul(items) => {
            let mut acc = BTreeMap::new();
            acc.insert(0, QuadSurd::from_rat(&Rat::one()));
            for item in items {
                let sub = extract_surd_poly(item, var)?;
                acc = mul_surd_poly(&acc, &sub)?;
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => {
            let Expr::Int(n) = exp.as_ref() else {
                return None;
            };
            let p = n.to_i64().filter(|&v| (0..=2).contains(&v))?;
            let sub = extract_surd_poly(base, var)?;
            let mut acc = BTreeMap::new();
            acc.insert(0, QuadSurd::from_rat(&Rat::one()));
            for _ in 0..p {
                acc = mul_surd_poly(&acc, &sub)?;
            }
            Some(acc)
        }
        _ => None,
    }
}

fn mul_surd_poly(
    a: &BTreeMap<u32, QuadSurd>,
    b: &BTreeMap<u32, QuadSurd>,
) -> Option<BTreeMap<u32, QuadSurd>> {
    let mut out: BTreeMap<u32, QuadSurd> = BTreeMap::new();
    for (&da, ca) in a {
        for (&db, cb) in b {
            let deg = da.checked_add(db)?;
            if deg > 2 {
                return None;
            }
            let prod = ca.checked_mul(cb).ok()?;
            let next = match out.get(&deg) {
                Some(prev) => prev.checked_add(&prod).ok()?,
                None => prod,
            };
            if next.is_zero() {
                out.remove(&deg);
            } else {
                out.insert(deg, next);
            }
        }
    }
    Some(out)
}
