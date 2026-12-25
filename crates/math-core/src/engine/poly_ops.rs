//! Exact algebraic operators: `poly_deg`, `poly_rem`, `chain_eq`, and `set_eq`.
//!
//! Each route produces concise, deterministic steps verified independently by
//! `verify::poly_ops_verify` and `verify::system_verify`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, CalcKind, CalcLine, Completeness, Confidence, Domain, Expr, MethodId,
    Obligation, Opts, RelOp, Report, RuleId, Solution, Step, StepDetail, StepKind, SymbolId,
    Unsupported, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::{MultiPoly, UniPoly};
use crate::verify::verify;

use super::poly_extract::rat_expr;

/// True when `input` is a `poly_deg`, `poly_rem`, `chain_eq`, or `set_eq` call.
pub(crate) fn is_poly_op(input: &Expr) -> bool {
    matches!(
        input,
        Expr::FuncCall { name, order: 0, .. }
            if matches!(name.as_str(), "poly_deg" | "poly_rem" | "chain_eq" | "set_eq")
    )
}

/// Dispatches `poly_deg`, `poly_rem`, `chain_eq`, or `set_eq` and verifies via TCB.
pub(crate) fn solve_poly_op(input: &Expr, opts: &Opts) -> Result<(Solution, Report), Unsupported> {
    let Expr::FuncCall { name, args, .. } = input else {
        return Err(Unsupported::OutOfScope("invalid_poly_op"));
    };
    let solution = match name.as_str() {
        "poly_deg" => solve_poly_deg(input, args)?,
        "poly_rem" => solve_poly_rem(input, args)?,
        "chain_eq" => solve_chain_eq(input, args)?,
        "set_eq" => solve_set_eq(input, args, opts)?,
        _ => return Err(Unsupported::OutOfScope("invalid_poly_op")),
    };
    let report = verify(&solution);
    if !report.passed() {
        let failure = report
            .step_reports
            .iter()
            .find_map(|sr| sr.failure.clone())
            .or_else(|| report.cross_step_failures.first().cloned())
            .unwrap_or(VerifyFailure::NumberTheoryMismatch);
        let rule = solution
            .steps
            .last()
            .map_or_else(|| RuleId::new("poly_op"), |s| s.rule.clone());
        return Err(Unsupported::VerificationFailed { rule, failure });
    }
    Ok((solution, report))
}

fn solve_poly_deg(input: &Expr, args: &[Expr]) -> Result<Solution, Unsupported> {
    if args.is_empty() {
        return Err(Unsupported::OutOfScope("invalid_poly_deg"));
    }
    let Some(poly) = MultiPoly::from_expr(&args[0])? else {
        return Err(Unsupported::OutOfScope("poly_deg_not_polynomial"));
    };
    if poly.is_zero() {
        return Err(Unsupported::OutOfScope("zero_polynomial_degree"));
    }
    let answer_expr = if args.len() == 1 {
        let deg = total_degree(&poly);
        Expr::int(i64::try_from(deg).unwrap_or(0))
    } else if args.len() == 2 {
        let Expr::Symbol(var) = &args[1] else {
            return Err(Unsupported::OutOfScope("invalid_poly_deg_var"));
        };
        let deg = var_degree(&poly, var);
        Expr::int(i64::try_from(deg).unwrap_or(0))
    } else {
        let mut row = Vec::with_capacity(args.len() - 1);
        for v in &args[1..] {
            let Expr::Symbol(var) = v else {
                return Err(Unsupported::OutOfScope("invalid_poly_deg_var"));
            };
            let deg = var_degree(&poly, var);
            row.push(Expr::int(i64::try_from(deg).unwrap_or(0)));
        }
        Expr::Matrix(vec![row])
    };
    let step = Step {
        rule: RuleId::new("poly_deg_eval"),
        before: input.clone(),
        after: answer_expr.clone(),
        kind: StepKind::Conclusion,
        obligation: Obligation::NumberTheoryCheck,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail: None,
        substeps: Vec::new(),
    };
    Ok(Solution {
        problem: input.clone(),
        method: MethodId::PolyStandard,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(answer_expr),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 1,
    })
}

fn solve_poly_rem(input: &Expr, args: &[Expr]) -> Result<Solution, Unsupported> {
    let [p_expr, q_expr] = args else {
        return Err(Unsupported::OutOfScope("invalid_poly_rem"));
    };
    let mut syms = p_expr.free_symbols();
    syms.extend(q_expr.free_symbols());
    if syms.len() != 1 {
        return Err(Unsupported::OutOfScope("poly_rem_multivar"));
    }
    let Some(var) = syms.into_iter().next() else {
        return Err(Unsupported::OutOfScope("poly_rem_const"));
    };
    let Some(p) = UniPoly::from_expr(p_expr, &var)? else {
        return Err(Unsupported::OutOfScope("poly_rem_not_poly"));
    };
    let Some(q) = UniPoly::from_expr(q_expr, &var)? else {
        return Err(Unsupported::OutOfScope("poly_rem_not_poly"));
    };
    if q.is_zero() {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    let (quot, rem) = p.checked_div_rem(&q)?;
    let rem_expr = rem.to_expr(&var);
    let identity = Expr::rel(
        RelOp::Eq,
        p_expr.clone(),
        Expr::add(vec![
            Expr::mul(vec![q_expr.clone(), quot.to_expr(&var)]),
            rem_expr.clone(),
        ]),
    );
    let step = Step {
        rule: RuleId::new("poly_rem_eval"),
        before: input.clone(),
        after: rem_expr.clone(),
        kind: StepKind::Conclusion,
        obligation: Obligation::NumberTheoryCheck,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail: Some(StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: None,
            var: None,
            formula: None,
            chain: vec![identity],
            confidence: Confidence::Proved,
        }])),
        substeps: Vec::new(),
    };
    Ok(Solution {
        problem: input.clone(),
        method: MethodId::PolyStandard,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(rem_expr),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 1,
    })
}

fn solve_chain_eq(input: &Expr, args: &[Expr]) -> Result<Solution, Unsupported> {
    if let Some(sol) = super::alg_systems_v43::try_solve_geom_chain(input, args)? {
        return Ok(sol);
    }
    if !(3..=13).contains(&args.len()) {
        return Err(Unsupported::OutOfScope("chain_eq_size"));
    }
    let vars: Vec<SymbolId> = args
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let n_eq = args.len() - 1;
    if vars.is_empty() || vars.len() != n_eq || vars.len() > 12 {
        return Err(Unsupported::OutOfScope("chain_eq_not_square"));
    }
    let mut mat = Vec::with_capacity(n_eq);
    let mut rhs = Vec::with_capacity(n_eq);
    for pair in args.windows(2) {
        let diff = Expr::add(vec![
            pair[0].clone(),
            Expr::mul(vec![Expr::int(-1), pair[1].clone()]),
        ]);
        let (row, b) = extract_rat_linear_row(&diff, &vars)?;
        mat.push(row);
        rhs.push(b);
    }
    let solved = gaussian_solve_rat(mat, rhs)?;
    Ok(build_chain_solution(input, vars, solved))
}

fn build_chain_solution(input: &Expr, vars: Vec<SymbolId>, solved: Vec<Rat>) -> Solution {
    let mut assignments = BTreeMap::new();
    let mut eq_nodes = Vec::with_capacity(vars.len());
    for (var, val) in vars.iter().zip(solved) {
        let e = rat_expr(&val);
        eq_nodes.push(Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), e.clone()));
        assignments.insert(var.clone(), e);
    }
    let step = Step {
        rule: RuleId::new("system_gaussian_rref"),
        before: input.clone(),
        after: Expr::system(eq_nodes),
        kind: StepKind::Conclusion,
        obligation: Obligation::SystemSubstitution,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail: None,
        substeps: Vec::new(),
    };
    Solution {
        problem: input.clone(),
        method: MethodId::SystemGaussian,
        target_vars: vars,
        steps: vec![step],
        answer: Answer::SystemSolution {
            assignments,
            free_vars: Vec::new(),
            completeness: Completeness::Complete,
        },
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 1,
    }
}

fn solve_set_eq(input: &Expr, args: &[Expr], opts: &Opts) -> Result<Solution, Unsupported> {
    if args.len() < 4 {
        return Err(Unsupported::OutOfScope("invalid_set_eq"));
    }
    let Expr::Symbol(var) = &args[0] else {
        return Err(Unsupported::OutOfScope("invalid_set_eq_var"));
    };
    let eq = Expr::rel(RelOp::Eq, args[1].clone(), args[2].clone());
    let claimed = &args[3..];
    let solve_opts = opts.clone().with_target_var(var.clone());
    let (eq_sol, _) = super::api::solve_inner(&eq, &solve_opts)?;
    let actual_roots: Vec<Expr> = match eq_sol.answer {
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } => roots.into_iter().map(|r| r.expr).collect(),
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Vec::new(),
        _ => return Err(Unsupported::OutOfScope("set_eq_unsolved")),
    };
    let matches = sets_equal_exact(claimed, &actual_roots);
    let left_set = Expr::Matrix(vec![claimed.to_vec()]);
    let right_set = Expr::Matrix(vec![actual_roots]);
    let rel = Expr::rel(
        if matches { RelOp::Eq } else { RelOp::Neq },
        left_set,
        right_set,
    );
    let step = Step {
        rule: RuleId::new("root_set_check"),
        before: input.clone(),
        after: rel.clone(),
        kind: StepKind::Conclusion,
        obligation: Obligation::NumberTheoryCheck,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail: Some(StepDetail::Calculations(vec![CalcLine {
            kind: CalcKind::ExprChain,
            lhs: None,
            var: None,
            formula: None,
            chain: vec![rel.clone()],
            confidence: Confidence::Proved,
        }])),
        substeps: Vec::new(),
    };
    Ok(Solution {
        problem: input.clone(),
        method: MethodId::PolyStandard,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(rel),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 1,
    })
}

fn sets_equal_exact(a: &[Expr], b: &[Expr]) -> bool {
    let dedup_a = dedup_exprs(a);
    let dedup_b = dedup_exprs(b);
    dedup_a.len() == dedup_b.len()
        && dedup_a.iter().all(|x| {
            dedup_b
                .iter()
                .any(|y| crate::verify::trans_const_eq_holds(x, y))
        })
}

fn dedup_exprs(xs: &[Expr]) -> Vec<Expr> {
    let mut out: Vec<Expr> = Vec::new();
    for x in xs {
        if !out
            .iter()
            .any(|prev| crate::verify::trans_const_eq_holds(prev, x))
        {
            out.push(x.clone());
        }
    }
    out
}

fn total_degree(poly: &MultiPoly) -> usize {
    poly.terms()
        .keys()
        .map(|m| m.values().map(|&e| usize::try_from(e).unwrap_or(0)).sum())
        .max()
        .unwrap_or(0)
}

fn var_degree(poly: &MultiPoly, var: &SymbolId) -> usize {
    poly.terms()
        .keys()
        .map(|m| usize::try_from(m.get(var).copied().unwrap_or(0)).unwrap_or(0))
        .max()
        .unwrap_or(0)
}

fn extract_rat_linear_row(diff: &Expr, vars: &[SymbolId]) -> Result<(Vec<Rat>, Rat), Unsupported> {
    let Some(poly) = MultiPoly::from_expr(diff)? else {
        return Err(Unsupported::OutOfScope("chain_eq_nonlinear"));
    };
    let mut row = vec![Rat::zero(); vars.len()];
    let mut constant = Rat::zero();
    for (mono, coeff) in poly.terms() {
        if mono.is_empty() {
            constant = constant
                .checked_add(coeff)
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
            continue;
        }
        if mono.len() != 1 {
            return Err(Unsupported::OutOfScope("chain_eq_nonlinear"));
        }
        let Some((sym, &exp)) = mono.iter().next() else {
            return Err(Unsupported::OutOfScope("chain_eq_nonlinear"));
        };
        if exp != 1 {
            return Err(Unsupported::OutOfScope("chain_eq_nonlinear"));
        }
        let Some(col) = vars.iter().position(|v| v == sym) else {
            return Err(Unsupported::OutOfScope("chain_eq_unknown_var"));
        };
        row[col] = row[col]
            .checked_add(coeff)
            .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    }
    let _ = BTreeSet::<SymbolId>::new();
    Ok((row, constant.neg_val()))
}

fn gaussian_solve_rat(mut a: Vec<Vec<Rat>>, mut b: Vec<Rat>) -> Result<Vec<Rat>, Unsupported> {
    let n = a.len();
    for col in 0..n {
        let Some(piv) = (col..n).find(|&r| !a[r][col].is_zero()) else {
            return Err(Unsupported::OutOfScope("chain_eq_singular"));
        };
        a.swap(col, piv);
        b.swap(col, piv);
        let pivot_val = a[col][col].clone();
        for cell in a[col].iter_mut().take(n).skip(col) {
            *cell = cell
                .checked_div(&pivot_val)
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
        }
        b[col] = b[col]
            .checked_div(&pivot_val)
            .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
        for r in 0..n {
            if r == col || a[r][col].is_zero() {
                continue;
            }
            let factor = a[r][col].clone();
            for c in col..n {
                let prod = factor
                    .checked_mul(&a[col][c])
                    .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
                a[r][c] = a[r][c]
                    .checked_sub(&prod)
                    .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
            }
            let b_prod = factor
                .checked_mul(&b[col])
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
            b[r] = b[r]
                .checked_sub(&b_prod)
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
        }
    }
    Ok(b)
}
