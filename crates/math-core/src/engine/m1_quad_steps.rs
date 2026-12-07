//! Quadratic formula, coefficient and zero-product step details.

use crate::ast::{
    Answer, AssignRole, BranchConnector, CalcKind, CalcLine, CaseItem, CaseSplitKind, Completeness,
    Confidence, Domain, Expr, FuncKind, MethodId, Obligation, RelOp, Root, RuleId, Step,
    StepDetail, StepKind, SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::kernels::KernelOutcome;
use super::m1_quad::{self, monic, one, step};
use super::plan;
use super::poly_extract::rat_expr;

pub(super) fn root_set(mut roots: Vec<Root>) -> Answer {
    roots.sort_by(|left, right| left.expr.cmp(&right.expr));
    Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }
}

pub(super) fn zero_product(
    current: &Expr,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(roots) = m1_quad::rational_roots(a, b, c)? else {
        return Ok(None);
    };
    let items = roots.iter().map(|(root, _)| branch(var, root)).collect();
    let multiplicity = roots.iter().map(|(_, value)| *value).collect();
    let answer = root_set(
        roots
            .iter()
            .map(|(root, value)| Root {
                expr: rat_expr(root),
                multiplicity: *value,
            })
            .collect(),
    );
    let detail = StepDetail::CaseSplit {
        kind: CaseSplitKind::ZeroProduct {
            multiplicities: multiplicity,
        },
        connector: BranchConnector::Or,
        items,
    };
    Ok(Some(one(
        step(
            "quad_zero_product",
            current.clone(),
            StepKind::Conclusion,
            Obligation::RootIsolation { degree: 2 },
            Vec::new(),
            Some(detail),
        ),
        Some(answer),
    )))
}

fn branch(var: &SymbolId, root: &Rat) -> CaseItem {
    let factor = Expr::rel(RelOp::Eq, m1_quad::linear_factor(var, root), Expr::int(0));
    let value = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), rat_expr(root));
    let answer = Answer::RootSet {
        roots: vec![Root {
            expr: rat_expr(root),
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    };
    let solve = Step::conclusion(
        RuleId::new("linear_isolate"),
        factor.clone(),
        value,
        Obligation::RootIsolation { degree: 1 },
        Confidence::Proved,
        vec![rat_expr(root)],
    );
    CaseItem::Branch {
        guard: None,
        subproof: Box::new(SubProof {
            role: SubProofRole::FactorBranch,
            problem: factor,
            method: MethodId::LinearStandard,
            target_vars: vec![var.clone()],
            domain: Domain::real(),
            steps: vec![solve],
            answer,
            confidence: Confidence::Proved,
        }),
    }
}

fn coefficient_line(role: AssignRole, sym: &SymbolId, value: &Rat) -> CalcLine {
    CalcLine {
        kind: CalcKind::Assign { role },
        lhs: Some(Expr::Symbol(sym.clone())),
        var: None,
        formula: None,
        chain: vec![rat_expr(value)],
        confidence: Confidence::Proved,
    }
}

pub(super) fn calc_line(lhs: Option<Expr>, chain: Vec<Expr>) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs,
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}

pub(super) fn identify(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (a, b, c) = if method == MethodId::QuadraticFormula {
        (a.clone(), b.clone(), c.clone())
    } else {
        monic(a, b, c)?
    };
    let Some(syms) = meta_fixed(current, problem, a_symbols(), 3) else {
        return Ok(None);
    };
    let (a_sym, b_sym, c_sym) = (&syms[0], &syms[1], &syms[2]);
    let detail = StepDetail::Calculations(vec![
        coefficient_line(AssignRole::PolyCoeff { degree: 2 }, a_sym, &a),
        coefficient_line(AssignRole::PolyCoeff { degree: 1 }, b_sym, &b),
        coefficient_line(AssignRole::PolyCoeff { degree: 0 }, c_sym, &c),
    ]);
    Ok(Some(one(
        step(
            "quad_identify_coeffs",
            current.clone(),
            StepKind::Conclusion,
            Obligation::EqAddSub,
            vec![rat_expr(&a), rat_expr(&b), rat_expr(&c)],
            Some(detail),
        ),
        None,
    )))
}

fn a_symbols() -> &'static [&'static str] {
    &["a", "b", "c", "A", "B", "C", "c_2", "c_1", "c_0"]
}

pub(super) fn meta_symbols(
    current: &Expr,
    problem: &Expr,
    candidates: &'static [&'static str],
    count: usize,
) -> Vec<SymbolId> {
    let mut reserved = problem.free_symbols();
    reserved.extend(current.free_symbols());
    let mut picked = Vec::new();
    for name in candidates {
        let symbol = SymbolId::new(*name);
        if !reserved.contains(&symbol) {
            reserved.insert(symbol.clone());
            picked.push(symbol);
        }
        if picked.len() == count {
            break;
        }
    }
    picked
}

pub(super) fn root_meta_symbols(current: &Expr, problem: &Expr, var: &SymbolId) -> Vec<SymbolId> {
    let mut reserved = problem.free_symbols();
    reserved.extend(current.free_symbols());
    let base = var.as_str();
    [
        format!("{base}_1"),
        format!("{base}_2"),
        "r_1".into(),
        "r_2".into(),
    ]
    .into_iter()
    .map(SymbolId::new)
    .filter(|sym| !reserved.contains(sym))
    .take(2)
    .collect()
}

pub(super) fn discriminant(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    let value = plan::discriminant(&a, &b, &c)?;
    let Some(syms) = meta_fixed(current, problem, a_symbols(), 3) else {
        return Ok(None);
    };
    let (a_sym, b_sym, c_sym) = (&syms[0], &syms[1], &syms[2]);
    let Some(d_sym) = meta_symbols(current, problem, &["D", "Delta", "disc"], 1).pop() else {
        return Ok(None);
    };
    let formula = Expr::add(vec![
        Expr::pow(Expr::Symbol(b_sym.clone()), Expr::int(2)),
        Expr::mul(vec![
            Expr::int(-4),
            Expr::Symbol(a_sym.clone()),
            Expr::Symbol(c_sym.clone()),
        ]),
    ]);
    let line = calc_line(Some(Expr::Symbol(d_sym)), vec![formula, rat_expr(&value)]);
    Ok(Some(one(
        step(
            "quad_discriminant",
            current.clone(),
            StepKind::Conclusion,
            Obligation::EqAddSub,
            vec![rat_expr(&value)],
            Some(StepDetail::Calculations(vec![line])),
        ),
        None,
    )))
}

pub(super) fn formula(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    let discriminant = plan::discriminant(&a, &b, &c)?;
    if discriminant.is_negative() {
        return Ok(Some(one(
            step(
                "quad_no_real_roots",
                current.clone(),
                StepKind::Conclusion,
                Obligation::NoSolutionProof,
                Vec::new(),
                None,
            ),
            Some(Answer::NoSolution {
                base_set: crate::ast::BaseSet::Real,
            }),
        )));
    }
    let roots = plan::quadratic_roots(&a, &b, &discriminant)?;
    let Some((answer, lines)) = root_answer(current, problem, var, &roots) else {
        return Ok(None);
    };
    let rule = if roots.len() == 1 {
        "quad_formula_double_root"
    } else {
        "quad_formula_two_real"
    };
    Ok(Some(one(
        step(
            rule,
            current.clone(),
            StepKind::Conclusion,
            Obligation::RootIsolation { degree: 2 },
            roots.iter().map(|(root, _)| root.to_expr()).collect(),
            Some(StepDetail::Calculations(lines)),
        ),
        Some(answer),
    )))
}

fn root_answer(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    roots: &[(QuadSurd, u8)],
) -> Option<(Answer, Vec<CalcLine>)> {
    let syms = meta_fixed(current, problem, a_symbols(), 2)?;
    let (a_sym, b_sym) = (&syms[0], &syms[1]);
    let d_sym = meta_symbols(current, problem, &["D", "Delta", "disc"], 1).pop()?;
    let x_syms = root_meta_symbols(current, problem, var);
    let mut lines = Vec::new();
    let mut answer_roots = Vec::new();
    for (index, (root, multiplicity)) in roots.iter().enumerate() {
        let sign = if index == 0 { 1 } else { -1 };
        lines.push(calc_line(
            x_syms.get(index).cloned().map(Expr::Symbol),
            vec![radical_formula(a_sym, b_sym, &d_sym, sign), root.to_expr()],
        ));
        answer_roots.push(Root {
            expr: root.to_expr(),
            multiplicity: *multiplicity,
        });
    }
    Some((root_set(answer_roots), lines))
}

fn radical_formula(a_sym: &SymbolId, b_sym: &SymbolId, d_sym: &SymbolId, sign: i64) -> Expr {
    let sqrt = Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(d_sym.clone())]);
    let numerator = Expr::add(vec![
        Expr::mul(vec![Expr::int(-1), Expr::Symbol(b_sym.clone())]),
        Expr::mul(vec![Expr::int(sign), sqrt]),
    ]);
    Expr::mul(vec![
        numerator,
        Expr::pow(
            Expr::mul(vec![Expr::int(2), Expr::Symbol(a_sym.clone())]),
            Expr::int(-1),
        ),
    ])
}

fn meta_fixed(
    current: &Expr,
    problem: &Expr,
    candidates: &'static [&'static str],
    count: usize,
) -> Option<Vec<SymbolId>> {
    let picked = meta_symbols(current, problem, candidates, count);
    (picked.len() == count).then_some(picked)
}
