//! Vieta and completing-the-square quadratic step details.

use crate::ast::{
    Answer, AssignRole, CalcKind, CalcLine, Confidence, Expr, FuncKind, Obligation, RelOp, Root,
    StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::kernels::KernelOutcome;
use super::m1_quad::{self, div, monic, one, step};
use super::m1_quad_steps::{calc_line, meta_symbols, root_meta_symbols, root_set};
use super::plan;
use super::poly_extract::{self, rat_expr};

pub(super) fn vieta(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    // Vieta's rational-root plan only applies when exact rational roots exist.
    if m1_quad::rational_roots(a, b, c)?.is_none() {
        return Ok(None);
    }
    let (nb, nc) = (div(b, a)?, div(c, a)?);
    let syms = meta_symbols(current, problem, a_symbols(), 3);
    let (Some(a_sym), Some(b_sym), Some(c_sym)) = (syms.first(), syms.get(1), syms.get(2)) else {
        return Ok(None);
    };
    let x_syms = root_meta_symbols(current, problem, var);
    let (Some(x1), Some(x2)) = (x_syms.first(), x_syms.get(1)) else {
        return Ok(None);
    };
    let detail = StepDetail::Calculations(vec![
        assign(
            AssignRole::VietaSum,
            Expr::add(vec![Expr::Symbol(x1.clone()), Expr::Symbol(x2.clone())]),
            vec![neg_over(a_sym, b_sym), rat_expr(&nb.neg_val())],
        ),
        assign(
            AssignRole::VietaProduct,
            Expr::mul(vec![Expr::Symbol(x1.clone()), Expr::Symbol(x2.clone())]),
            vec![
                Expr::mul(vec![
                    Expr::Symbol(c_sym.clone()),
                    Expr::pow(Expr::Symbol(a_sym.clone()), Expr::int(-1)),
                ]),
                rat_expr(&nc),
            ],
        ),
    ]);
    let roots = quad_surd_roots(a, b, c)?;
    Ok(Some(one(
        step(
            "quad_vieta_monic",
            current.clone(),
            StepKind::Conclusion,
            Obligation::RootIsolation { degree: 2 },
            Vec::new(),
            Some(detail),
        ),
        Some(surd_root_set(&roots)),
    )))
}

fn assign(role: AssignRole, lhs: Expr, chain: Vec<Expr>) -> CalcLine {
    CalcLine {
        kind: CalcKind::Assign { role },
        lhs: Some(lhs),
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}

fn neg_over(a_sym: &SymbolId, b_sym: &SymbolId) -> Expr {
    Expr::mul(vec![
        Expr::int(-1),
        Expr::Symbol(b_sym.clone()),
        Expr::pow(Expr::Symbol(a_sym.clone()), Expr::int(-1)),
    ])
}

fn a_symbols() -> &'static [&'static str] {
    &["a", "b", "c", "A", "B", "C", "c_2", "c_1", "c_0"]
}

fn half_and_rhs(a: &Rat, b: &Rat, c: &Rat) -> Result<(Rat, Rat, Rat), Unsupported> {
    let (_, nb, nc) = monic(a, b, c)?;
    let half = div(&nb, &Rat::from_i64(2))?;
    let half_sq = half.checked_mul(&half).map_err(poly_extract::num_error)?;
    let rhs = half_sq.checked_sub(&nc).map_err(poly_extract::num_error)?;
    Ok((half, half_sq, rhs))
}

pub(super) fn complete(
    current: &Expr,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    // Completing the square operates on a monic quadratic produced by normalization.
    let Some((a_curr, _, _)) = plan::quadratic_coefficients(current, var)? else {
        return Ok(None);
    };
    if !a_curr.is_one() {
        return Ok(None);
    }
    let (half, half_sq, rhs) = half_and_rhs(a, b, c)?;
    let base = if half.is_zero() {
        Expr::Symbol(var.clone())
    } else {
        Expr::add(vec![Expr::Symbol(var.clone()), rat_expr(&half)])
    };
    let after = Expr::rel(RelOp::Eq, Expr::pow(base, Expr::int(2)), rat_expr(&rhs));
    if crate::display_ast::expr_to_display(&after) == crate::display_ast::expr_to_display(current) {
        return Ok(None);
    }
    let line = calc_line(
        None,
        vec![Expr::pow(rat_expr(&half), Expr::int(2)), rat_expr(&half_sq)],
    );
    Ok(Some(one(
        step(
            "quad_complete_square_step",
            after,
            StepKind::Transform,
            Obligation::EqAddSub,
            vec![rat_expr(&rhs)],
            Some(StepDetail::Calculations(vec![line])),
        ),
        None,
    )))
}

pub(super) fn complete_solve(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (half, _, rhs) = half_and_rhs(a, b, c)?;
    if rhs.is_negative() {
        return Ok(Some(one(
            step(
                "quad_complete_square_no_real",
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
    let (_, nb, nc) = monic(a, b, c)?;
    let roots = quad_surd_roots(&Rat::one(), &nb, &nc)?;
    let (answer, lines) = complete_lines(current, problem, var, &half, &rhs, &roots);
    Ok(Some(one(
        step(
            "quad_complete_square_solve",
            current.clone(),
            StepKind::Conclusion,
            Obligation::RootIsolation { degree: 2 },
            roots.iter().map(|(root, _)| root.to_expr()).collect(),
            Some(StepDetail::Calculations(lines)),
        ),
        Some(answer),
    )))
}

fn complete_lines(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    half: &Rat,
    rhs: &Rat,
    roots: &[(QuadSurd, u8)],
) -> (Answer, Vec<CalcLine>) {
    let x_syms = root_meta_symbols(current, problem, var);
    let sqrt = Expr::func(FuncKind::Sqrt, vec![rat_expr(rhs)]);
    let mut lines = Vec::new();
    let mut answer_roots = Vec::new();
    for (index, (root, multiplicity)) in roots.iter().enumerate() {
        let sign = if index == 0 { 1 } else { -1 };
        let formula = Expr::add(vec![
            rat_expr(&half.neg_val()),
            Expr::mul(vec![Expr::int(sign), sqrt.clone()]),
        ]);
        lines.push(calc_line(
            x_syms.get(index).cloned().map(Expr::Symbol),
            vec![formula, root.to_expr()],
        ));
        answer_roots.push(Root {
            expr: root.to_expr(),
            multiplicity: *multiplicity,
        });
    }
    (root_set(answer_roots), lines)
}

fn quad_surd_roots(a: &Rat, b: &Rat, c: &Rat) -> Result<Vec<(QuadSurd, u8)>, Unsupported> {
    let discriminant = plan::discriminant(a, b, c)?;
    plan::quadratic_roots(a, b, &discriminant)
}

fn surd_root_set(roots: &[(QuadSurd, u8)]) -> Answer {
    root_set(
        roots
            .iter()
            .map(|(root, value)| Root {
                expr: root.to_expr(),
                multiplicity: *value,
            })
            .collect(),
    )
}
