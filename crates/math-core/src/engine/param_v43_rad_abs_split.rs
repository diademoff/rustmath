//! Part A parametric radical & absolute-value case-split entrypoint,
//! task parser, and odd-root equality handler (`Answer::Conditional`).
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Completeness, Confidence, Domain, Expr, FuncKind, MethodId, Obligation, RelOp, Report,
    Root, RuleId, Solution, Step, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::crit::extract_rel_critical;
use super::ir::{EndSpec, RelAtom, SplitTask, VarDom};
use super::num::cell_samples_rat;
use super::parse::{contains_rad_or_abs, has_forbidden_ops, math_free_symbols};
use super::parse_expr::{flatten_chained_rel, parse_rad_abs_expr};
use super::parse_set::flip_op;
use super::split_build::{CellOutcome, build_conditional_solution};
use super::split_eval::{build_sym_candidates, solve_boundary_point, solve_open_cell};

/// Attempts to solve a Part A parametric radical/abs problem into `Answer::Conditional`.
pub(super) fn try_solve_split(
    input: &Expr,
    var: &SymbolId,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if !contains_rad_or_abs(input) || has_forbidden_ops(input) {
        return Ok(None);
    }
    if let Some(res) = try_odd_root_eq(input, var)? {
        return Ok(Some(res));
    }
    let Some(task) = parse_split_task(input, var) else {
        return Ok(None);
    };
    let Some((x_polys, crit)) = extract_rel_critical(&task.rel, &task.param_dom, &task.x_dom)
    else {
        return Ok(None);
    };
    if crit.len() > 14 {
        return Ok(None);
    }
    let Some(rat_crit) = extract_rational_crit(&crit) else {
        return Ok(None);
    };
    let Some(samples) = cell_samples_rat(&crit) else {
        return Ok(None);
    };
    let sym_candidates = build_sym_candidates(&x_polys, &task.x_dom);
    let mut open_cells = Vec::with_capacity(samples.len());
    for s in &samples {
        let Some(ans) = solve_open_cell(&task, &sym_candidates, s)? else {
            return Ok(None);
        };
        open_cells.push(ans);
    }
    let mut point_cells = Vec::with_capacity(crit.len());
    for c in &crit {
        let Some((ans, set)) = solve_boundary_point(&task, c)? else {
            return Ok(None);
        };
        point_cells.push(CellOutcome {
            answer: ans,
            exact_set: set,
        });
    }
    build_conditional_solution(input, &task, &rat_crit, open_cells, point_cells)
}

fn extract_rational_crit(crit: &[crate::canon::surd::QuadSurd]) -> Option<Vec<Rat>> {
    let mut out = Vec::with_capacity(crit.len());
    for c in crit {
        if !c.b().is_zero() {
            return None;
        }
        out.push(c.a().clone());
    }
    Some(out)
}

/// Parses a bare relation or assumption-guarded system for `target_var = var`.
pub(super) fn parse_split_task(input: &Expr, var: &SymbolId) -> Option<SplitTask> {
    let syms = math_free_symbols(input);
    if syms.len() != 2 || !syms.contains(var) {
        return None;
    }
    let param = syms.into_iter().find(|s| s != var)?;
    match input {
        Expr::Rel(op, l, r) => {
            if matches!(l.as_ref(), Expr::Rel(..)) || matches!(r.as_ref(), Expr::Rel(..)) {
                return None;
            }
            let lhs = parse_rad_abs_expr(l, var, &param, 0)?;
            let rhs = parse_rad_abs_expr(r, var, &param, 0)?;
            Some(SplitTask {
                var: var.clone(),
                param,
                param_dom: VarDom::all_reals(),
                x_dom: VarDom::all_reals(),
                rel: RelAtom { op: *op, lhs, rhs },
                is_eq: *op == RelOp::Eq,
            })
        }
        Expr::System(items) if items.len() >= 2 => parse_guarded_split_system(items, var, &param),
        _ => None,
    }
}

struct BoundAcc {
    lo: EndSpec,
    lo_i: bool,
    hi: EndSpec,
    hi_i: bool,
}

impl BoundAcc {
    fn all() -> Self {
        Self {
            lo: EndSpec::NegInf,
            lo_i: false,
            hi: EndSpec::PosInf,
            hi_i: false,
        }
    }

    fn apply(&mut self, op: RelOp, poly: UniPoly) -> Option<()> {
        match op {
            RelOp::Gt => {
                self.lo = EndSpec::Poly(poly);
                self.lo_i = false;
            }
            RelOp::Ge => {
                self.lo = EndSpec::Poly(poly);
                self.lo_i = true;
            }
            RelOp::Lt => {
                self.hi = EndSpec::Poly(poly);
                self.hi_i = false;
            }
            RelOp::Le => {
                self.hi = EndSpec::Poly(poly);
                self.hi_i = true;
            }
            _ => return None,
        }
        Some(())
    }

    fn into_dom(self) -> VarDom {
        VarDom::single(self.lo, self.lo_i, self.hi, self.hi_i)
    }
}

fn parse_guarded_split_system(
    items: &[Expr],
    var: &SymbolId,
    param: &SymbolId,
) -> Option<SplitTask> {
    let mut main_rel: Option<RelAtom> = None;
    let mut p_acc = BoundAcc::all();
    let mut x_acc = BoundAcc::all();
    for item in items {
        let mut parts = Vec::new();
        flatten_chained_rel(item, &mut parts);
        if parts.is_empty() {
            return None;
        }
        for (op, l, r) in parts {
            classify_split_part(
                op,
                &l,
                &r,
                var,
                param,
                &mut p_acc,
                &mut x_acc,
                &mut main_rel,
            )?;
        }
    }
    let rel = main_rel?;
    let is_eq = rel.op == RelOp::Eq;
    Some(SplitTask {
        var: var.clone(),
        param: param.clone(),
        param_dom: p_acc.into_dom(),
        x_dom: x_acc.into_dom(),
        rel,
        is_eq,
    })
}

#[allow(clippy::too_many_arguments)]
fn classify_split_part(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    p_acc: &mut BoundAcc,
    x_acc: &mut BoundAcc,
    main_rel: &mut Option<RelAtom>,
) -> Option<()> {
    let has_x = l.free_symbols().contains(var) || r.free_symbols().contains(var);
    if !has_x {
        return update_const_bound(op, l, r, param, p_acc);
    }
    if !contains_rad_or_abs(l)
        && !contains_rad_or_abs(r)
        && op != RelOp::Eq
        && update_var_bound(op, l, r, var, param, x_acc)
    {
        return Some(());
    }
    if main_rel.is_some() {
        return None;
    }
    let lhs = parse_rad_abs_expr(l, var, param, 0)?;
    let rhs = parse_rad_abs_expr(r, var, param, 0)?;
    *main_rel = Some(RelAtom { op, lhs, rhs });
    Some(())
}

fn update_const_bound(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    param: &SymbolId,
    acc: &mut BoundAcc,
) -> Option<()> {
    let diff = Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])]);
    let uni = UniPoly::from_expr(&diff, param).ok()??;
    if uni.degree() != Some(1) {
        return None;
    }
    let lead = uni.coeff(1);
    let root = uni.coeff(0).neg_val().checked_div(&lead).ok()?;
    let eff = if lead.is_negative() { flip_op(op) } else { op };
    acc.apply(eff, UniPoly::constant(root))
}

fn update_var_bound(
    op: RelOp,
    l: &Expr,
    r: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    acc: &mut BoundAcc,
) -> bool {
    let (eff, b_expr) = if l == &Expr::Symbol(var.clone()) && !r.free_symbols().contains(var) {
        (op, r)
    } else if r == &Expr::Symbol(var.clone()) && !l.free_symbols().contains(var) {
        (flip_op(op), l)
    } else {
        return false;
    };
    let Ok(Some(poly)) = UniPoly::from_expr(b_expr, param) else {
        return false;
    };
    acc.apply(eff, poly).is_some()
}

/// Handles odd-root equality `root(2k+1, x) = a^(1/(2k+1))` -> `x = a`.
fn try_odd_root_eq(
    input: &Expr,
    var: &SymbolId,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some(root_expr) = extract_odd_root_rhs(input, var) else {
        return Ok(None);
    };
    let lifted = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root_expr.clone());
    let answer = Answer::RootSet {
        roots: vec![Root {
            expr: canon(&root_expr)?,
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    };
    let step = Step::conclusion(
        RuleId::new("param_rad_abs_odd_root"),
        input.clone(),
        lifted,
        Obligation::RootIsolation { degree: 1 },
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::ParametricStandard,
        target_vars: vec![var.clone()],
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    };
    let report = crate::verify::verify(&solution);
    Ok(report.passed().then_some((solution, report)))
}

fn extract_odd_root_rhs(input: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = input else {
        return None;
    };
    let (d1, a1) = odd_root_inner(l)?;
    let (d2, a2) = odd_root_inner(r)?;
    if d1 != d2 {
        return None;
    }
    let syms = math_free_symbols(input);
    if syms.len() != 2 || !syms.contains(var) {
        return None;
    }
    if a1 == Expr::Symbol(var.clone()) && !a2.free_symbols().contains(var) {
        Some(a2)
    } else if a2 == Expr::Symbol(var.clone()) && !a1.free_symbols().contains(var) {
        Some(a1)
    } else {
        None
    }
}

fn odd_root_inner(expr: &Expr) -> Option<(i64, Expr)> {
    match expr {
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Expr::Int(d) = &args[0] else {
                return None;
            };
            let k = d.to_i64()?;
            (k >= 3 && k % 2 == 1).then(|| (k, args[1].clone()))
        }
        Expr::Pow(b, e) => {
            let Expr::Rat(r) = e.as_ref() else {
                return None;
            };
            let k = r.denom().to_i64()?;
            (r.numer().is_one() && k >= 3 && k % 2 == 1).then(|| (k, b.as_ref().clone()))
        }
        _ => None,
    }
}
