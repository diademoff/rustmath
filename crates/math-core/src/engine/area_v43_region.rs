//! Exact 2D planar region area solver for v4.3.0.
//!
//! Handles both `opts.area_mode() == true` on `Expr::System` / `eval_where` and
//! explicit `area_of(...)` / `area_of(...) = A` equations across:
//! 1. Piecewise-linear, absolute-value, and radical vertical strips.
//! 2. Disk + half-plane, disk-pair symmetric difference, disk + line-product,
//!    and disk + centered nested-abs wedges.
//! 3. Affine L1-diamond regions (direct area and parameterized area equations).
//! 4. Vector Heron and right-triangle altitude area systems.
//!
//! Every emitted solution is independently verified by `verify::area_v43_region_verify`.
#![forbid(unsafe_code)]

#[path = "area_v43_region_affine.rs"]
mod affine;
#[path = "area_v43_region_disk.rs"]
mod disk;
#[path = "area_v43_region_strip.rs"]
mod strip;
#[path = "area_v43_region_surd.rs"]
mod surd;

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Domain, Expr, MethodId, Obligation, Opts, RelOp,
    Report, RuleId, Solution, Step, StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::verify::verify;

/// Attempts to solve a 2D planar region area problem or `area_of(...) = A` equation.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex() || opts.deriv_order().is_some() || opts.analysis_mode().is_some() {
        return Ok(None);
    }
    if let Some((region, target)) = match_area_equation(input) {
        let Some(solution) = affine::try_solve_diamond_eq(input, region, target)? else {
            return Ok(None);
        };
        let report = verify(&solution);
        return Ok(report.passed().then_some((solution, report)));
    }
    if let Some(region) = match_area_call(input) {
        return solve_area_of(input, region);
    }
    if !opts.area_mode() {
        return Ok(None);
    }
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
        && name.as_str() == "eval_where"
        && let [target, Expr::System(rels)] = args.as_slice()
        && let Some((area, pieces)) = affine::try_solve_vector_heron(target, rels)?
    {
        return wrap_and_verify_area(input, area, pieces);
    }
    let Expr::System(rels) = input else {
        return Ok(None);
    };
    solve_system_area(input, rels)
}

fn solve_area_of(input: &Expr, region: &Expr) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((x, y, rels)) = unwrap_set_builder(region) else {
        return Ok(None);
    };
    let found = affine::try_solve_diamond_area(&rels, &x, &y)?
        .or(disk::try_solve_disk_region(&rels, &x, &y)?)
        .or(strip::try_solve_strip_region(&rels, &x, &y)?);
    let Some((area, pieces)) = found else {
        return Ok(None);
    };
    wrap_and_verify_area(input, area, pieces)
}

fn solve_system_area(
    input: &Expr,
    raw_rels: &[Expr],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let mut rels = Vec::new();
    for r in raw_rels {
        flatten_rel(r, &mut rels);
    }
    if let Some((area, pieces)) = affine::try_solve_altitude_area(&rels)? {
        return wrap_and_verify_area(input, area, pieces);
    }
    let Some((x, y)) = surd::extract_var_pair(&rels) else {
        return Ok(None);
    };
    let found = affine::try_solve_diamond_area(&rels, &x, &y)?
        .or(disk::try_solve_disk_region(&rels, &x, &y)?)
        .or(strip::try_solve_strip_region(&rels, &x, &y)?);
    let Some((area, pieces)) = found else {
        return Ok(None);
    };
    wrap_and_verify_area(input, area, pieces)
}

fn wrap_and_verify_area(
    input: &Expr,
    area: Expr,
    pieces: Vec<Expr>,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let detail = build_area_detail(&pieces, &area);
    let step = Step {
        rule: RuleId::new("area_planar_region"),
        before: input.clone(),
        after: area.clone(),
        kind: StepKind::Conclusion,
        obligation: Obligation::AreaCheck,
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail,
        substeps: Vec::new(),
    };
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::AreaSplitZeros,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(area),
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    };
    let report = verify(&solution);
    Ok(report.passed().then_some((solution, report)))
}

fn build_area_detail(pieces: &[Expr], area: &Expr) -> Option<StepDetail> {
    if pieces.is_empty() {
        return None;
    }
    let sum = if pieces.len() == 1 {
        pieces[0].clone()
    } else {
        Expr::add(pieces.to_vec())
    };
    let chain = if sum == *area || !crate::verify::calc_chain_equiv(&sum, area) {
        vec![area.clone()]
    } else {
        vec![sum, area.clone()]
    };
    Some(StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }]))
}

pub(super) fn match_area_call(expr: &Expr) -> Option<&Expr> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    (name.as_str() == "area_of" && args.len() == 1).then(|| &args[0])
}

fn match_area_equation(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = expr else {
        return None;
    };
    if let Some(region) = match_area_call(lhs) {
        return Some((region, rhs.as_ref()));
    }
    if let Some(region) = match_area_call(rhs) {
        return Some((region, lhs.as_ref()));
    }
    None
}

pub(super) fn unwrap_set_builder(expr: &Expr) -> Option<(SymbolId, SymbolId, Vec<Expr>)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if name.as_str() != "set_builder" || args.len() != 2 {
        return None;
    }
    let (x, y) = unwrap_pair_elem(&args[0])?;
    let mut rels = Vec::new();
    flatten_rel(&args[1], &mut rels);
    (!rels.is_empty()).then_some((x, y, rels))
}

fn unwrap_pair_elem(expr: &Expr) -> Option<(SymbolId, SymbolId)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if name.as_str() == "set_in"
        && let [elem, set] = args.as_slice()
        && is_r2_set(set)
    {
        return unwrap_pair_elem(elem);
    }
    if name.as_str() == "tuple_expr"
        && let [Expr::Symbol(x), Expr::Symbol(y)] = args.as_slice()
        && x != y
    {
        return Some((x.clone(), y.clone()));
    }
    None
}

fn is_r2_set(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::FuncCall { name, order: 0, .. } if name.as_str() == "set_R2"
    )
}

pub(super) fn flatten_rel(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::System(items) => items.iter().for_each(|i| flatten_rel(i, out)),
        Expr::Rel(op, l, r) => match (l.as_ref(), r.as_ref()) {
            (Expr::Rel(op1, a, b), c) => {
                flatten_rel(
                    &Expr::rel(*op1, a.as_ref().clone(), b.as_ref().clone()),
                    out,
                );
                flatten_rel(&Expr::rel(*op, b.as_ref().clone(), c.clone()), out);
            }
            (a, Expr::Rel(op2, b, c)) => {
                flatten_rel(&Expr::rel(*op, a.clone(), b.as_ref().clone()), out);
                flatten_rel(
                    &Expr::rel(*op2, b.as_ref().clone(), c.as_ref().clone()),
                    out,
                );
            }
            _ => out.push(expr.clone()),
        },
        other => out.push(other.clone()),
    }
}
