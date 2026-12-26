//! Independent TCB predicate parser for 1D CAD: rational relations, monomial `x^k`
//! stripping, piecewise `abs(...)` expansion, and single-`sqrt(...)` reduction.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::cad::VPred1D;
use super::num::{VBiPoly, v_flip_op};
use super::parse::{VVarDom, v_flatten_rels, v_func_args, v_parse_binder};
use super::subst::v_replace_exact;

pub(super) fn v_unwrap_param_wrapper(expr: &Expr) -> (Option<(SymbolId, VVarDom)>, &Expr) {
    if let Some([binder, body]) = v_func_args(expr, "set_builder", 2)
        && let Some((p, dom)) = v_parse_binder(binder, None)
        && (!matches!(body, Expr::Rel(..))
            || matches!(body, Expr::Rel(_, l, r)
            if [l, r].iter().any(|side| v_func_args(side, "card_set", 1).is_some()
                || v_func_args(side, "set_builder", 2).is_some())))
    {
        return (Some((p, dom)), body);
    }
    if let Some([l, r]) = v_func_args(expr, "and_rel", 2) {
        if let Some((p, dom)) = v_parse_binder(r, None)
            && v_func_args(r, "set_in", 2).is_some()
        {
            return (Some((p, dom)), l);
        }
        if let Some((p, dom)) = v_parse_binder(l, None)
            && v_func_args(l, "set_in", 2).is_some()
        {
            return (Some((p, dom)), r);
        }
    }
    (None, expr)
}

pub(super) fn v_parse_rat_pred(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<VPred1D> {
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    v_parse_rat_depth(op, &diff, x, param, 0)
}

fn v_parse_rat_depth(
    op: RelOp,
    diff: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    depth: usize,
) -> Option<VPred1D> {
    if let Ok(Some((num_mp, den_mp))) = extract_multivar_rational(diff) {
        return v_split_monomial(op, &num_mp, &den_mp, x, param);
    }
    if depth >= 3 {
        return None;
    }
    let inner = find_innermost_abs(diff)?;
    let arg_bp = VBiPoly::from_multi(&MultiPoly::from_expr(&inner).ok()??, x, param)?;
    if arg_bp.deg_x().unwrap_or(0) > 2 {
        return None;
    }
    let target = Expr::func(FuncKind::Abs, vec![inner.clone()]);
    let p_pos = v_parse_rat_depth(
        op,
        &v_replace_exact(diff, &target, &inner),
        x,
        param,
        depth + 1,
    )?;
    let p_neg = v_parse_rat_depth(
        op,
        &v_replace_exact(diff, &target, &Expr::mul(vec![Expr::int(-1), inner])),
        x,
        param,
        depth + 1,
    )?;
    Some(VPred1D::Or(vec![
        VPred1D::And(vec![
            VPred1D::RatRel {
                op: RelOp::Ge,
                num: arg_bp.clone(),
                den: VBiPoly::one(),
            },
            p_pos,
        ]),
        VPred1D::And(vec![
            VPred1D::RatRel {
                op: RelOp::Lt,
                num: arg_bp,
                den: VBiPoly::one(),
            },
            p_neg,
        ]),
    ]))
}

fn find_innermost_abs(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            find_innermost_abs(&args[0]).or_else(|| Some(args[0].clone()))
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs.iter().find_map(find_innermost_abs),
        Expr::Pow(b, e) => find_innermost_abs(b).or_else(|| find_innermost_abs(e)),
        _ => None,
    }
}

fn v_split_monomial(
    op: RelOp,
    num_mp: &MultiPoly,
    den_mp: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<VPred1D> {
    let (k, red) = strip_x_pow(num_mp, x)?;
    if den_mp.degree_in(x) > 2 || red.degree_in(x) > 2 {
        return None;
    }
    if k == 0 {
        return Some(VPred1D::RatRel {
            op,
            num: VBiPoly::from_multi(&red, x, param)?,
            den: VBiPoly::from_multi(den_mp, x, param)?,
        });
    }
    let x_bp = VBiPoly::from_coeffs(vec![UniPoly::zero(), UniPoly::one()]);
    let (q_bp, d_bp) = (
        VBiPoly::from_multi(&red, x, param)?,
        VBiPoly::from_multi(den_mp, x, param)?,
    );
    let rr = |o, n, d| VPred1D::RatRel {
        op: o,
        num: n,
        den: d,
    };
    let mut branches = vec![
        VPred1D::And(vec![
            rr(RelOp::Gt, x_bp.clone(), VBiPoly::one()),
            rr(op, q_bp.clone(), d_bp.clone()),
        ]),
        VPred1D::And(vec![
            rr(RelOp::Lt, x_bp.clone(), VBiPoly::one()),
            rr(
                if k % 2 == 0 { op } else { v_flip_op(op) },
                q_bp,
                d_bp.clone(),
            ),
        ]),
    ];
    if matches!(op, RelOp::Eq | RelOp::Le | RelOp::Ge) {
        branches.push(VPred1D::And(vec![
            rr(RelOp::Eq, x_bp, VBiPoly::one()),
            rr(RelOp::Neq, d_bp, VBiPoly::one()),
        ]));
    }
    Some(VPred1D::Or(branches))
}

fn strip_x_pow(mp: &MultiPoly, x: &SymbolId) -> Option<(u32, MultiPoly)> {
    if mp.is_zero() {
        return Some((0, MultiPoly::zero()));
    }
    let min_p = mp
        .terms()
        .keys()
        .map(|m| m.get(x).copied().unwrap_or(0))
        .min()?;
    if min_p == 0 {
        return Some((0, mp.clone()));
    }
    let mut terms = std::collections::BTreeMap::new();
    for (m, c) in mp.terms() {
        let mut nm = m.clone();
        let e = nm.get(x).copied().unwrap_or(0).saturating_sub(min_p);
        if e == 0 {
            nm.remove(x);
        } else {
            nm.insert(x.clone(), e);
        }
        terms.insert(nm, c.clone());
    }
    Some((min_p, MultiPoly::from_terms(terms).ok()?))
}

pub(super) fn v_parse_body_pred(expr: &Expr, x: &SymbolId, param: &SymbolId) -> Option<VPred1D> {
    if let Expr::System(items) = expr {
        return Some(VPred1D::And(
            items
                .iter()
                .map(|it| v_parse_body_pred(it, x, param))
                .collect::<Option<Vec<_>>>()?,
        ));
    }
    if let Some([l, r]) = v_func_args(expr, "and_rel", 2) {
        return Some(VPred1D::And(vec![
            v_parse_body_pred(l, x, param)?,
            v_parse_body_pred(r, x, param)?,
        ]));
    }
    if let Some([l, r]) = v_func_args(expr, "or_rel", 2) {
        return Some(VPred1D::Or(vec![
            v_parse_body_pred(l, x, param)?,
            v_parse_body_pred(r, x, param)?,
        ]));
    }
    let mut rels = Vec::new();
    v_flatten_rels(expr, &mut rels);
    if rels.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(rels.len());
    for (op, l, r) in rels {
        out.push(
            v_parse_rat_pred(op, &l, &r, x, param)
                .or_else(|| v_parse_single_sqrt(op, &l, &r, x, param))?,
        );
    }
    Some(if out.len() == 1 {
        out.remove(0)
    } else {
        VPred1D::And(out)
    })
}

fn v_parse_single_sqrt(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<VPred1D> {
    let (rad, a_mp, b_mp) = extract_v_sqrt_parts(lhs, rhs, x)?;
    let a_bp = VBiPoly::from_multi(&a_mp, x, param)?;
    let rhs_e = Expr::mul(vec![
        Expr::int(-1),
        b_mp.to_expr(),
        Expr::pow(a_mp.to_expr(), Expr::int(-1)),
    ]);
    let rr = |o| VPred1D::RatRel {
        op: o,
        num: a_bp.clone(),
        den: VBiPoly::one(),
    };
    Some(VPred1D::And(vec![
        v_parse_rat_pred(RelOp::Ge, &rad, &Expr::int(0), x, param)?,
        VPred1D::Or(vec![
            VPred1D::And(vec![rr(RelOp::Gt), v_sqrt_cmp(op, &rad, &rhs_e, x, param)?]),
            VPred1D::And(vec![
                rr(RelOp::Lt),
                v_sqrt_cmp(v_flip_op(op), &rad, &rhs_e, x, param)?,
            ]),
            VPred1D::And(vec![
                rr(RelOp::Eq),
                v_parse_rat_pred(op, &b_mp.to_expr(), &Expr::int(0), x, param)?,
            ]),
        ]),
    ]))
}

fn extract_v_sqrt_parts(
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
) -> Option<(Expr, MultiPoly, MultiPoly)> {
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let rad = find_v_sqrt(&diff)?;
    let s_sym = SymbolId::new("__vsq");
    let mp = MultiPoly::from_expr(&v_replace_exact(
        &diff,
        &Expr::func(FuncKind::Sqrt, vec![rad.clone()]),
        &Expr::Symbol(s_sym.clone()),
    ))
    .ok()??;
    if mp.degree_in(&s_sym) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(&s_sym);
    let a_mp = cs.get(&1)?.clone();
    (a_mp.degree_in(x) == 0).then(|| {
        (
            rad,
            a_mp,
            cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero),
        )
    })
}

fn v_sqrt_cmp(
    op: RelOp,
    rad: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<VPred1D> {
    let sq = v_parse_rat_pred(op, rad, &Expr::pow(rhs.clone(), Expr::int(2)), x, param)?;
    let cz = |o| v_parse_rat_pred(o, rhs, &Expr::int(0), x, param);
    Some(match op {
        RelOp::Eq | RelOp::Le => VPred1D::And(vec![cz(RelOp::Ge)?, sq]),
        RelOp::Lt => VPred1D::And(vec![cz(RelOp::Gt)?, sq]),
        RelOp::Neq => VPred1D::Or(vec![cz(RelOp::Lt)?, sq]),
        RelOp::Gt => VPred1D::Or(vec![cz(RelOp::Lt)?, VPred1D::And(vec![cz(RelOp::Ge)?, sq])]),
        RelOp::Ge => VPred1D::Or(vec![cz(RelOp::Le)?, VPred1D::And(vec![cz(RelOp::Gt)?, sq])]),
    })
}

pub(super) fn find_v_sqrt(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(args[0].clone()),
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().find_map(find_v_sqrt),
        Expr::Pow(b, e) => find_v_sqrt(b).or_else(|| find_v_sqrt(e)),
        _ => None,
    }
}
