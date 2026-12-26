//! Independent TCB verifier for Part A: parametric derivatives, monotonicity,
//! and critical-point counts.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::cad::{VPred1D, VQuery1D, v_verify_query_1d};
use super::num::{VBiPoly, v_const_rat, v_flip_op, v_int_to_rat};
use super::parse::{
    VEndSpec, VVarDom, v_extract_forall_var, v_func_args, v_has_deriv, v_parse_binder, v_pick_param,
};
use super::pred::v_parse_rat_pred;
use super::subst::{v_expand_derivs_and_eval, v_extract_fn_def, v_inline_fn};
use super::trans::{v_rewrite_exp_poly, v_rewrite_trig_poly};

/// Independently verifies a Part A parameter-set conclusion step.
pub(super) fn try_verify(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if let Some(res) = super::deriv_ext::try_verify_ext(ctx, step) {
        return Some(res);
    }
    if !v_has_deriv(ctx.original_problem) {
        return None;
    }
    let (param_dom, inner, explicit_p) = v_unwrap_deriv_sys(ctx.original_problem)?;
    let expanded = v_expand_derivs_and_eval(&inner)?;
    let (param, query) = v_parse_deriv_query(&expanded, explicit_p.as_ref(), ctx.target_var)?;
    Some(v_verify_query_1d(ctx, step, &param, &param_dom, &query))
}

fn v_unwrap_deriv_sys(input: &Expr) -> Option<(VVarDom, Expr, Option<SymbolId>)> {
    let Expr::System(items) = input else {
        return Some((VVarDom::all_reals(), input.clone(), None));
    };
    let (mut defs, mut rest) = (Vec::new(), Vec::new());
    for it in items {
        if let Some(d) = v_extract_fn_def(it) {
            defs.push(d);
        } else {
            rest.push(it.clone());
        }
    }
    for (fname, fvar, fbody) in &defs {
        for r in &mut rest {
            *r = v_inline_fn(r, fname, fvar, fbody);
        }
    }
    if rest.len() == 1 {
        return Some((VVarDom::all_reals(), rest.remove(0), None));
    }
    if rest.len() == 2 {
        if let Some(q) = combine_forall_sys(&rest[0], &rest[1]) {
            return Some((VVarDom::all_reals(), q, None));
        }
        if let Some((p, dom)) = v_parse_binder(&rest[0], None) {
            return Some((dom, rest.remove(1), Some(p)));
        }
        if let Some((p, dom)) = v_parse_binder(&rest[1], None) {
            return Some((dom, rest.remove(0), Some(p)));
        }
    }
    None
}

fn combine_forall_sys(a: &Expr, b: &Expr) -> Option<Expr> {
    for (rel, binder) in [(a, b), (b, a)] {
        if matches!(rel, Expr::Rel(..))
            && let Some([var_e, dom_e]) = v_func_args(binder, "set_in", 2)
            && let Some(x) = v_extract_forall_var(var_e)
        {
            let clean = Expr::func_call(
                SymbolId::new("set_in"),
                0,
                vec![Expr::Symbol(x), dom_e.clone()],
            );
            return Some(Expr::func_call(
                SymbolId::new("forall_rel"),
                0,
                vec![clean, rel.clone()],
            ));
        }
    }
    None
}

fn v_parse_deriv_query(
    expr: &Expr,
    explicit_p: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Option<(SymbolId, VQuery1D)> {
    if let Some([l, r]) = v_func_args(expr, "or_rel", 2) {
        let (p1, q1) = v_parse_deriv_query(l, explicit_p, target)?;
        let (p2, q2) = v_parse_deriv_query(r, Some(&p1), target)?;
        return (p1 == p2).then_some((p1, VQuery1D::Or(vec![q1, q2])));
    }
    if let Some([l, r]) = v_func_args(expr, "and_rel", 2) {
        let (p1, q1) = v_parse_deriv_query(l, explicit_p, target)?;
        let (p2, q2) = v_parse_deriv_query(r, Some(&p1), target)?;
        return (p1 == p2).then_some((p1, VQuery1D::And(vec![q1, q2])));
    }
    if let Some([binder, body]) = v_func_args(expr, "forall_rel", 2) {
        return v_parse_deriv_forall(binder, body, explicit_p, target);
    }
    v_parse_deriv_card(expr, explicit_p, target)
}

fn v_parse_deriv_forall(
    binder: &Expr,
    body: &Expr,
    explicit_p: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Option<(SymbolId, VQuery1D)> {
    let (x, dom) = v_parse_binder(binder, explicit_p)?;
    let param = v_pick_param(body, &x, explicit_p, target)?;
    if let Some([c1, c2]) = v_func_args(body, "and_rel", 2) {
        let (d1, p1) = v_body_to_dom_pred(c1, &x, &dom, &param)?;
        let (d2, p2) = v_body_to_dom_pred(c2, &x, &dom, &param)?;
        if d1.ivs.len() == 1 && d2.ivs.len() == 1 {
            return Some((
                param,
                VQuery1D::And(vec![
                    VQuery1D::ForAll { dom: d1, pred: p1 },
                    VQuery1D::ForAll { dom: d2, pred: p2 },
                ]),
            ));
        }
    }
    let (eff_dom, pred) = v_body_to_dom_pred(body, &x, &dom, &param)?;
    Some((param, VQuery1D::ForAll { dom: eff_dom, pred }))
}

fn v_parse_deriv_card(
    expr: &Expr,
    explicit_p: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Option<(SymbolId, VQuery1D)> {
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let (sb, eff_op, k) = match (v_func_args(l, "card_set", 1), v_const_rat(r)) {
        (Some([sb]), Some(v)) if v.is_integer() => {
            (sb, *op, usize::try_from(v.numer().to_i64()?).ok()?)
        }
        _ => match (v_const_rat(l), v_func_args(r, "card_set", 1)) {
            (Some(v), Some([sb])) if v.is_integer() => (
                sb,
                v_flip_op(*op),
                usize::try_from(v.numer().to_i64()?).ok()?,
            ),
            _ => return None,
        },
    };
    let [binder, body] = v_func_args(sb, "set_builder", 2)? else {
        return None;
    };
    let (x, dom) = v_parse_binder(binder, explicit_p)?;
    let param = v_pick_param(body, &x, explicit_p, target)?;
    let Expr::Rel(bop, bl, br) = body else {
        return None;
    };
    Some((
        param.clone(),
        VQuery1D::CardCmp {
            dom,
            pred: v_parse_rat_pred(*bop, bl, br, &x, &param)?,
            op: eff_op,
            target: k,
        },
    ))
}

fn v_body_to_dom_pred(
    body: &Expr,
    x: &SymbolId,
    dom: &VVarDom,
    param: &SymbolId,
) -> Option<(VVarDom, VPred1D)> {
    let Expr::Rel(op, l, r) = body else {
        return None;
    };
    if let Some(p) = v_parse_rat_pred(*op, l, r, x, param) {
        return Some((dom.clone(), p));
    }
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    if is_all_reals(dom)
        && let Ok(Some(mp)) = MultiPoly::from_expr(&diff)
        && let Some(even_bp) = extract_even_bp(&mp, x, param)
    {
        return Some((
            VVarDom::const_iv(Some((Rat::zero(), true)), None),
            VPred1D::RatRel {
                op: *op,
                num: even_bp,
                den: VBiPoly::one(),
            },
        ));
    }
    if let Some(stripped) = strip_pos_exp(&diff, x)
        && let Some(p) = v_parse_rat_pred(*op, &stripped, &Expr::int(0), x, param)
    {
        return Some((dom.clone(), p));
    }
    is_all_reals(dom)
        .then(|| v_trans_subst_pred(*op, &diff, x, param))
        .flatten()
}

fn v_trans_subst_pred(
    op: RelOp,
    diff: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<(VVarDom, VPred1D)> {
    let t_sym = SymbolId::new("__vdt");
    for use_cos in [true, false] {
        if let Some(rw) = v_rewrite_trig_poly(diff, x, &t_sym, use_cos)
            && let Some(p) = v_parse_rat_pred(op, &rw, &Expr::int(0), &t_sym, param)
        {
            return Some((
                VVarDom::const_iv(Some((v_int_to_rat(-1), true)), Some((Rat::one(), true))),
                p,
            ));
        }
    }
    for (base_opt, strip_ln) in [
        (None, false),
        (Some(2), true),
        (Some(3), true),
        (Some(5), true),
        (Some(2), false),
        (Some(3), false),
    ] {
        if strip_ln && !all_terms_have_ln(diff) {
            continue;
        }
        if let Some(rw) = v_rewrite_exp_poly(diff, x, &t_sym, base_opt, strip_ln)
            && let Some(p) = v_parse_rat_pred(op, &rw, &Expr::int(0), &t_sym, param)
        {
            return Some((VVarDom::const_iv(Some((Rat::zero(), false)), None), p));
        }
    }
    None
}

fn extract_even_bp(mp: &MultiPoly, x: &SymbolId, param: &SymbolId) -> Option<VBiPoly> {
    let grouped = mp.coeffs_in(x);
    if grouped.keys().next_back().copied() != Some(4) || grouped.keys().any(|&k| k % 2 != 0) {
        return None;
    }
    let mut coeffs = Vec::with_capacity(3);
    for half in 0..=2u32 {
        let c = grouped
            .get(&(2 * half))
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        coeffs.push(UniPoly::from_expr(&c.to_expr(), param).ok()??);
    }
    Some(VBiPoly::from_coeffs(coeffs))
}

fn strip_pos_exp(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    let Expr::Mul(factors) = expr else {
        return None;
    };
    let (mut kept, mut stripped) = (Vec::new(), false);
    for f in factors {
        match f {
            Expr::Pow(b, e)
                if e.free_symbols().contains(x)
                    && v_const_rat(b).is_some_and(|r| r.is_positive()) =>
            {
                stripped = true;
            }
            Expr::Func(FuncKind::Ln, a)
                if a.len() == 1 && v_const_rat(&a[0]).is_some_and(|r| r > Rat::one()) =>
            {
                stripped = true;
            }
            other => kept.push(other.clone()),
        }
    }
    stripped.then(|| match kept.len() {
        0 => Expr::int(1),
        1 => kept.remove(0),
        _ => Expr::mul(kept),
    })
}

fn all_terms_have_ln(expr: &Expr) -> bool {
    match expr {
        Expr::Add(xs) => !xs.is_empty() && xs.iter().all(term_has_ln),
        other => term_has_ln(other),
    }
}

fn term_has_ln(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => v_const_rat(&a[0]).is_some(),
        Expr::Mul(xs) => xs.iter().any(term_has_ln),
        _ => false,
    }
}

fn is_all_reals(dom: &VVarDom) -> bool {
    !dom.is_int
        && dom.excl.is_empty()
        && dom.ivs.len() == 1
        && matches!(dom.ivs[0].lo, VEndSpec::NegInf)
        && matches!(dom.ivs[0].hi, VEndSpec::PosInf)
}
