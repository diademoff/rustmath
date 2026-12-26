//! Shared protocol AST classifiers, domain/binder parsers, and symbol helpers
//! for `param_v43_sys_deriv`.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::num::{RadNum, const_rat, flip_op};
use super::setop::{RBound, RealIv, RealSet};

#[derive(Clone, Debug)]
pub(super) enum EndSpec {
    NegInf,
    PosInf,
    Poly(UniPoly),
}

#[derive(Clone, Debug)]
pub(super) struct DomIv {
    pub(super) lo: EndSpec,
    pub(super) lo_incl: bool,
    pub(super) hi: EndSpec,
    pub(super) hi_incl: bool,
}

#[derive(Clone, Debug)]
pub(super) struct VarDom {
    pub(super) ivs: Vec<DomIv>,
    pub(super) excl: Vec<UniPoly>,
    pub(super) is_int: bool,
}

impl VarDom {
    pub(super) fn all_reals() -> Self {
        Self::single(EndSpec::NegInf, false, EndSpec::PosInf, false)
    }

    pub(super) fn all_ints() -> Self {
        Self {
            is_int: true,
            ..Self::all_reals()
        }
    }

    pub(super) fn single(lo: EndSpec, lo_incl: bool, hi: EndSpec, hi_incl: bool) -> Self {
        Self {
            ivs: vec![DomIv {
                lo,
                lo_incl,
                hi,
                hi_incl,
            }],
            excl: Vec::new(),
            is_int: false,
        }
    }

    pub(super) fn const_iv(lo: Option<(Rat, bool)>, hi: Option<(Rat, bool)>) -> Self {
        let (ls, li) = match lo {
            Some((r, inc)) => (EndSpec::Poly(UniPoly::constant(r)), inc),
            None => (EndSpec::NegInf, false),
        };
        let (hs, hi_i) = match hi {
            Some((r, inc)) => (EndSpec::Poly(UniPoly::constant(r)), inc),
            None => (EndSpec::PosInf, false),
        };
        Self::single(ls, li, hs, hi_i)
    }

    pub(super) fn finite_polys(&self) -> Vec<&UniPoly> {
        let mut out = Vec::new();
        for iv in &self.ivs {
            if let EndSpec::Poly(p) = &iv.lo {
                out.push(p);
            }
            if let EndSpec::Poly(p) = &iv.hi {
                out.push(p);
            }
        }
        out.extend(self.excl.iter());
        out
    }

    pub(super) fn eval_at(&self, p_val: &QuadSurd) -> Option<RealSet> {
        let mut raw = Vec::with_capacity(self.ivs.len());
        for iv in &self.ivs {
            raw.push(RealIv {
                lo: eval_end(&iv.lo, iv.lo_incl, p_val)?,
                hi: eval_end(&iv.hi, iv.hi_incl, p_val)?,
            });
        }
        let mut set = RealSet::from_raw(raw)?;
        for ex in &self.excl {
            set = set.diff(&RealSet::point(RadNum::from_surd(
                ex.eval_surd(p_val).ok()?,
            )))?;
        }
        Some(set)
    }
}

fn eval_end(spec: &EndSpec, incl: bool, p_val: &QuadSurd) -> Option<RBound> {
    match spec {
        EndSpec::NegInf => Some(RBound::NegInf),
        EndSpec::PosInf => Some(RBound::PosInf),
        EndSpec::Poly(p) => Some(RBound::Finite {
            val: RadNum::from_surd(p.eval_surd(p_val).ok()?),
            incl,
        }),
    }
}

pub(super) fn func_call_args<'a>(expr: &'a Expr, tag: &str, arity: usize) -> Option<&'a [Expr]> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == tag && args.len() == arity => Some(args.as_slice()),
        _ => None,
    }
}

const PROTOCOL_OPS: &[&str] = &[
    "forall_rel",
    "exists_rel",
    "nexists_rel",
    "exists_uniq_rel",
    "card_set",
    "set_builder",
    "set_in",
    "set_notin",
    "set_R",
    "set_R2",
    "set_Z",
    "set_Z2",
    "set_N",
    "set_Q",
    "set_empty",
    "set_list",
    "set_diff",
    "set_union",
    "set_inter",
    "set_subset",
    "set_supset",
    "implies_rel",
    "iff_rel",
    "and_rel",
    "or_rel",
    "not_rel",
    "tuple_expr",
    "interval_cc",
    "interval_oo",
    "interval_co",
    "interval_oc",
    "opt_min",
    "opt_max",
    "opt_argmin",
    "opt_argmax",
    "min2",
    "max2",
    "eval_where",
    "mod_equiv",
];

pub(super) fn is_protocol_op(name: &str) -> bool {
    PROTOCOL_OPS.contains(&name)
}

pub(super) fn collect_math_symbols(expr: &Expr, out: &mut BTreeSet<SymbolId>) {
    match expr {
        Expr::Symbol(s) => {
            out.insert(s.clone());
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_math_symbols(x, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_math_symbols(a, out);
            collect_math_symbols(b, out);
        }
        Expr::Deriv { body, .. } => collect_math_symbols(body, out),
        Expr::FuncCall { name, args, .. } => {
            if !is_protocol_op(name.as_str()) {
                out.insert(name.clone());
            }
            args.iter().for_each(|a| collect_math_symbols(a, out));
        }
        _ => {}
    }
}

pub(super) fn has_deriv(expr: &Expr) -> bool {
    matches!(expr, Expr::Deriv { .. }) || expr.any_child(has_deriv)
}

pub(super) fn is_pos_inf(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::Infinity))
}

pub(super) fn is_neg_inf(expr: &Expr) -> bool {
    expr.is_neg_infinity()
        || matches!(
            expr,
            Expr::Mul(xs) if xs.len() == 2
                && const_rat(&xs[0]).is_some_and(|r| r.is_negative())
                && is_pos_inf(&xs[1])
        )
}

pub(super) fn parse_var_dom(expr: &Expr, param: Option<&SymbolId>) -> Option<VarDom> {
    if func_call_args(expr, "set_R", 1).is_some() {
        return Some(VarDom::all_reals());
    }
    if func_call_args(expr, "set_Z", 1).is_some() {
        return Some(VarDom::all_ints());
    }
    for (tag, li, hi) in [
        ("interval_oo", false, false),
        ("interval_cc", true, true),
        ("interval_co", true, false),
        ("interval_oc", false, true),
    ] {
        if let Some([l, r]) = func_call_args(expr, tag, 2) {
            return Some(VarDom::single(
                parse_end_spec(l, param)?,
                li,
                parse_end_spec(r, param)?,
                hi,
            ));
        }
    }
    if let Some([base, drop]) = func_call_args(expr, "set_diff", 2) {
        let mut dom = parse_var_dom(base, param)?;
        if let Expr::FuncCall {
            name,
            order: 0,
            args,
        } = drop
            && name.as_str() == "set_list"
        {
            for arg in args {
                dom.excl.push(expr_to_param_poly(arg, param)?);
            }
            return Some(dom);
        }
        return None;
    }
    if let Some([l, r]) = func_call_args(expr, "set_union", 2) {
        let (mut d1, d2) = (parse_var_dom(l, param)?, parse_var_dom(r, param)?);
        if d1.is_int != d2.is_int || !d1.excl.is_empty() || !d2.excl.is_empty() {
            return None;
        }
        d1.ivs.extend(d2.ivs);
        return Some(d1);
    }
    None
}

pub(super) fn parse_end_spec(expr: &Expr, param: Option<&SymbolId>) -> Option<EndSpec> {
    if is_pos_inf(expr) {
        return Some(EndSpec::PosInf);
    }
    if is_neg_inf(expr) {
        return Some(EndSpec::NegInf);
    }
    Some(EndSpec::Poly(expr_to_param_poly(expr, param)?))
}

pub(super) fn expr_to_param_poly(expr: &Expr, param: Option<&SymbolId>) -> Option<UniPoly> {
    if let Some(r) = const_rat(expr) {
        return Some(UniPoly::constant(r));
    }
    UniPoly::from_expr(expr, param?).ok()?
}

pub(super) fn parse_binder(expr: &Expr, param: Option<&SymbolId>) -> Option<(SymbolId, VarDom)> {
    if let Expr::Symbol(s) = expr {
        return Some((s.clone(), VarDom::all_reals()));
    }
    if let Some([var_e, dom_e]) = func_call_args(expr, "set_in", 2) {
        if let Expr::Symbol(s) = var_e {
            return Some((s.clone(), parse_var_dom(dom_e, param)?));
        }
        if let Some(s) = extract_forall_var(var_e) {
            return Some((s, parse_var_dom(dom_e, param)?));
        }
    }
    if matches!(expr, Expr::Rel(..)) {
        let mut syms = BTreeSet::new();
        collect_math_symbols(expr, &mut syms);
        let cands: Vec<SymbolId> = syms.into_iter().filter(|s| param != Some(s)).collect();
        if cands.len() == 1 {
            let var = cands[0].clone();
            return Some((var.clone(), parse_rel_dom(expr, &var, param)?));
        }
    }
    None
}

pub(super) fn extract_forall_var(expr: &Expr) -> Option<SymbolId> {
    let mut seq = Vec::new();
    flatten_mul_syms(expr, &mut seq)?;
    if seq.len() == 7 && seq[..6] == ["f", "o", "r", "a", "l", "l"] {
        return Some(SymbolId::new(seq[6]));
    }
    (seq.len() == 2 && seq[0] == "forall").then(|| SymbolId::new(seq[1]))
}

fn flatten_mul_syms<'a>(expr: &'a Expr, out: &mut Vec<&'a str>) -> Option<()> {
    match expr {
        Expr::Symbol(s) => {
            out.push(s.as_str());
            Some(())
        }
        Expr::Mul(xs) => xs.iter().try_for_each(|x| flatten_mul_syms(x, out)),
        _ => None,
    }
}

pub(super) fn flatten_rels(expr: &Expr, out: &mut Vec<(RelOp, Expr, Expr)>) {
    let Expr::Rel(op, l, r) = expr else { return };
    match (l.as_ref(), r.as_ref()) {
        (_, Expr::Rel(op2, mid, hi)) => {
            out.push((*op, l.as_ref().clone(), mid.as_ref().clone()));
            flatten_rels(
                &Expr::rel(*op2, mid.as_ref().clone(), hi.as_ref().clone()),
                out,
            );
        }
        (Expr::Rel(op1, lo, mid), _) => {
            flatten_rels(
                &Expr::rel(*op1, lo.as_ref().clone(), mid.as_ref().clone()),
                out,
            );
            out.push((*op, mid.as_ref().clone(), r.as_ref().clone()));
        }
        _ => out.push((*op, l.as_ref().clone(), r.as_ref().clone())),
    }
}

fn parse_rel_dom(expr: &Expr, var: &SymbolId, param: Option<&SymbolId>) -> Option<VarDom> {
    let mut rels = Vec::new();
    flatten_rels(expr, &mut rels);
    let (mut lo, mut hi, mut excl) = (
        (EndSpec::NegInf, false),
        (EndSpec::PosInf, false),
        Vec::new(),
    );
    for (op, l, r) in rels {
        let diff = Expr::add(vec![l, Expr::mul(vec![Expr::int(-1), r])]);
        let mp = MultiPoly::from_expr(&diff).ok()??;
        if mp.degree_in(var) != 1 {
            return None;
        }
        let cs = mp.coeffs_in(var);
        let a = cs.get(&1)?.as_constant()?.clone();
        let b = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        let root_mp = b
            .checked_neg()
            .ok()?
            .checked_scale(&a.checked_recip().ok()?)
            .ok()?;
        let root_u = expr_to_param_poly(&root_mp.to_expr(), param)?;
        match if a.is_negative() { flip_op(op) } else { op } {
            RelOp::Gt => lo = (EndSpec::Poly(root_u), false),
            RelOp::Ge => lo = (EndSpec::Poly(root_u), true),
            RelOp::Lt => hi = (EndSpec::Poly(root_u), false),
            RelOp::Le => hi = (EndSpec::Poly(root_u), true),
            RelOp::Neq => excl.push(root_u),
            RelOp::Eq => return None,
        }
    }
    Some(VarDom {
        ivs: vec![DomIv {
            lo: lo.0,
            lo_incl: lo.1,
            hi: hi.0,
            hi_incl: hi.1,
        }],
        excl,
        is_int: false,
    })
}

pub(super) fn parse_tuple_vars(expr: &Expr) -> Option<Vec<SymbolId>> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    (name.as_str() == "tuple_expr" && args.len() >= 2)
        .then(|| {
            args.iter()
                .map(|a| match a {
                    Expr::Symbol(s) => Some(s.clone()),
                    _ => None,
                })
                .collect()
        })
        .flatten()
}
