//! Domain-preserving algebraic, radical, and power pre-normalizer for `v43_lograd`.
//!
//! All transformations operate on a working copy while the caller retains the
//! untouched original `raw_input` for domain admissibility and final verification.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::poly_extract::rat_expr;
pub(super) use super::norm_log::{
    exact_const_log_ratio, expr_same, log_arg_base, rational_primitive_base,
};
use super::norm_log::{exact_surd_log, scaled_log_expr, simplify_log};
use super::poly::{
    exact_sqrt_unipoly, extract_rat_poly, flatten_add, flatten_mul, int_from_expr, mul_expr,
};

/// Applies sound domain-preserving simplifications (on the original domain)
/// to expose standard algebraic, logarithmic, exponential, and radical forms.
pub(super) fn presimplify(expr: &Expr, var: &SymbolId) -> Expr {
    let mut known_pos = Vec::new();
    collect_known_pos(expr, var, &mut known_pos);
    let mut cur = expr.clone();
    for _ in 0..3 {
        let next = simplify_node(&cur, var, &known_pos, 0);
        let next = canon(&next).unwrap_or(next);
        if next == cur {
            break;
        }
        cur = next;
    }
    cur
}

fn collect_known_pos(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    match expr {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            for e in a {
                push_known_pos_item(e, var, out);
            }
        }
        Expr::Func(FuncKind::Ln | FuncKind::Log10, a) if a.len() == 1 => {
            push_known_pos_item(&a[0], var, out);
        }
        _ => {}
    }
    let _ = expr.any_child(|c| {
        collect_known_pos(c, var, out);
        false
    });
}

fn push_known_pos_item(e: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    if !e.free_symbols().contains(var) {
        return;
    }
    if !out.contains(e) {
        out.push(e.clone());
    }
    if let Expr::Pow(b, exp) = e
        && let Some(k) = int_from_expr(exp)
        && k % 2 != 0
        && b.free_symbols().contains(var)
        && !out.contains(b)
    {
        out.push(b.as_ref().clone());
    }
}

pub(super) fn is_known_pos(expr: &Expr, known_pos: &[Expr]) -> bool {
    if let Ok(Some(s)) = QuadSurd::try_from_expr(expr)
        && s.sign_real().ok() == Some(core::cmp::Ordering::Greater)
    {
        return true;
    }
    known_pos.iter().any(|k| k == expr)
}

fn simplify_node(expr: &Expr, var: &SymbolId, known_pos: &[Expr], depth: usize) -> Expr {
    if depth > 48 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            simplify_node(l, var, known_pos, next),
            simplify_node(r, var, known_pos, next),
        ),
        Expr::Add(xs) => simplify_add(
            xs.iter()
                .map(|c| simplify_node(c, var, known_pos, next))
                .collect(),
        ),
        Expr::Mul(xs) => simplify_mul(
            xs.iter()
                .map(|c| simplify_node(c, var, known_pos, next))
                .collect(),
            var,
        ),
        Expr::Pow(b, e) => simplify_pow(
            simplify_node(b, var, known_pos, next),
            simplify_node(e, var, known_pos, next),
            var,
            known_pos,
        ),
        Expr::Func(k, args) => simplify_func(
            *k,
            args.iter()
                .map(|c| simplify_node(c, var, known_pos, next))
                .collect(),
            var,
            known_pos,
        ),
        _ => expr.clone(),
    }
}

fn simplify_add(xs: Vec<Expr>) -> Expr {
    let mut flat = Vec::new();
    for x in &xs {
        flatten_add(x, &mut flat);
    }
    if flat.len() == 2
        && let (Expr::Func(FuncKind::Log, a1), Expr::Func(FuncKind::Log, a2)) = (flat[0], flat[1])
        && a1.len() == 2
        && a2.len() == 2
        && a1[1] == a2[1]
        && a1[0].free_symbols().is_empty()
        && a2[0].free_symbols().is_empty()
        && let (Ok(Some(v1)), Ok(Some(v2)), Ok(Some(bv))) = (
            QuadSurd::try_from_expr(&a1[0]),
            QuadSurd::try_from_expr(&a2[0]),
            QuadSurd::try_from_expr(&a1[1]),
        )
        && let Ok(prod) = v1.checked_mul(&v2)
        && let Some(k) = exact_surd_log(&prod, &bv)
    {
        return rat_expr(&k);
    }
    Expr::add(xs)
}

fn simplify_mul(xs: Vec<Expr>, var: &SymbolId) -> Expr {
    let mut flat_refs = Vec::new();
    for x in &xs {
        flatten_mul(x, &mut flat_refs);
    }
    let mut items: Vec<Expr> = flat_refs.into_iter().cloned().collect();
    for it in &mut items {
        if let Expr::Pow(b, e) = it
            && int_from_expr(e) == Some(-1)
            && let Some((arg, base)) = log_arg_base(b)
        {
            *it = Expr::log(base, arg);
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        'outer: for i in 0..items.len() {
            let Some((a1, b1)) = log_arg_base(&items[i]) else {
                continue;
            };
            for j in 0..items.len() {
                if i == j {
                    continue;
                }
                let Some((a2, b2)) = log_arg_base(&items[j]) else {
                    continue;
                };
                if expr_same(&b1, &a2, var) {
                    let merged = Expr::log(a1, b2);
                    let (hi, lo) = if i > j { (i, j) } else { (j, i) };
                    items.remove(hi);
                    items.remove(lo);
                    items.push(merged);
                    changed = true;
                    break 'outer;
                }
            }
        }
    }
    mul_expr(items)
}

fn simplify_pow(b: Expr, e: Expr, var: &SymbolId, known_pos: &[Expr]) -> Expr {
    if let Some(k) = int_from_expr(&e) {
        if k == -1
            && let Some((arg, base)) = log_arg_base(&b)
        {
            return Expr::log(base, arg);
        }
        if k == 2
            && let Expr::Func(FuncKind::Sqrt, a) = &b
            && a.len() == 1
        {
            return a[0].clone();
        }
        if k >= 2
            && let Expr::Func(FuncKind::Root, a) = &b
            && a.len() == 2
            && int_from_expr(&a[0]) == Some(k)
        {
            return a[1].clone();
        }
    }
    if let Some(folded) = fold_const_rat_pow(&b, &e) {
        return folded;
    }
    if let Some(rewritten) = simplify_pow_log(&b, &e, var, known_pos) {
        return rewritten;
    }
    if int_from_expr(&e).is_some()
        && b.free_symbols().contains(var)
        && let Some((num, den)) = extract_rat_poly(&b, var)
        && den == UniPoly::one()
    {
        return Expr::pow(num.to_expr(var), e);
    }
    Expr::pow(b, e)
}

fn simplify_pow_log(b: &Expr, e: &Expr, var: &SymbolId, known_pos: &[Expr]) -> Option<Expr> {
    let (coeff, arg, log_base) = scaled_log_expr(e)?;
    if let Some(ratio) = exact_const_log_ratio(b, &log_base)
        && let Ok(net) = coeff.checked_mul(&ratio)
    {
        if net.is_one() {
            return Some(arg);
        }
        if net == Rat::from_i64(-1) {
            return Some(Expr::pow(arg, Expr::int(-1)));
        }
        if net.is_integer() || is_known_pos(&arg, known_pos) || !arg.free_symbols().contains(var) {
            return Some(Expr::pow(arg, rat_expr(&net)));
        }
    }
    if b.free_symbols().contains(var)
        && !arg.free_symbols().contains(var)
        && !log_base.free_symbols().contains(var)
        && super::dom::eval_const_f64(&arg).is_some_and(|v| v > 0.0)
    {
        let new_exp = if coeff.is_one() {
            Expr::log(b.clone(), log_base)
        } else {
            Expr::mul(vec![rat_expr(&coeff), Expr::log(b.clone(), log_base)])
        };
        return Some(Expr::pow(arg, new_exp));
    }
    None
}

fn fold_const_rat_pow(b: &Expr, e: &Expr) -> Option<Expr> {
    let br = crate::canon::eval::as_rat(b)?;
    let er = crate::canon::eval::as_rat(e)?;
    if !br.is_positive() || er.is_integer() {
        return None;
    }
    let (prim, k) = rational_primitive_base(&br)?;
    if k.is_one() {
        return None;
    }
    let net = k.checked_mul(&er).ok()?;
    if net.denom().to_i64() == Some(2) && net.numer().to_i64() == Some(1) {
        return Some(Expr::func(FuncKind::Sqrt, vec![rat_expr(&prim)]));
    }
    if net.is_integer() {
        return Some(Expr::pow(rat_expr(&prim), rat_expr(&net)));
    }
    None
}

fn simplify_func(k: FuncKind, mut args: Vec<Expr>, var: &SymbolId, known_pos: &[Expr]) -> Expr {
    match k {
        FuncKind::Factorial if args.len() == 1 => {
            if let Some(n) = int_from_expr(&args[0])
                && (0..=20).contains(&n)
                && let Some(v) = (1i64..=n).try_fold(1i64, i64::checked_mul)
            {
                return Expr::int(v);
            }
            Expr::func(k, args)
        }
        FuncKind::Sqrt if args.len() == 1 => simplify_sqrt(args.remove(0), var),
        FuncKind::Root if args.len() == 2 => {
            let rad = args.remove(1);
            let deg = args.remove(0);
            simplify_root(deg, rad, var)
        }
        FuncKind::Abs if args.len() == 1 => {
            let mut inner = args.remove(0);
            if inner.free_symbols().contains(var)
                && let Some((num, den)) = extract_rat_poly(&inner, var)
                && den == UniPoly::one()
            {
                inner = num.to_expr(var);
            }
            if is_known_pos(&inner, known_pos) {
                return inner;
            }
            if let Ok(neg_i) = canon(&Expr::mul(vec![Expr::int(-1), inner.clone()]))
                && known_pos.iter().any(|k| expr_same(k, &neg_i, var))
            {
                return neg_i;
            }
            Expr::func(FuncKind::Abs, vec![inner])
        }
        FuncKind::Log if args.len() == 2 => {
            let base = args.remove(1);
            let arg = args.remove(0);
            simplify_log(arg, base, var, known_pos)
        }
        FuncKind::Ln if args.len() == 1 => {
            simplify_log(args.remove(0), Expr::constant(MathConst::E), var, known_pos)
        }
        FuncKind::Log10 if args.len() == 1 => {
            simplify_log(args.remove(0), Expr::int(10), var, known_pos)
        }
        _ => Expr::func(k, args),
    }
}

fn simplify_sqrt(rad: Expr, var: &SymbolId) -> Expr {
    if let Expr::Pow(b, e) = &rad
        && let Some(k) = int_from_expr(e)
        && k > 0
        && k % 2 == 0
    {
        let abs_b = Expr::func(FuncKind::Abs, vec![b.as_ref().clone()]);
        return if k == 2 {
            abs_b
        } else {
            Expr::pow(abs_b, Expr::int(k / 2))
        };
    }
    if rad.free_symbols().contains(var)
        && let Some((num, den)) = extract_rat_poly(&rad, var)
    {
        if den == UniPoly::one()
            && let Some(q) = exact_sqrt_unipoly(&num)
        {
            return Expr::func(FuncKind::Abs, vec![q.to_expr(var)]);
        }
        if let (Some(qn), Some(qd)) = (exact_sqrt_unipoly(&num), exact_sqrt_unipoly(&den)) {
            let frac = Expr::mul(vec![
                qn.to_expr(var),
                Expr::pow(qd.to_expr(var), Expr::int(-1)),
            ]);
            return Expr::func(FuncKind::Abs, vec![frac]);
        }
    }
    Expr::func(FuncKind::Sqrt, vec![rad])
}

fn simplify_root(deg: Expr, rad: Expr, var: &SymbolId) -> Expr {
    let Some(n) = int_from_expr(&deg).filter(|&v| v >= 2) else {
        return Expr::root(deg, rad);
    };
    if n == 2 {
        return simplify_sqrt(rad, var);
    }
    if let Expr::Pow(b, e) = &rad
        && let Some(k) = int_from_expr(e)
        && k > 0
        && k % n == 0
    {
        let m = k / n;
        let core = if n % 2 == 0 {
            Expr::func(FuncKind::Abs, vec![b.as_ref().clone()])
        } else {
            b.as_ref().clone()
        };
        return if m == 1 {
            core
        } else {
            Expr::pow(core, Expr::int(m))
        };
    }
    Expr::root(deg, rad)
}
