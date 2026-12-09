//! Exponential monomial merging and circular product-to-sum linearization for
//! `verify::trig_equiv`.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::poly::multivar::{Monomial, MultiPoly};

use super::trig_equiv_angles::{self, add_expr, atom, mul_expr};
use super::trig_equiv_ext::bounded;

/// Normalizes a sum of exponential arguments (e.g. `x + x -> 2*x`, `sin(x) - sin(x) -> 0`).
pub(super) fn normalize_exp_sum(exponents: Vec<Expr>) -> Expr {
    let sum = add_expr(exponents);
    if let Ok(Some(poly)) = MultiPoly::from_expr(&sum) {
        return poly.to_expr();
    }
    let mut atom_table = BTreeMap::new();
    let abstracted = abstract_non_poly(&sum, &mut atom_table);
    if let Ok(Some(poly)) = MultiPoly::from_expr(&abstracted) {
        return restore_atoms(&poly.to_expr(), &atom_table);
    }
    sum
}

fn abstract_non_poly(expr: &Expr, table: &mut BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => expr.clone(),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| abstract_non_poly(item, table))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| abstract_non_poly(item, table))
                .collect(),
        ),
        Expr::Pow(base, exp) if trig_equiv_angles::integer(exp).is_some_and(|n| n >= 0) => {
            Expr::pow(abstract_non_poly(base, table), exp.as_ref().clone())
        }
        other => {
            let key = atom("\u{1}eatom", other);
            table.entry(key.clone()).or_insert_with(|| other.clone());
            Expr::Symbol(key)
        }
    }
}

fn restore_atoms(expr: &Expr, table: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(name) => table.get(name).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(items) => Expr::add(items.iter().map(|i| restore_atoms(i, table)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| restore_atoms(i, table)).collect()),
        Expr::Pow(base, exp) => Expr::pow(restore_atoms(base, table), restore_atoms(exp, table)),
        other => other.clone(),
    }
}

/// Collects `(exp_atom, normalized_exponent)` pairs for every `e` / `e^u` node.
pub(super) fn collect_exp_atoms(expr: &Expr, out: &mut BTreeMap<SymbolId, Expr>) {
    match expr {
        Expr::Const(MathConst::E) => {
            let one = Expr::int(1);
            out.entry(atom("\u{1}exp", &one)).or_insert(one);
        }
        Expr::Pow(base, exp) => {
            if matches!(base.as_ref(), Expr::Const(MathConst::E)) {
                let norm = normalize_exp_sum(vec![exp.as_ref().clone()]);
                if !trig_equiv_angles::is_zero_const(&norm) {
                    out.entry(atom("\u{1}exp", &norm)).or_insert(norm);
                }
            } else if let Expr::Pow(inner, power) = base.as_ref()
                && matches!(inner.as_ref(), Expr::Const(MathConst::E))
            {
                let combined = mul_expr(vec![exp.as_ref().clone(), power.as_ref().clone()]);
                let norm = normalize_exp_sum(vec![combined]);
                if !trig_equiv_angles::is_zero_const(&norm) {
                    out.entry(atom("\u{1}exp", &norm)).or_insert(norm);
                }
            }
            collect_exp_atoms(base, out);
            collect_exp_atoms(exp, out);
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_exp_atoms(item, out);
            }
        }
        Expr::Func(_, args) => {
            for arg in args {
                collect_exp_atoms(arg, out);
            }
        }
        _ => {}
    }
}

/// Combines products and powers of `e^u` inside every monomial (`e^a * e^b -> e^(a+b)`).
pub(super) fn reduce_exps(
    poly: &MultiPoly,
    exp_map: &BTreeMap<SymbolId, Expr>,
) -> Option<MultiPoly> {
    if exp_map.is_empty() {
        return Some(poly.clone());
    }
    let mut total = MultiPoly::zero();
    for (monomial, coeff) in poly.terms() {
        let mut exp_terms = Vec::new();
        let mut exp_count = 0u32;
        let mut rest = Monomial::new();
        for (var, &power) in monomial {
            if let Some(arg) = exp_map.get(var) {
                exp_count = exp_count.saturating_add(power);
                let scaled = if power == 1 {
                    arg.clone()
                } else {
                    mul_expr(vec![Expr::int(i64::from(power)), arg.clone()])
                };
                exp_terms.push(scaled);
            } else {
                rest.insert(var.clone(), power);
            }
        }
        let target = if exp_count >= 2 {
            let sum = normalize_exp_sum(exp_terms);
            if !trig_equiv_angles::is_zero_const(&sum) {
                let sym = atom("\u{1}exp", &sum);
                *rest.entry(sym).or_insert(0) += 1;
            }
            rest
        } else {
            monomial.clone()
        };
        let mut single = BTreeMap::new();
        single.insert(target, coeff.clone());
        let term = MultiPoly::from_terms(single).ok()?;
        total = bounded(total.checked_add(&term).ok()?)?;
    }
    Some(total)
}

const MAX_LIN_PASSES: usize = 4;
const MAX_LIN_TERMS: usize = 64;

/// Linearizes circular trig powers (`sin^n`/`cos^n` for `2 <= n <= 4`) and
/// products (`sin*cos`, `cos*cos`, `sin*sin`) into exact sums so high-frequency
/// and multi-factor trig identities verify in O(1).
pub(super) fn linearize_trig_products(expr: &Expr) -> Expr {
    let mut current = expr.clone();
    for _ in 0..MAX_LIN_PASSES {
        let next = linearize_pass(&current);
        if next == current || term_count(&next) > MAX_LIN_TERMS {
            break;
        }
        current = next;
    }
    current
}

fn term_count(expr: &Expr) -> usize {
    match expr {
        Expr::Add(items) => items.iter().map(term_count).sum(),
        _ => 1,
    }
}

fn linearize_pass(expr: &Expr) -> Expr {
    match expr {
        Expr::Add(items) => Expr::add(items.iter().map(linearize_pass).collect()),
        Expr::Mul(items) => {
            let rewritten: Vec<Expr> = items.iter().map(linearize_pass).collect();
            linearize_mul(rewritten)
        }
        Expr::Pow(base, exp) => {
            let base = linearize_pass(base);
            let exp = linearize_pass(exp);
            if let Some(reduced) = lower_trig_power(&base, &exp) {
                return reduced;
            }
            Expr::pow(base, exp)
        }
        Expr::Func(kind, args) => Expr::func(*kind, args.iter().map(linearize_pass).collect()),
        other => other.clone(),
    }
}

fn lower_trig_power(base: &Expr, exp: &Expr) -> Option<Expr> {
    let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = base else {
        return None;
    };
    let [u] = args.as_slice() else {
        return None;
    };
    let n = trig_equiv_angles::integer(exp)?;
    let two_u = scale_angle(u, 2);
    let three_u = scale_angle(u, 3);
    let four_u = scale_angle(u, 4);
    let sin_fn = |a| Expr::func(FuncKind::Sin, vec![a]);
    let cos_fn = |a| Expr::func(FuncKind::Cos, vec![a]);
    let neg = |e| Expr::mul(vec![Expr::int(-1), e]);
    match (*kind, n) {
        (FuncKind::Cos, 2) => Some(Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::add(vec![Expr::int(1), cos_fn(two_u)]),
        ])),
        (FuncKind::Sin, 2) => Some(Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::add(vec![Expr::int(1), neg(cos_fn(two_u))]),
        ])),
        (FuncKind::Cos, 3) => Some(Expr::mul(vec![
            Expr::rat(1, 4),
            Expr::add(vec![
                Expr::mul(vec![Expr::int(3), cos_fn(u.clone())]),
                cos_fn(three_u),
            ]),
        ])),
        (FuncKind::Sin, 3) => Some(Expr::mul(vec![
            Expr::rat(1, 4),
            Expr::add(vec![
                Expr::mul(vec![Expr::int(3), sin_fn(u.clone())]),
                neg(sin_fn(three_u)),
            ]),
        ])),
        (FuncKind::Cos, 4) => Some(Expr::mul(vec![
            Expr::rat(1, 8),
            Expr::add(vec![
                Expr::int(3),
                Expr::mul(vec![Expr::int(4), cos_fn(two_u)]),
                cos_fn(four_u),
            ]),
        ])),
        (FuncKind::Sin, 4) => Some(Expr::mul(vec![
            Expr::rat(1, 8),
            Expr::add(vec![
                Expr::int(3),
                Expr::mul(vec![Expr::int(-4), cos_fn(two_u)]),
                cos_fn(four_u),
            ]),
        ])),
        _ => None,
    }
}

fn scale_angle(u: &Expr, k: i64) -> Expr {
    if let Ok(Some(poly)) = MultiPoly::from_expr(u)
        && let Ok(scaled) = poly.checked_scale(&crate::num::Rat::from_i64(k))
    {
        return scaled.to_expr();
    }
    mul_expr(vec![Expr::int(k), u.clone()])
}

fn has_circular_trig(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sin | FuncKind::Cos, args) if args.len() == 1)
        || expr.any_child(has_circular_trig)
}

fn linearize_mul(mut items: Vec<Expr>) -> Expr {
    let mut flat = Vec::with_capacity(items.len());
    for item in items.drain(..) {
        if let Expr::Mul(inner) = item {
            flat.extend(inner);
        } else {
            flat.push(item);
        }
    }
    if let Some(add_pos) = flat.iter().position(|f| matches!(f, Expr::Add(_)))
        && flat.iter().any(has_circular_trig)
        && let Expr::Add(terms) = &flat[add_pos]
        && terms.len() <= 12
    {
        let Expr::Add(terms) = flat.remove(add_pos) else {
            return Expr::mul(flat);
        };
        let mut expanded = Vec::with_capacity(terms.len());
        for term in terms {
            let mut factors = flat.clone();
            factors.push(term);
            expanded.push(linearize_mul(factors));
        }
        return Expr::add(expanded);
    }
    let mut trig_indices = Vec::new();
    for (idx, item) in flat.iter().enumerate() {
        if matches!(item, Expr::Func(FuncKind::Sin | FuncKind::Cos, args) if args.len() == 1) {
            trig_indices.push(idx);
            if trig_indices.len() == 2 {
                break;
            }
        }
    }
    if trig_indices.len() < 2 {
        return if flat.len() == 1 {
            flat.remove(0)
        } else {
            Expr::mul(flat)
        };
    }
    let (i, j) = (trig_indices[0], trig_indices[1]);
    let second = flat.remove(j);
    let first = flat.remove(i);
    let expanded =
        product_to_sum(&first, &second).unwrap_or_else(|| Expr::mul(vec![first, second]));
    if flat.is_empty() {
        expanded
    } else {
        flat.push(expanded);
        Expr::mul(flat)
    }
}

fn product_to_sum(left: &Expr, right: &Expr) -> Option<Expr> {
    let (Expr::Func(k1, a1), Expr::Func(k2, a2)) = (left, right) else {
        return None;
    };
    let ([u], [v]) = (a1.as_slice(), a2.as_slice()) else {
        return None;
    };
    let sum = combine_linear(u, v, true);
    let diff = combine_linear(u, v, false);
    let half = Expr::rat(1, 2);
    let body = match (*k1, *k2) {
        (FuncKind::Sin, FuncKind::Cos) => Expr::add(vec![
            Expr::func(FuncKind::Sin, vec![sum]),
            Expr::func(FuncKind::Sin, vec![diff]),
        ]),
        (FuncKind::Cos, FuncKind::Sin) => Expr::add(vec![
            Expr::func(FuncKind::Sin, vec![sum]),
            Expr::mul(vec![Expr::int(-1), Expr::func(FuncKind::Sin, vec![diff])]),
        ]),
        (FuncKind::Cos, FuncKind::Cos) => Expr::add(vec![
            Expr::func(FuncKind::Cos, vec![diff]),
            Expr::func(FuncKind::Cos, vec![sum]),
        ]),
        (FuncKind::Sin, FuncKind::Sin) => Expr::add(vec![
            Expr::func(FuncKind::Cos, vec![diff]),
            Expr::mul(vec![Expr::int(-1), Expr::func(FuncKind::Cos, vec![sum])]),
        ]),
        _ => return None,
    };
    Some(Expr::mul(vec![half, body]))
}

fn combine_linear(u: &Expr, v: &Expr, plus: bool) -> Expr {
    if let (Ok(Some(pu)), Ok(Some(pv))) = (MultiPoly::from_expr(u), MultiPoly::from_expr(v)) {
        let combined = if plus {
            pu.checked_add(&pv)
        } else {
            pu.checked_sub(&pv)
        };
        if let Ok(poly) = combined {
            return poly.to_expr();
        }
    }
    if plus {
        add_expr(vec![u.clone(), v.clone()])
    } else {
        add_expr(vec![u.clone(), mul_expr(vec![Expr::int(-1), v.clone()])])
    }
}
