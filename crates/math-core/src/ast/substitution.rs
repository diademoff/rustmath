//! Simultaneous capture-avoiding substitution for the expression IR.
//! A replacement is inserted as a value and never visited a second time.

use super::binders::{call_args, tuple_vars};
use super::{Expr, RelOp, SymbolId};
use std::collections::BTreeMap;

type Bindings = BTreeMap<SymbolId, Expr>;

pub(crate) fn substitute(expr: &Expr, values: &Bindings) -> Expr {
    if values.is_empty() {
        return expr.clone();
    }
    let sub = |e: &Expr| substitute(e, values);
    let map = |es: &[Expr]| es.iter().map(sub).collect();
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Opaque(_) => expr.clone(),
        Expr::Symbol(s) => values.get(s).unwrap_or(expr).clone(),
        Expr::Pow(b, e) => Expr::pow(sub(b), sub(e)),
        Expr::Mul(xs) => Expr::mul(map(xs)),
        Expr::Add(xs) => Expr::add(map(xs)),
        Expr::Func(k, args) => Expr::func(*k, map(args)),
        Expr::Rel(op, l, r) => Expr::rel(*op, sub(l), sub(r)),
        Expr::System(xs) => Expr::system(map(xs)),
        Expr::Matrix(rows) => Expr::matrix(rows.iter().map(|r| map(r)).collect()),
        Expr::Det(e) => Expr::det(sub(e)),
        Expr::FuncCall { name, order, args } => {
            if *order == 0
                && let Some(bound) = substitute_call(name, args, values)
            {
                return bound;
            }
            Expr::func_call(name.clone(), *order, map(args))
        }
        Expr::Sum { .. }
        | Expr::Limit { .. }
        | Expr::EvalBar { .. }
        | Expr::Integral { .. }
        | Expr::Deriv { .. } => substitute_scoped(expr, values),
    }
}

fn substitute_scoped(expr: &Expr, values: &Bindings) -> Expr {
    let sub = |e: &Expr| substitute(e, values);
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => {
            let mut vars = [var.clone()];
            let body = scoped(body, &mut vars, values);
            let [index] = vars;
            Expr::sum(body, index, sub(lower), sub(upper))
        }
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => {
            let mut index = var.clone();
            let body = scoped(body, index.as_mut_slice(), values);
            Expr::limit(body, index, sub(point), *dir)
        }
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => {
            let mut index = var.clone();
            let body = scoped(body, index.as_mut_slice(), values);
            Expr::eval_bar(body, index, sub(lower), sub(upper))
        }
        Expr::Integral {
            body,
            var,
            bounds: Some((lo, hi)),
        } => {
            let mut index = var.clone();
            let body = scoped(body, index.as_mut_slice(), values);
            Expr::integral(body, index, Some((sub(lo), sub(hi))))
        }
        Expr::Deriv { body, var, order } => {
            calculus(body, var, values, |b, v| Expr::deriv(b, v, *order))
        }
        Expr::Integral {
            body,
            var,
            bounds: None,
        } => calculus(body, var, values, |b, v| Expr::integral(b, v, None)),
        _ => expr.clone(),
    }
}

// The independent variable of a derivative or primitive is also an argument of its
// result. Specializing it inside the body first would differentiate a constant.
fn calculus(
    body: &Expr,
    var: &Option<SymbolId>,
    values: &Bindings,
    build: impl FnOnce(Expr, Option<SymbolId>) -> Expr,
) -> Expr {
    let Some(symbol) = var else {
        return build(substitute(body, values), None);
    };
    let mut vars = [symbol.clone()];
    let body = scoped(body, &mut vars, values);
    let [index] = vars;
    let result = build(body, Some(index.clone()));
    let value = values
        .get(symbol)
        .cloned()
        .unwrap_or_else(|| Expr::Symbol(symbol.clone()));
    if value == Expr::Symbol(index.clone()) {
        return result;
    }
    Expr::func_call(
        SymbolId::new("eval_where"),
        0,
        vec![result, Expr::rel(RelOp::Eq, Expr::Symbol(index), value)],
    )
}

fn substitute_call(name: &SymbolId, args: &[Expr], values: &Bindings) -> Option<Expr> {
    if !matches!(
        name.as_str(),
        "set_builder"
            | "exists_rel"
            | "forall_rel"
            | "exists_uniq_rel"
            | "nexists_rel"
            | "opt_min"
            | "opt_max"
            | "opt_argmin"
            | "opt_argmax"
    ) {
        return None;
    }
    let [binder, body] = args else {
        return None;
    };
    let (var, dom) = match call_args(binder, "set_in", 2) {
        Some([v, d]) => (v, Some(d)),
        _ => (binder, None),
    };
    let mut vars = match var {
        Expr::Symbol(s) => vec![s.clone()],
        _ => tuple_vars(var)?,
    };
    let body = scoped(body, &mut vars, values);
    let var = if let [s] = vars.as_slice() {
        Expr::Symbol(s.clone())
    } else {
        Expr::func_call(
            SymbolId::new("tuple_expr"),
            0,
            vars.into_iter().map(Expr::Symbol).collect(),
        )
    };
    let binder = match dom {
        Some(d) => Expr::func_call(SymbolId::new("set_in"), 0, vec![var, substitute(d, values)]),
        None => var,
    };
    Some(Expr::func_call(name.clone(), 0, vec![binder, body]))
}

fn scoped(body: &Expr, bound: &mut [SymbolId], values: &Bindings) -> Expr {
    let mut inner = values.clone();
    for var in bound.iter() {
        inner.remove(var);
    }
    if inner.is_empty() {
        return body.clone();
    }
    let names = body.free_symbols();
    let mut reserved = names.clone();
    reserved.extend(bound.iter().cloned());
    reserved.extend(values.keys().cloned());
    for expr in values.values() {
        reserved.extend(expr.free_symbols());
    }
    for var in bound {
        if inner
            .iter()
            .any(|(s, e)| names.contains(s) && e.free_symbols().contains(var))
        {
            let mut i = 0;
            let fresh = loop {
                i += 1;
                let id = SymbolId::new(format!("{var}_{i}"));
                if reserved.insert(id.clone()) {
                    break id;
                }
            };
            inner.insert(var.clone(), Expr::Symbol(fresh.clone()));
            *var = fresh;
        }
    }
    substitute(body, &inner)
}
