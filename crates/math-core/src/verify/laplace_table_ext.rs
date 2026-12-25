//! Extensions to the independent Laplace table: trig/hyperbolic linearization,
//! convolution integrals, and `integral_0^t h(tau)/tau dtau` verification.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::poly::multivar::MultiPoly;

use super::laplace_table::{direct_table, substitute};
use super::{diff, eval, trig_equiv};

const MAX_LINEARIZE_DEPTH: usize = 4;

/// Applies one exact algebraic trig/hyperbolic linearization identity when applicable.
pub(super) fn linearize_once(expr: &Expr, t: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Pow(base, exp) => linearize_power(base, exp, t),
        Expr::Mul(items) => linearize_product(items, t),
        _ => None,
    }
}

pub(super) fn direct_table_linearized(
    time: &Expr,
    t: &SymbolId,
    s: &SymbolId,
    depth: usize,
) -> Option<Expr> {
    if depth >= MAX_LINEARIZE_DEPTH {
        return None;
    }
    let rewritten = linearize_once(time, t)?;
    super::laplace_table::direct_table_with_depth(&rewritten, t, s, depth + 1)
}

fn f1(k: FuncKind, u: Expr) -> Expr {
    Expr::func(k, vec![u])
}
fn neg(e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e])
}
fn mul_i(c: i64, e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(c), e])
}

fn linearize_power(base: &Expr, exp: &Expr, t: &SymbolId) -> Option<Expr> {
    let Expr::Int(n) = exp else { return None };
    let n = n.to_i64()?;
    let Expr::Func(kind, args) = base else {
        return None;
    };
    let [u] = args.as_slice() else { return None };
    if !u.free_symbols().contains(t) {
        return None;
    }
    let u2 = mul_i(2, u.clone());
    let u3 = mul_i(3, u.clone());
    let half = Expr::pow(Expr::int(2), Expr::int(-1));
    let quarter = Expr::pow(Expr::int(4), Expr::int(-1));
    let (sc, inner) = match (kind, n) {
        (FuncKind::Cos, 2) => (half, vec![Expr::int(1), f1(FuncKind::Cos, u2)]),
        (FuncKind::Sin, 2) => (half, vec![Expr::int(1), neg(f1(FuncKind::Cos, u2))]),
        (FuncKind::Cos, 3) => (
            quarter,
            vec![
                mul_i(3, f1(FuncKind::Cos, u.clone())),
                f1(FuncKind::Cos, u3),
            ],
        ),
        (FuncKind::Sin, 3) => (
            quarter,
            vec![
                mul_i(3, f1(FuncKind::Sin, u.clone())),
                neg(f1(FuncKind::Sin, u3)),
            ],
        ),
        (FuncKind::Cosh, 2) => (half, vec![Expr::int(1), f1(FuncKind::Cosh, u2)]),
        (FuncKind::Sinh, 2) => (half, vec![f1(FuncKind::Cosh, u2), Expr::int(-1)]),
        (FuncKind::Cosh, 3) => (
            quarter,
            vec![
                mul_i(3, f1(FuncKind::Cosh, u.clone())),
                f1(FuncKind::Cosh, u3),
            ],
        ),
        (FuncKind::Sinh, 3) => (
            quarter,
            vec![
                f1(FuncKind::Sinh, u3),
                mul_i(-3, f1(FuncKind::Sinh, u.clone())),
            ],
        ),
        _ => return None,
    };
    Some(Expr::mul(vec![sc, Expr::add(inner)]))
}

fn linearize_product(items: &[Expr], t: &SymbolId) -> Option<Expr> {
    for (idx, item) in items.iter().enumerate() {
        if let Expr::Pow(b, e) = item
            && let Some(expanded) = linearize_power(b, e, t)
        {
            return Some(distribute_replacement(items, idx, expanded));
        }
    }
    let has_trig = items
        .iter()
        .any(|e| matches!(e, Expr::Func(FuncKind::Sin | FuncKind::Cos, _)));
    if has_trig {
        for (idx, item) in items.iter().enumerate() {
            if let Expr::Func(k @ (FuncKind::Sinh | FuncKind::Cosh), args) = item
                && let [u] = args.as_slice()
                && u.free_symbols().contains(t)
            {
                let half = Expr::pow(Expr::int(2), Expr::int(-1));
                let ep = Expr::pow(Expr::constant(MathConst::E), u.clone());
                let em = Expr::pow(
                    Expr::constant(MathConst::E),
                    Expr::mul(vec![Expr::int(-1), u.clone()]),
                );
                let second = if *k == FuncKind::Cosh {
                    em
                } else {
                    Expr::mul(vec![Expr::int(-1), em])
                };
                let repl = Expr::mul(vec![half, Expr::add(vec![ep, second])]);
                return Some(distribute_replacement(items, idx, repl));
            }
        }
    }
    let idxs: Vec<usize> = items
        .iter()
        .enumerate()
        .filter_map(|(i, e)| {
            matches!(
                e,
                Expr::Func(
                    FuncKind::Sin | FuncKind::Cos | FuncKind::Sinh | FuncKind::Cosh,
                    args
                ) if args.len() == 1 && args[0].free_symbols().contains(t)
            )
            .then_some(i)
        })
        .collect();
    if idxs.len() >= 2
        && let Some(pair) = product_to_sum(&items[idxs[0]], &items[idxs[1]])
    {
        let mut rest: Vec<Expr> = items
            .iter()
            .enumerate()
            .filter(|(k, _)| *k != idxs[0] && *k != idxs[1])
            .map(|(_, e)| e.clone())
            .collect();
        return Some(distribute_sum(&mut rest, pair));
    }
    None
}

fn distribute_replacement(items: &[Expr], idx: usize, repl: Expr) -> Expr {
    let mut rest: Vec<Expr> = items
        .iter()
        .enumerate()
        .filter(|(k, _)| *k != idx)
        .map(|(_, e)| e.clone())
        .collect();
    distribute_sum(&mut rest, repl)
}

fn distribute_sum(rest: &mut Vec<Expr>, factor: Expr) -> Expr {
    let (scale, terms): (Option<Expr>, Vec<Expr>) = match factor {
        Expr::Add(xs) => (None, xs),
        Expr::Mul(mut xs) => {
            if let Some(pos) = xs.iter().position(|e| matches!(e, Expr::Add(_))) {
                let Expr::Add(inner) = xs.remove(pos) else {
                    return Expr::mul(xs);
                };
                (Some(Expr::mul(xs)), inner)
            } else {
                rest.push(Expr::mul(xs));
                return Expr::mul(rest.clone());
            }
        }
        other => {
            rest.push(other);
            return Expr::mul(rest.clone());
        }
    };
    let expanded: Vec<Expr> = terms
        .into_iter()
        .map(|term| {
            let mut m = rest.clone();
            if let Some(sc) = &scale {
                if let Expr::Mul(sc_items) = sc {
                    m.extend(sc_items.iter().cloned());
                } else {
                    m.push(sc.clone());
                }
            }
            if let Expr::Mul(t_items) = term {
                m.extend(t_items);
            } else {
                m.push(term);
            }
            Expr::mul(m)
        })
        .collect();
    Expr::add(expanded)
}

fn product_to_sum(a: &Expr, b: &Expr) -> Option<Expr> {
    let (Expr::Func(ka, aa), Expr::Func(kb, ab)) = (a, b) else {
        return None;
    };
    let ([u], [v]) = (aa.as_slice(), ab.as_slice()) else {
        return None;
    };
    let s = Expr::add(vec![u.clone(), v.clone()]);
    let d = Expr::add(vec![u.clone(), neg(v.clone())]);
    let half = Expr::pow(Expr::int(2), Expr::int(-1));
    let terms = match (ka, kb) {
        (FuncKind::Sin, FuncKind::Cos) => vec![f1(FuncKind::Sin, s), f1(FuncKind::Sin, d)],
        (FuncKind::Cos, FuncKind::Sin) => vec![f1(FuncKind::Sin, s), neg(f1(FuncKind::Sin, d))],
        (FuncKind::Cos, FuncKind::Cos) => vec![f1(FuncKind::Cos, s), f1(FuncKind::Cos, d)],
        (FuncKind::Sin, FuncKind::Sin) => vec![f1(FuncKind::Cos, d), neg(f1(FuncKind::Cos, s))],
        (FuncKind::Sinh, FuncKind::Cosh) => vec![f1(FuncKind::Sinh, s), f1(FuncKind::Sinh, d)],
        (FuncKind::Cosh, FuncKind::Sinh) => vec![f1(FuncKind::Sinh, s), neg(f1(FuncKind::Sinh, d))],
        (FuncKind::Cosh, FuncKind::Cosh) => vec![f1(FuncKind::Cosh, s), f1(FuncKind::Cosh, d)],
        (FuncKind::Sinh, FuncKind::Sinh) => vec![f1(FuncKind::Cosh, s), neg(f1(FuncKind::Cosh, d))],
        _ => return None,
    };
    Some(Expr::mul(vec![half, Expr::add(terms)]))
}

fn flatten_mul_conv(expr: &Expr, out: &mut Vec<Expr>) {
    if let Expr::Mul(xs) = expr {
        for x in xs {
            flatten_mul_conv(x, out);
        }
    } else {
        out.push(expr.clone());
    }
}

/// Verifies convolution `L[integral_0^t f(t - tau) * g(tau) dtau] = F(s) * G(s)`.
pub(super) fn convolution_table(
    body: &Expr,
    tau: &SymbolId,
    t: &SymbolId,
    s: &SymbolId,
) -> Option<Expr> {
    let u_sym = SymbolId::new("#conv_u");
    let mut factors = Vec::new();
    flatten_mul_conv(body, &mut factors);
    let mut f_factors = Vec::new();
    let mut g_factors = Vec::new();
    for fac in &factors {
        if !fac.free_symbols().contains(t) {
            g_factors.push(fac.clone());
        } else {
            let rewritten = rewrite_t_minus_tau(fac, t, tau, &u_sym)?;
            if rewritten.free_symbols().contains(tau) || rewritten.free_symbols().contains(t) {
                return None;
            }
            f_factors.push(rewritten);
        }
    }
    if f_factors.is_empty() {
        return None;
    }
    let f_expr = Expr::mul(f_factors);
    let g_expr = if g_factors.is_empty() {
        Expr::int(1)
    } else {
        Expr::mul(g_factors)
    };
    let f_lap = direct_table(&f_expr, &u_sym, s)?;
    let g_lap = direct_table(&g_expr, tau, s)?;
    Some(Expr::mul(vec![f_lap, g_lap]))
}

/// Rewrites polynomial subexpressions of `(t - tau)` into `u` without invoking `canon`.
fn rewrite_t_minus_tau(expr: &Expr, t: &SymbolId, tau: &SymbolId, u: &SymbolId) -> Option<Expr> {
    if !expr.free_symbols().contains(t) && !expr.free_symbols().contains(tau) {
        return Some(expr.clone());
    }
    if let Ok(Some(poly)) = MultiPoly::from_expr(expr) {
        let shifted = substitute(
            expr,
            &Expr::Symbol(t.clone()),
            &Expr::add(vec![Expr::Symbol(u.clone()), Expr::Symbol(tau.clone())]),
        );
        if let Ok(Some(sp)) = MultiPoly::from_expr(&shifted) {
            let _ = poly;
            let e = sp.to_expr();
            return (!e.free_symbols().contains(tau)).then_some(e);
        }
    }
    match expr {
        Expr::Pow(b, e) => Some(Expr::pow(
            rewrite_t_minus_tau(b, t, tau, u)?,
            rewrite_t_minus_tau(e, t, tau, u)?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| rewrite_t_minus_tau(x, t, tau, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| rewrite_t_minus_tau(x, t, tau, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Func(k, args) => Some(Expr::func(
            *k,
            args.iter()
                .map(|a| rewrite_t_minus_tau(a, t, tau, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => None,
    }
}

/// Independent theorem check for `L[integral_0^t h(tau)/tau dtau] = F(s)`:
/// checks `h(0) == 0`, `-d/ds (s * F(s)) == L[h](s)`, and algebraic decay `lim_{s->inf} s*F(s) = 0`.
pub(super) fn verify_integral_over_var(
    time: &Expr,
    t: &SymbolId,
    s: &SymbolId,
    claimed: &Expr,
) -> bool {
    let Expr::Integral {
        body,
        var: Some(tau),
        bounds: Some((low, high)),
    } = time
    else {
        return false;
    };
    if !eval::equivalent(low, &Expr::int(0)) || high.as_ref() != &Expr::Symbol(t.clone()) {
        return false;
    }
    let Some(h) = strip_div_var(body, tau) else {
        return false;
    };
    if h.free_symbols().contains(t) {
        return false;
    }
    let h_at_zero = substitute(&h, &Expr::Symbol(tau.clone()), &Expr::int(0));
    if !trig_equiv::equivalent(&h_at_zero, &Expr::int(0)) {
        return false;
    }
    let Some(h_lap) = direct_table(&h, tau, s) else {
        return false;
    };
    let Some(g_s) = strip_div_var(claimed, s) else {
        return false;
    };
    let Ok(ds) = diff::differentiate(&g_s, s) else {
        return false;
    };
    let neg_ds = Expr::mul(vec![Expr::int(-1), ds]);
    if !trig_equiv::equivalent(&neg_ds, &h_lap) {
        return false;
    }
    vanishes_at_pos_inf(claimed, s)
}

fn strip_div_var(body: &Expr, tau: &SymbolId) -> Option<Expr> {
    match body {
        Expr::Add(terms) => {
            let stripped = terms
                .iter()
                .map(|t| strip_div_var(t, tau))
                .collect::<Option<Vec<_>>>()?;
            Some(Expr::add(stripped))
        }
        Expr::Mul(items) => {
            let mut found = false;
            let mut rest = Vec::with_capacity(items.len());
            for item in items {
                if !found
                    && let Expr::Pow(b, e) = item
                    && b.as_ref() == &Expr::Symbol(tau.clone())
                    && matches!(e.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
                {
                    found = true;
                } else {
                    rest.push(item.clone());
                }
            }
            found.then(|| Expr::mul(rest))
        }
        Expr::Pow(b, e)
            if b.as_ref() == &Expr::Symbol(tau.clone())
                && matches!(e.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1)) =>
        {
            Some(Expr::int(1))
        }
        _ => None,
    }
}

/// Proves algebraically that `s * claimed` tends to `0` as `s -> +inf` when `claimed`
/// is a sum of `(c / s) * ln(P(s)/Q(s))` with `deg(P) == deg(Q)` and equal leading coeffs.
fn vanishes_at_pos_inf(claimed: &Expr, s: &SymbolId) -> bool {
    match claimed {
        Expr::Add(xs) => xs.iter().all(|term| term_vanishes(term, s)),
        other => term_vanishes(other, s),
    }
}

fn term_vanishes(term: &Expr, s: &SymbolId) -> bool {
    let factors: &[Expr] = match term {
        Expr::Mul(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let mut has_inv_s = false;
    let mut ln_arg = None;
    for f in factors {
        if !f.free_symbols().contains(s) {
            continue;
        }
        if !has_inv_s
            && let Expr::Pow(b, e) = f
            && b.as_ref() == &Expr::Symbol(s.clone())
            && matches!(e.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
        {
            has_inv_s = true;
        } else if let Expr::Func(FuncKind::Ln, args) = f
            && let [arg] = args.as_slice()
            && ln_arg.is_none()
        {
            ln_arg = Some(arg);
        } else {
            return false;
        }
    }
    if !has_inv_s {
        return false;
    }
    let Some(arg) = ln_arg else { return false };
    let Some((num, den)) = split_ratio(arg, s) else {
        return false;
    };
    let Ok(Some(pn)) = MultiPoly::from_expr(&num) else {
        return false;
    };
    let Ok(Some(pd)) = MultiPoly::from_expr(&den) else {
        return false;
    };
    let dn = pn.degree_in(s);
    let dd = pd.degree_in(s);
    if dn == 0 || dn != dd {
        return false;
    }
    let Some(lc_n) = pn.coeffs_in(s).get(&dn).cloned() else {
        return false;
    };
    let Some(lc_d) = pd.coeffs_in(s).get(&dd).cloned() else {
        return false;
    };
    eval::equivalent(&lc_n.to_expr(), &lc_d.to_expr())
}

fn split_ratio(arg: &Expr, s: &SymbolId) -> Option<(Expr, Expr)> {
    let factors: &[Expr] = match arg {
        Expr::Mul(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let mut num = Vec::new();
    let mut den = Vec::new();
    for f in factors {
        if let Expr::Pow(b, e) = f
            && let Expr::Int(k) = e.as_ref()
            && let Some(kv) = k.to_i64()
            && kv < 0
        {
            den.push(Expr::pow(b.as_ref().clone(), Expr::int(-kv)));
        } else {
            num.push(f.clone());
        }
    }
    let den_e = Expr::mul(den);
    if !den_e.free_symbols().contains(s) {
        return None;
    }
    Some((Expr::mul(num), den_e))
}
