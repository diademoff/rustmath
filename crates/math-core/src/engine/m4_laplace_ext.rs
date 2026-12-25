//! Extended direct Laplace transforms: trig/hyperbolic linearization,
//! convolution integrals, and `integral_0^t h(tau)/tau dtau`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;

use super::m4_laplace::direct_transform_depth;
use super::ode;

/// Applies one exact trig/hyperbolic linearization rewrite when needed.
pub(super) fn linearize_once(expr: &Expr, t: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Pow(base, exp) => linearize_power(base, exp, t),
        Expr::Mul(items) => linearize_product(items, t),
        _ => None,
    }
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
    canon(&Expr::mul(vec![sc, Expr::add(inner)])).ok()
}

fn linearize_product(items: &[Expr], t: &SymbolId) -> Option<Expr> {
    for (idx, item) in items.iter().enumerate() {
        if let Expr::Pow(b, e) = item
            && let Some(expanded) = linearize_power(b, e, t)
        {
            return distribute_replacement(items, idx, expanded);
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
                return distribute_replacement(items, idx, repl);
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
        return distribute_sum(&mut rest, pair);
    }
    None
}

fn distribute_replacement(items: &[Expr], idx: usize, repl: Expr) -> Option<Expr> {
    let mut rest: Vec<Expr> = items
        .iter()
        .enumerate()
        .filter(|(k, _)| *k != idx)
        .map(|(_, e)| e.clone())
        .collect();
    distribute_sum(&mut rest, repl)
}

fn distribute_sum(rest: &mut Vec<Expr>, factor: Expr) -> Option<Expr> {
    let (scale, terms): (Option<Expr>, Vec<Expr>) = match factor {
        Expr::Add(xs) => (None, xs),
        Expr::Mul(mut xs) => {
            if let Some(pos) = xs.iter().position(|e| matches!(e, Expr::Add(_))) {
                let Expr::Add(inner) = xs.remove(pos) else {
                    return None;
                };
                (Some(Expr::mul(xs)), inner)
            } else {
                rest.push(Expr::mul(xs));
                return canon(&Expr::mul(rest.clone())).ok();
            }
        }
        other => {
            rest.push(other);
            return canon(&Expr::mul(rest.clone())).ok();
        }
    };
    let expanded: Vec<Expr> = terms
        .into_iter()
        .map(|term| {
            let mut m = rest.clone();
            if let Some(sc) = &scale {
                m.push(sc.clone());
            }
            m.push(term);
            Expr::mul(m)
        })
        .collect();
    canon(&Expr::add(expanded)).ok()
}

fn product_to_sum(a: &Expr, b: &Expr) -> Option<Expr> {
    let (Expr::Func(ka, aa), Expr::Func(kb, ab)) = (a, b) else {
        return None;
    };
    let ([u], [v]) = (aa.as_slice(), ab.as_slice()) else {
        return None;
    };
    let sum = Expr::add(vec![u.clone(), v.clone()]);
    let diff = Expr::add(vec![u.clone(), Expr::mul(vec![Expr::int(-1), v.clone()])]);
    let half = Expr::pow(Expr::int(2), Expr::int(-1));
    let pair = match (ka, kb) {
        (FuncKind::Sin, FuncKind::Cos) => Expr::add(vec![
            Expr::func(FuncKind::Sin, vec![sum]),
            Expr::func(FuncKind::Sin, vec![diff]),
        ]),
        (FuncKind::Cos, FuncKind::Sin) => Expr::add(vec![
            Expr::func(FuncKind::Sin, vec![sum]),
            Expr::mul(vec![Expr::int(-1), Expr::func(FuncKind::Sin, vec![diff])]),
        ]),
        (FuncKind::Cos, FuncKind::Cos) => Expr::add(vec![
            Expr::func(FuncKind::Cos, vec![sum]),
            Expr::func(FuncKind::Cos, vec![diff]),
        ]),
        (FuncKind::Sin, FuncKind::Sin) => Expr::add(vec![
            Expr::func(FuncKind::Cos, vec![diff]),
            Expr::mul(vec![Expr::int(-1), Expr::func(FuncKind::Cos, vec![sum])]),
        ]),
        (FuncKind::Sinh, FuncKind::Cosh) => Expr::add(vec![
            Expr::func(FuncKind::Sinh, vec![sum]),
            Expr::func(FuncKind::Sinh, vec![diff]),
        ]),
        (FuncKind::Cosh, FuncKind::Sinh) => Expr::add(vec![
            Expr::func(FuncKind::Sinh, vec![sum]),
            Expr::mul(vec![Expr::int(-1), Expr::func(FuncKind::Sinh, vec![diff])]),
        ]),
        (FuncKind::Cosh, FuncKind::Cosh) => Expr::add(vec![
            Expr::func(FuncKind::Cosh, vec![sum]),
            Expr::func(FuncKind::Cosh, vec![diff]),
        ]),
        (FuncKind::Sinh, FuncKind::Sinh) => Expr::add(vec![
            Expr::func(FuncKind::Cosh, vec![sum]),
            Expr::mul(vec![Expr::int(-1), Expr::func(FuncKind::Cosh, vec![diff])]),
        ]),
        _ => return None,
    };
    Some(Expr::mul(vec![half, pair]))
}

/// Solves `L[integral_0^t body dtau](s)` by convolution or `h(tau)/tau` frequency integration.
pub(super) fn solve_integral(
    body: &Expr,
    tau: &SymbolId,
    t: &SymbolId,
    s: &SymbolId,
    depth: usize,
) -> Result<Option<Expr>, Unsupported> {
    if let Some(conv) = solve_convolution(body, tau, t, s, depth)? {
        return Ok(Some(conv));
    }
    solve_div_var_integral(body, tau, t, s)
}

fn flatten_mul_ext(expr: &Expr, out: &mut Vec<Expr>) {
    if let Expr::Mul(xs) = expr {
        for x in xs {
            flatten_mul_ext(x, out);
        }
    } else {
        out.push(expr.clone());
    }
}

fn solve_convolution(
    body: &Expr,
    tau: &SymbolId,
    t: &SymbolId,
    s: &SymbolId,
    depth: usize,
) -> Result<Option<Expr>, Unsupported> {
    let u_sym = SymbolId::new("#conv_u");
    let mut factors = Vec::new();
    flatten_mul_ext(body, &mut factors);
    let mut f_facs = Vec::new();
    let mut g_facs = Vec::new();
    let repl = Expr::add(vec![Expr::Symbol(u_sym.clone()), Expr::Symbol(tau.clone())]);
    for fac in &factors {
        if !fac.free_symbols().contains(t) {
            g_facs.push(fac.clone());
        } else {
            let shifted = canon(&ode::substitute(fac, t, &repl))?;
            if shifted.free_symbols().contains(tau) {
                return Ok(None);
            }
            f_facs.push(shifted);
        }
    }
    if f_facs.is_empty() {
        return Ok(None);
    }
    let f_expr = canon(&Expr::mul(f_facs))?;
    let g_expr = if g_facs.is_empty() {
        Expr::int(1)
    } else {
        canon(&Expr::mul(g_facs))?
    };
    let f_lap = direct_transform_depth(&f_expr, &u_sym, s, depth)?;
    let g_lap = direct_transform_depth(&g_expr, tau, s, depth)?;
    Ok(Some(canon(&Expr::mul(vec![f_lap, g_lap]))?))
}

/// Solves `L[integral_0^t h(tau)/tau dtau] = (1/s) * integral_s^inf H(u) du`
/// when `h(0) == 0` and `h(tau)` is a linear combination of `1`, `e^(a*tau)`, `cos(b*tau)`,
/// `cosh(b*tau)`, `sinh(b*tau)`.
fn solve_div_var_integral(
    body: &Expr,
    tau: &SymbolId,
    t: &SymbolId,
    s: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let Some(h) = strip_div_var(body, tau) else {
        return Ok(None);
    };
    if h.free_symbols().contains(t) {
        return Ok(None);
    }
    let h0 = canon(&ode::substitute(&h, tau, &Expr::int(0)))?;
    if !ode::is_zero(&h0) {
        return Ok(None);
    }
    // Collect logarithmic integral atoms `(weight_num, weight_den_2, monic_poly_in_s, deg)`:
    // each term in H(u) contributes `c * p'(u) / p(u)` whose integral_s^inf is `-c * ln(p(s))`.
    let mut atoms: Vec<(i64, Expr, i64)> = Vec::new(); // (2*c_int, p(s), deg)
    let terms: &[Expr] = match &h {
        Expr::Add(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let s_e = Expr::Symbol(s.clone());
    for term in terms {
        if !collect_log_atoms(term, tau, &s_e, &mut atoms)? {
            return Ok(None);
        }
    }
    let deg_balance: i64 = atoms.iter().map(|(w, _, d)| w * d).sum();
    if deg_balance != 0 || atoms.is_empty() {
        return Ok(None);
    }
    // Integral_s^inf = (1/2) * ln( prod_{w < 0} p^{-w} / prod_{w > 0} p^{w} ).
    let even_all = atoms.iter().all(|(w, _, _)| w % 2 == 0);
    let scale_div = if even_all { 2 } else { 1 };
    let mut num = Vec::new();
    let mut den = Vec::new();
    for (w, p, _) in atoms {
        let k = w / scale_div;
        if k < 0 {
            num.push(Expr::pow(p, Expr::int(-k)));
        } else if k > 0 {
            den.push(Expr::pow(p, Expr::int(k)));
        }
    }
    let ratio = Expr::mul(vec![
        Expr::mul(num),
        Expr::pow(Expr::mul(den), Expr::int(-1)),
    ]);
    let outer = if even_all {
        Expr::pow(s_e, Expr::int(-1))
    } else {
        Expr::mul(vec![
            Expr::pow(Expr::int(2), Expr::int(-1)),
            Expr::pow(s_e, Expr::int(-1)),
        ])
    };
    Ok(Some(canon(&Expr::mul(vec![
        outer,
        Expr::func(FuncKind::Ln, vec![ratio]),
    ]))?))
}

fn strip_div_var(body: &Expr, tau: &SymbolId) -> Option<Expr> {
    match body {
        Expr::Add(terms) => {
            let stripped = terms
                .iter()
                .map(|t| strip_div_var(t, tau))
                .collect::<Option<Vec<_>>>()?;
            canon(&Expr::add(stripped)).ok()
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
            found.then(|| canon(&Expr::mul(rest)).ok()).flatten()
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

fn collect_log_atoms(
    term: &Expr,
    tau: &SymbolId,
    s_e: &Expr,
    out: &mut Vec<(i64, Expr, i64)>,
) -> Result<bool, Unsupported> {
    let (coeff, core) = split_int_coeff(term, tau);
    let Some(c) = coeff else {
        return Ok(false);
    };
    if !core.free_symbols().contains(tau) {
        if let Some(r) = ode::rat(&core)
            && r.is_integer()
            && let Some(rv) = r.numer().to_i64()
        {
            out.push((2 * c * rv, s_e.clone(), 1));
            return Ok(true);
        }
        return Ok(false);
    }
    if let Expr::Pow(base, exp) = &core
        && base.as_ref() == &Expr::constant(MathConst::E)
        && let Some((w, phi)) = super::m4_laplace::linear_arg(exp, tau)
        && ode::is_zero(&phi)
    {
        let p = Expr::add(vec![s_e.clone(), Expr::mul(vec![Expr::int(-1), w])]);
        out.push((2 * c, p, 1));
        return Ok(true);
    }
    if let Expr::Func(kind, args) = &core
        && let [arg] = args.as_slice()
        && let Some((w, phi)) = super::m4_laplace::linear_arg(arg, tau)
        && ode::is_zero(&phi)
    {
        let s2 = Expr::pow(s_e.clone(), Expr::int(2));
        let w2 = Expr::pow(w.clone(), Expr::int(2));
        match kind {
            FuncKind::Cos => {
                // L[cos(w*t)] = s/(s^2 + w^2) = (1/2) * (2s)/(s^2 + w^2) -> weight 1 (i.e. 1/2), deg 2.
                out.push((c, Expr::add(vec![s2, w2]), 2));
                return Ok(true);
            }
            FuncKind::Cosh => {
                // L[cosh(w*t)] = s/(s^2 - w^2) = (1/2) * (2s)/(s^2 - w^2).
                out.push((
                    c,
                    Expr::add(vec![s2, Expr::mul(vec![Expr::int(-1), w2])]),
                    2,
                ));
                return Ok(true);
            }
            FuncKind::Sinh => {
                // L[sinh(w*t)] = w/(s^2 - w^2) = (1/2)/(s - w) - (1/2)/(s + w).
                let pm = Expr::add(vec![s_e.clone(), Expr::mul(vec![Expr::int(-1), w.clone()])]);
                let pp = Expr::add(vec![s_e.clone(), w]);
                out.push((c, pm, 1));
                out.push((-c, pp, 1));
                return Ok(true);
            }
            _ => {}
        }
    }
    Ok(false)
}

fn split_int_coeff(term: &Expr, tau: &SymbolId) -> (Option<i64>, Expr) {
    let Expr::Mul(items) = term else {
        return (Some(1), term.clone());
    };
    let mut c: i64 = 1;
    let mut rest = Vec::new();
    for item in items {
        if !item.free_symbols().contains(tau)
            && let Some(r) = ode::rat(item)
            && r.is_integer()
            && let Some(v) = r.numer().to_i64()
        {
            let Some(next) = c.checked_mul(v) else {
                return (None, term.clone());
            };
            c = next;
        } else {
            rest.push(item.clone());
        }
    }
    let core = if rest.is_empty() {
        Expr::int(1)
    } else if rest.len() == 1 {
        rest.swap_remove(0)
    } else {
        Expr::mul(rest)
    };
    (Some(c), core)
}
