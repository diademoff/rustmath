//! Inside-out FTC on finite regions with explicit integration variables.
use super::kernels::{KernelOutcome, KernelStep};
use super::limits_helpers::substitute;
use crate::ast::{
    Answer, Constraint, Expr, FuncKind, MathConst, MethodId, Obligation, StepDetail, StepKind,
    SymbolId,
};
use crate::canon::eval::as_rat;
use crate::canon::{canon, canon_expand};
use crate::poly::multivar::MultiPoly;

#[path = "definite_iterated_ext.rs"]
mod ext;
#[path = "definite_region.rs"]
mod region;

struct Axis<'a> {
    var: &'a SymbolId,
    lo: &'a Expr,
    hi: &'a Expr,
}

fn split(e: &Expr) -> Option<(Axis<'_>, &Expr)> {
    let Expr::Integral {
        body,
        var: Some(var),
        bounds: Some((lo, hi)),
    } = e
    else {
        return None;
    };
    Some((Axis { var, lo, hi }, body))
}

pub(super) fn variable_region(input: &Expr) -> Option<SymbolId> {
    let (outer, mut body) = split(input)?;
    for _ in 0..2 {
        let (axis, inner) = split(body)?;
        if !axis.lo.free_symbols().is_empty() || !axis.hi.free_symbols().is_empty() {
            return Some(outer.var.clone());
        }
        body = inner;
    }
    None
}

fn wrap(mut node: Expr, axes: &[Axis<'_>]) -> Expr {
    for a in axes.iter().rev() {
        node = Expr::integral(
            node,
            Some(a.var.clone()),
            Some((a.lo.clone(), a.hi.clone())),
        );
    }
    node
}

fn transform(after: Expr, rule: &'static str, obligation: Obligation) -> KernelStep {
    KernelStep {
        after,
        rule: Some(rule),
        obligation,
        args: Vec::new(),
        kind: StepKind::Transform,
        detail: None,
        substeps: Vec::new(),
    }
}

pub(super) fn solve(input: &Expr) -> Option<KernelOutcome> {
    if let Some(outcome) = solve_fast(input) {
        return Some(outcome);
    }
    ext::solve(input)
}

fn solve_fast(input: &Expr) -> Option<KernelOutcome> {
    if input.node_count() > 96 || input.depth() > 16 {
        return None;
    }
    let (outer, _) = split(input)?;
    let guards = match outer.hi {
        Expr::Symbol(_) => vec![Constraint::Positive(outer.hi.clone())],
        n if as_rat(n)?.is_positive() => vec![],
        _ => return None,
    };
    region::admits(input)?;
    let mut steps = Vec::new();
    let mut node = input.clone();
    if let Some(step) = polar(input) {
        node = step.after.clone();
        steps.push(step);
    }
    for _ in 0..3 {
        let mut axes = Vec::new();
        let mut body = &node;
        while let Some((axis, inner)) = split(body) {
            if axes.len() >= 3 {
                return None;
            }
            axes.push(axis);
            body = inner;
        }
        let axis = axes.pop()?;
        let (primitive, value) = evaluate(&axis, body, &axes)?;
        steps.push(bar_step(&axes, &axis, body, &primitive, &guards));
        let last = axes.is_empty();
        let obligation = if last {
            Obligation::DefiniteIntegralCheck
        } else {
            Obligation::IntegralStep { subst: None }
        };
        node = wrap(value, &axes);
        if node.node_count() > 192 {
            return None;
        }
        steps.push(transform(node.clone(), "integrate_definite", obligation));
        if last {
            return Some(KernelOutcome {
                step: steps.remove(0),
                answer: Some(Answer::Expr(node)),
                guards,
                extra_steps: steps.into_iter().map(|s| (None, s)).collect(),
            });
        }
    }
    None
}

fn bar_step(
    axes: &[Axis<'_>],
    axis: &Axis<'_>,
    body: &Expr,
    primitive: &Expr,
    guards: &[Constraint],
) -> KernelStep {
    let bar = Expr::eval_bar(
        primitive.clone(),
        Some(axis.var.clone()),
        axis.lo.clone(),
        axis.hi.clone(),
    );
    let mut first = transform(wrap(bar, axes), "integrate_ftc_bar", Obligation::FtcEvalBar);
    let mut proof = super::m3_def_area_steps::primitive_proof(
        body,
        axis.var,
        primitive,
        MethodId::IntegralTable,
    );
    // Iterated-integral verifier checks `p.domain == domain` built strictly from explicit guards and outer-axis positivity.
    proof.domain = crate::ast::Domain::real();
    for guard in guards {
        proof.domain.insert(guard.clone());
    }
    for a in axes {
        proof
            .domain
            .insert(Constraint::Positive(Expr::Symbol(a.var.clone())));
    }
    first.detail = Some(StepDetail::SubProof(Box::new(proof)));
    first
}

fn sq(x: &Expr) -> Expr {
    Expr::pow(x.clone(), Expr::int(2))
}
fn exp(x: Expr) -> Expr {
    Expr::pow(Expr::Const(MathConst::E), x)
}
fn pi(d: i64) -> Expr {
    Expr::mul(vec![Expr::rat(1, d), Expr::Const(MathConst::Pi)])
}

fn polar(input: &Expr) -> Option<KernelStep> {
    let (outer, inside) = split(input)?;
    let (inner, body) = split(inside)?;
    let x = Expr::Symbol(outer.var.clone());
    let y = Expr::Symbol(inner.var.clone());
    let disk = Expr::add(vec![sq(outer.hi), Expr::mul(vec![Expr::int(-1), sq(&x)])]);
    if outer.lo != &Expr::int(0)
        || inner.lo != &Expr::int(0)
        || canon(inner.hi).ok()? != canon(&Expr::func(FuncKind::Sqrt, vec![disk])).ok()?
        || canon(body).ok()? != canon(&exp(Expr::add(vec![sq(&x), sq(&y)]))).ok()?
    {
        return None;
    }
    let r = Expr::sym("r");
    let theta = Expr::sym("θ");
    let inner = Expr::integral(
        Expr::mul(vec![r.clone(), exp(sq(&r))]),
        Some(SymbolId::new("r")),
        Some((Expr::int(0), outer.hi.clone())),
    );
    let after = Expr::integral(inner, Some(SymbolId::new("θ")), Some((Expr::int(0), pi(2))));
    let mut step = transform(
        after,
        "integrate_substitution",
        Obligation::IntegralStep { subst: None },
    );
    let map = |f| Expr::mul(vec![r.clone(), Expr::func(f, vec![theta.clone()])]);
    let cos = Expr::func(FuncKind::Cos, vec![theta.clone()]);
    let sin = Expr::func(FuncKind::Sin, vec![theta.clone()]);
    let x = map(FuncKind::Cos);
    let y = map(FuncKind::Sin);
    let radius = Expr::add(vec![sq(&x), sq(&y)]);
    let jac = Expr::add(vec![
        Expr::mul(vec![cos, x.clone()]),
        Expr::mul(vec![sin, y.clone()]),
    ]);
    let identity = |lhs, rhs| crate::ast::CalcLine {
        kind: crate::ast::CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain: vec![lhs, rhs],
        confidence: crate::ast::Confidence::Proved,
    };
    step.detail = Some(StepDetail::Calculations(vec![
        identity(radius, sq(&r)),
        identity(jac, r.clone()),
    ]));
    step.args = vec![x, y, r];
    Some(step)
}

fn evaluate(axis: &Axis<'_>, body: &Expr, axes: &[Axis<'_>]) -> Option<(Expr, Expr)> {
    let x = Expr::Symbol(axis.var.clone());
    if let [outer] = axes {
        let t = Expr::Symbol(outer.var.clone());
        let norm = Expr::add(vec![sq(&t), sq(&x)]);
        let ratio = Expr::mul(vec![t.clone(), Expr::pow(norm, Expr::int(-1))]);
        if body == &ratio {
            let arg = Expr::mul(vec![x, Expr::pow(t.clone(), Expr::int(-1))]);
            let angle = |v: &Expr| {
                if v == &t {
                    Some(3)
                } else if v == &Expr::int(0) {
                    Some(0)
                } else if v
                    == &Expr::mul(vec![
                        t.clone(),
                        Expr::func(FuncKind::Sqrt, vec![Expr::int(3)]),
                    ])
                {
                    Some(4)
                } else {
                    None
                }
            };
            let delta = angle(axis.hi)? - angle(axis.lo)?;
            if delta <= 0 {
                return None;
            }
            return Some((
                Expr::func(FuncKind::Atan, vec![arg]),
                canon(&Expr::mul(vec![Expr::int(delta), pi(12)])).ok()?,
            ));
        }
        if body == &Expr::mul(vec![x.clone(), exp(sq(&x))]) {
            let f = Expr::mul(vec![Expr::rat(1, 2), exp(sq(&x))]);
            let diff = Expr::add(vec![exp(sq(axis.hi)), Expr::int(-1)]);
            return Some((f, Expr::mul(vec![Expr::rat(1, 2), diff])));
        }
    }
    if axes.is_empty() && !body.free_symbols().contains(axis.var) {
        let f = Expr::mul(vec![body.clone(), x]);
        return Some((
            f,
            canon(&Expr::mul(vec![body.clone(), axis.hi.clone()])).ok()?,
        ));
    }
    polynomial(axis, body)
}

fn polynomial(axis: &Axis<'_>, body: &Expr) -> Option<(Expr, Expr)> {
    let x = Expr::Symbol(axis.var.clone());
    let root = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::mul(vec![axis.hi.clone(), x.clone()])],
    );
    let (p, weight) = match body {
        Expr::Mul(items) if matches!(items.as_slice(),[_,r] if r==&root) => {
            (region::poly(items.first()?)?, true)
        }
        _ => (region::poly(body)?, false),
    };
    // The weighted endpoint formula uses sqrt(h*h) = h and vanishes at zero.
    if weight
        && (axis.lo != &Expr::int(0)
            || !matches!(axis.hi, Expr::Symbol(_) | Expr::Int(_) | Expr::Rat(_)))
    {
        return None;
    }
    if p.terms().len() > 24 || p.degree_in(axis.var) > 10 {
        return None;
    }
    let mut terms = Vec::new();
    for (n, c) in p.coeffs_in(axis.var) {
        let k = i64::from(n) + 1;
        let scale = if weight {
            Expr::rat(2, 2 * k + 1)
        } else {
            Expr::rat(1, k)
        };
        terms.push(Expr::mul(vec![
            scale,
            c.to_expr(),
            Expr::pow(x.clone(), Expr::int(k)),
        ]));
    }
    let primitive = canon(&Expr::add(terms)).ok()?;
    if weight {
        let value = canon_expand(&Expr::mul(vec![
            axis.hi.clone(),
            substitute(&primitive, axis.var, axis.hi),
        ]))
        .ok()?;
        return Some((Expr::mul(vec![primitive, root]), value));
    }
    let value = endpoints(axis, &primitive)?;
    Some((primitive, value))
}

fn endpoints(axis: &Axis<'_>, primitive: &Expr) -> Option<Expr> {
    let p = region::poly(primitive)?;
    let bound = |v: &Expr| {
        let q = region::poly(v)?;
        (q.terms().len() <= 4).then_some(q)
    };
    if let Expr::Func(FuncKind::Sqrt, args) = axis.hi
        && axis.lo == &Expr::int(0)
    {
        let rad = bound(args.first()?)?;
        let mut even = MultiPoly::zero();
        let mut odd = MultiPoly::zero();
        for (n, c) in p.coeffs_in(axis.var) {
            let term = c.checked_mul(&rad.checked_pow(n / 2).ok()?).ok()?;
            let sum = if n % 2 == 0 { &mut even } else { &mut odd };
            *sum = sum.checked_add(&term).ok()?;
        }
        if odd.is_zero() {
            return Some(even.to_expr());
        }
        return even
            .is_zero()
            .then(|| Expr::mul(vec![odd.to_expr(), axis.hi.clone()]));
    }
    let end = |v: &Expr| p.substitute_var(axis.var, &bound(v)?).ok();
    Some(end(axis.hi)?.checked_sub(&end(axis.lo)?).ok()?.to_expr())
}
