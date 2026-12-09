//! Shared building blocks for compositional ODE step traces.

use crate::ast::{
    Answer, Confidence, Constraint, Domain, Expr, FuncKind, MathConst, Obligation, OdeSolution,
    OdeStepKind, RelOp, RuleId, Step, StepDetail, StepKind, SubProof, SubProofRole, SymbolId,
    Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::kernels::KernelStep;
use super::ode::{self, OdeProblem};
use super::ode_ivp;

pub(super) fn kernel(rule: &'static str, after: Expr, obligation: Obligation) -> KernelStep {
    kernel_with_detail(rule, after, obligation, None)
}

pub(super) fn kernel_with_detail(
    rule: &'static str,
    after: Expr,
    obligation: Obligation,
    detail: Option<StepDetail>,
) -> KernelStep {
    let kind = Step::default_kind_for(&obligation);
    KernelStep {
        after,
        obligation,
        args: Vec::new(),
        kind,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

pub(super) fn derivative(problem: &OdeProblem) -> Expr {
    Expr::deriv(
        Expr::Symbol(problem.dependent.clone()),
        Some(problem.independent.clone()),
        1,
    )
}

pub(super) fn equation(residual: Expr) -> Expr {
    Expr::rel(RelOp::Eq, residual, Expr::int(0))
}

pub(super) fn wrap(problem: &OdeProblem, relation: Expr) -> Expr {
    if problem.conditions.is_empty() {
        return relation;
    }
    let mut items = vec![relation];
    items.extend(problem.conditions.iter().cloned());
    Expr::system(items)
}

/// Computes `(mu, mu^-1)` for `exp(integral_p)`, reducing `e^(k*ln|u|) -> u^k`.
pub(super) fn integrating_factor_pair(
    integral_p: &Expr,
    var: &SymbolId,
) -> Result<(Expr, Expr), Unsupported> {
    let clean = canon(&log_without_abs(integral_p, var))?;
    let terms = match &clean {
        Expr::Add(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    let e = Expr::constant(MathConst::E);
    let mut forward = Vec::with_capacity(terms.len());
    let mut inverse = Vec::with_capacity(terms.len());
    for term in terms {
        if let Some((coeff, arg)) = scaled_ln(term, var) {
            forward.push(signed_power(arg.clone(), &coeff));
            inverse.push(signed_power(arg, &coeff.neg_val()));
        } else {
            forward.push(Expr::pow(e.clone(), term.clone()));
            inverse.push(Expr::pow(
                e.clone(),
                Expr::mul(vec![Expr::int(-1), term.clone()]),
            ));
        }
    }
    let mu = canon(&mul_or_one(forward))?;
    let mu_inv = canon(&mul_or_one(inverse))?;
    Ok((mu, mu_inv))
}

fn signed_power(arg: Expr, exp: &Rat) -> Expr {
    if exp.is_one() {
        return arg;
    }
    if let Ok(half) = Rat::new(crate::num::Int::from_i64(1), crate::num::Int::from_i64(2)) {
        if *exp == half {
            return Expr::func(FuncKind::Sqrt, vec![arg]);
        }
        if *exp == half.neg_val() {
            return Expr::pow(Expr::func(FuncKind::Sqrt, vec![arg]), Expr::int(-1));
        }
    }
    Expr::pow(arg, ode::number(exp))
}

fn strip_const_scale(expr: &Expr, var: &SymbolId) -> Expr {
    let Expr::Mul(items) = expr else {
        return expr.clone();
    };
    let variable: Vec<Expr> = items
        .iter()
        .filter(|item| item.free_symbols().contains(var))
        .cloned()
        .collect();
    if variable.is_empty() || variable.len() == items.len() {
        expr.clone()
    } else {
        mul_or_one(variable)
    }
}

fn unwrap_ln_power(inner: &Expr, var: &SymbolId) -> (Rat, Expr) {
    let stripped = strip_const_scale(inner, var);
    if let Expr::Pow(base, exp) = &stripped
        && let Some(power) = as_rat(exp)
        && power.is_integer()
        && power.is_positive()
    {
        return (power, strip_const_scale(base, var));
    }
    (Rat::one(), stripped)
}

fn scaled_ln(term: &Expr, var: &SymbolId) -> Option<(Rat, Expr)> {
    if let Expr::Func(FuncKind::Ln, args) = term
        && let [arg] = args.as_slice()
    {
        return Some(unwrap_ln_power(arg, var));
    }
    let Expr::Mul(items) = term else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut arg = None;
    for item in items {
        if let Some(val) = as_rat(item) {
            coeff = coeff.checked_mul(&val).ok()?;
        } else if let Expr::Func(FuncKind::Ln, args) = item
            && let [inner] = args.as_slice()
        {
            if arg.is_some() {
                return None;
            }
            let (power, base) = unwrap_ln_power(inner, var);
            coeff = coeff.checked_mul(&power).ok()?;
            arg = Some(base);
        } else {
            return None;
        }
    }
    (!coeff.is_zero()).then_some((coeff, arg?))
}

fn mul_or_one(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
    }
}

/// Replaces `ln|u|` by `ln(u)`, whose total derivative the verifier supports.
pub(super) fn log_without_abs(expr: &Expr, _var: &SymbolId) -> Expr {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            if let Expr::Func(FuncKind::Abs, inner) = &args[0]
                && inner.len() == 1
            {
                return Expr::func(FuncKind::Ln, vec![log_without_abs(&inner[0], _var)]);
            }
            Expr::func(FuncKind::Ln, vec![log_without_abs(&args[0], _var)])
        }
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|a| log_without_abs(a, _var)).collect(),
        ),
        Expr::Pow(base, exp) => Expr::pow(log_without_abs(base, _var), log_without_abs(exp, _var)),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| log_without_abs(i, _var)).collect()),
        Expr::Add(items) => Expr::add(items.iter().map(|i| log_without_abs(i, _var)).collect()),
        Expr::Rel(op, lhs, rhs) => {
            Expr::rel(*op, log_without_abs(lhs, _var), log_without_abs(rhs, _var))
        }
        Expr::System(items) => {
            Expr::system(items.iter().map(|i| log_without_abs(i, _var)).collect())
        }
        other => other.clone(),
    }
}

/// Builds the compact IVP certificate carried by the terminal step.
pub(super) fn ivp_proof(problem: &OdeProblem, particular: &OdeSolution) -> SubProof {
    let mut items = vec![problem.equation.clone()];
    items.extend(problem.conditions.iter().cloned());
    let system = Expr::system(items);
    let step = Step {
        rule: RuleId::new("ode_apply_ivp"),
        before: system.clone(),
        after: particular.relation.clone(),
        kind: StepKind::Conclusion,
        obligation: Obligation::OdeCheck {
            form: particular.form,
        },
        confidence: Confidence::Proved,
        args: Vec::new(),
        detail: None,
        substeps: Vec::new(),
    };
    SubProof {
        role: SubProofRole::OdeIvp,
        problem: system,
        method: problem.method,
        target_vars: vec![problem.dependent.clone()],
        domain: Domain::real(),
        steps: vec![step],
        answer: Answer::Ode(particular.clone()),
        confidence: Confidence::Proved,
    }
}

/// Rejects a missing domain guard for a separated divisor.
pub(super) fn separator_guard(divisor: &Expr) -> Option<Constraint> {
    (divisor != &Expr::int(1)).then(|| Constraint::non_zero(divisor.clone()))
}

pub(super) fn homogeneous_difference(
    slope: &Expr,
    problem: &OdeProblem,
) -> Result<Option<Expr>, Unsupported> {
    let u = SymbolId::new("u");
    let scaled = Expr::mul(vec![
        Expr::Symbol(u.clone()),
        Expr::Symbol(problem.independent.clone()),
    ]);
    let substituted = canon(&ode::substitute(slope, &problem.dependent, &scaled))?;
    let substituted = canon(&ode_ivp::cancel_independent(
        &ode_ivp::flatten_negative_powers(&substituted),
        &problem.independent,
    ))?;
    if ode::contains_symbol(&substituted, &problem.independent) {
        return Ok(None);
    }
    let difference = canon(&Expr::add(vec![
        substituted,
        Expr::mul(vec![Expr::int(-1), Expr::Symbol(u)]),
    ]))?;
    Ok((!ode::is_zero(&difference)).then_some(difference))
}

pub(super) fn linear_parameters(
    a: &Expr,
    b: &Expr,
    problem: &OdeProblem,
) -> Result<Option<(Expr, Expr)>, Unsupported> {
    let symbol = Expr::Symbol(problem.dependent.clone());
    let Some((p, q)) = ode::split_linear(b, &symbol) else {
        return Ok(None);
    };
    if ode::contains_symbol(&p, &problem.dependent)
        || ode::contains_symbol(&q, &problem.dependent)
        || ode::is_zero(&p)
        || ode::is_zero(&q)
    {
        return Ok(None);
    }
    let inverse = Expr::pow(a.clone(), Expr::int(-1));
    Ok(Some((
        Expr::mul(vec![p, inverse.clone()]),
        Expr::mul(vec![Expr::int(-1), q, inverse]),
    )))
}

pub(super) fn push_normalize(
    problem: &OdeProblem,
    a: &Expr,
    raw: &Expr,
    rule: &'static str,
    steps: &mut Vec<KernelStep>,
) -> Result<(), Unsupported> {
    if a == &Expr::int(1) {
        return Ok(());
    }
    let scale = Expr::pow(a.clone(), Expr::int(-1));
    steps.push(kernel(
        rule,
        wrap(
            problem,
            equation(Expr::mul(vec![scale.clone(), raw.clone()])),
        ),
        Obligation::OdeStep {
            dependent: problem.dependent.clone(),
            independent: problem.independent.clone(),
            kind: OdeStepKind::Algebraic { scale: Some(scale) },
        },
    ));
    Ok(())
}
