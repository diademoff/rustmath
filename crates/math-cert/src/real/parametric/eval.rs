//! Exact rational substitution into `Program` and bottom-up metered evaluation
//! of compiled predicate DAGs on polynomial sign vectors.
#![forbid(unsafe_code)]

use super::alg_field::AlgField;
use super::program::{CompiledNode, CompiledPredDag, PolyPool};
use super::wire::{Decision, FiberSummary, ParamCell, Quantifier};
use crate::real::{Meter, Op, Program, Result, State, Term};
use crate::{CertError, ExactRat as Q};

/// Substitute an exact rational value `q` for `param` in a `Program`, rebuilding
/// a canonical DAG with no unreachable nodes and exact `Divide`/`Negate` nodes.
pub(super) fn substitute_program_a(
    prog: &Program,
    param: &str,
    q: &Q,
    m: &mut Meter<'_>,
) -> Result<Program> {
    let mut terms = Vec::with_capacity(prog.terms.len().saturating_add(4));
    let mut map = Vec::with_capacity(prog.terms.len());
    let mut param_slot: Option<u32> = None;
    for t in &prog.terms {
        m.pay(1, size_of::<Term>())?;
        let idx = match t {
            Term::Variable { name } if name == param => match param_slot {
                Some(slot) => slot,
                None => {
                    let slot = push_rational_term(&mut terms, q, m)?;
                    param_slot = Some(slot);
                    slot
                }
            },
            Term::Number { decimal } => push_term(
                &mut terms,
                Term::Number {
                    decimal: decimal.clone(),
                },
            )?,
            Term::Variable { name } => {
                push_term(&mut terms, Term::Variable { name: name.clone() })?
            }
            Term::Reals => push_term(&mut terms, Term::Reals)?,
            Term::Apply { op, args } => {
                let mut mapped = Vec::with_capacity(args.len());
                for &a in args {
                    let target = *map
                        .get(a as usize)
                        .ok_or(CertError::MalformedEnvelope("forward_reference"))?;
                    mapped.push(target);
                }
                push_term(
                    &mut terms,
                    Term::Apply {
                        op: *op,
                        args: mapped,
                    },
                )?
            }
        };
        map.push(idx);
    }
    Ok(Program { terms })
}

fn push_term(terms: &mut Vec<Term>, t: Term) -> Result<u32> {
    let idx = u32::try_from(terms.len()).map_err(|_| CertError::BudgetExceeded("nodes"))?;
    terms.push(t);
    Ok(idx)
}

fn push_rational_term(terms: &mut Vec<Term>, q: &Q, m: &mut Meter<'_>) -> Result<u32> {
    let canon = q.canonical();
    m.pay(canon.len(), canon.len().saturating_mul(4))?;
    let (neg, body) = match canon.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, canon.as_str()),
    };
    let val_idx = if let Some((num, den)) = body.split_once('/') {
        let n_idx = push_term(
            terms,
            Term::Number {
                decimal: num.to_owned(),
            },
        )?;
        let d_idx = push_term(
            terms,
            Term::Number {
                decimal: den.to_owned(),
            },
        )?;
        push_term(
            terms,
            Term::Apply {
                op: Op::Divide,
                args: vec![n_idx, d_idx],
            },
        )?
    } else {
        push_term(
            terms,
            Term::Number {
                decimal: body.to_owned(),
            },
        )?
    };
    if neg {
        push_term(
            terms,
            Term::Apply {
                op: Op::Negate,
                args: vec![val_idx],
            },
        )
    } else {
        Ok(val_idx)
    }
}

/// Evaluates a flat predicate DAG bottom-up in `O(dag.nodes.len())` metered work.
pub(super) fn eval_pred_dag_on_signs(
    dag: &CompiledPredDag,
    signs: &[i8],
    m: &mut Meter<'_>,
) -> Result<State> {
    m.pay(dag.nodes.len().saturating_add(1), dag.nodes.len())?;
    let mut vals = Vec::with_capacity(dag.nodes.len());
    for node in &dag.nodes {
        let state = match node {
            CompiledNode::Atom {
                op,
                diff,
                den_left,
                den_right,
                holes,
            } => {
                m.pay(holes.len(), 0)?;
                eval_atom(*op, *diff, *den_left, *den_right, holes, signs)
            }
            CompiledNode::RealMember { den, holes } => {
                m.pay(holes.len(), 0)?;
                if any_zero(holes, signs) || sign_of(*den, signs) == 0 {
                    State::Undefined
                } else {
                    State::True
                }
            }
            CompiledNode::Not(inner) => match vals[*inner] {
                State::True => State::False,
                State::False => State::True,
                other => other,
            },
            CompiledNode::All(items) => {
                m.pay(items.len(), 0)?;
                eval_all(items, &vals)
            }
            CompiledNode::Bin(op, l, r) => eval_logic(*op, vals[*l], vals[*r]),
            CompiledNode::Require(body, guards) => {
                m.pay(guards.len(), 0)?;
                if any_zero(guards, signs) {
                    State::Undefined
                } else {
                    vals[*body]
                }
            }
        };
        vals.push(state);
    }
    Ok(vals.get(dag.root).copied().unwrap_or(State::Undefined))
}

fn sign_of(opt: Option<usize>, signs: &[i8]) -> i8 {
    opt.map_or(0, |i| signs[i])
}

fn any_zero(polys: &[Option<usize>], signs: &[i8]) -> bool {
    polys.iter().any(|&p| sign_of(p, signs) == 0)
}

fn eval_atom(
    op: Op,
    diff: Option<usize>,
    den_left: Option<usize>,
    den_right: Option<usize>,
    holes: &[Option<usize>],
    signs: &[i8],
) -> State {
    if any_zero(holes, signs) {
        return State::Undefined;
    }
    let dl = sign_of(den_left, signs);
    let dr = sign_of(den_right, signs);
    if dl == 0 || dr == 0 {
        return State::Undefined;
    }
    let s = sign_of(diff, signs) * dl * dr;
    let holds = match op {
        Op::Equal => s == 0,
        Op::NotEqual => s != 0,
        Op::Less => s < 0,
        Op::LessEqual => s <= 0,
        Op::Greater => s > 0,
        Op::GreaterEqual => s >= 0,
        _ => return State::Undefined,
    };
    if holds { State::True } else { State::False }
}

fn eval_all(items: &[usize], vals: &[State]) -> State {
    let mut has_undef = false;
    for &idx in items {
        match vals[idx] {
            State::False => return State::False,
            State::Undefined => has_undef = true,
            _ => {}
        }
    }
    if has_undef {
        State::Undefined
    } else {
        State::True
    }
}

fn eval_logic(op: Op, lv: State, rv: State) -> State {
    match op {
        Op::And => match (lv, rv) {
            (State::False, _) | (_, State::False) => State::False,
            (State::True, State::True) => State::True,
            _ => State::Undefined,
        },
        Op::Or => match (lv, rv) {
            (State::True, _) | (_, State::True) => State::True,
            (State::False, State::False) => State::False,
            _ => State::Undefined,
        },
        Op::Implies => match (lv, rv) {
            (State::False, _) | (_, State::True) => State::True,
            (State::True, State::False) => State::False,
            _ => State::Undefined,
        },
        Op::Equivalent => match (lv, rv) {
            (State::True, State::True) | (State::False, State::False) => State::True,
            (State::True, State::False) | (State::False, State::True) => State::False,
            _ => State::Undefined,
        },
        _ => State::Undefined,
    }
}

pub(super) fn mentions_variable(prog: &Program, var: &str) -> bool {
    prog.terms
        .iter()
        .any(|t| matches!(t, Term::Variable { name } if name == var))
}

pub(super) fn param_admitted_rational(
    param_dags: &[&CompiledPredDag],
    pool: &PolyPool,
    q: &Q,
    m: &mut Meter<'_>,
) -> Result<bool> {
    if param_dags.is_empty() {
        return Ok(true);
    }
    m.pay(pool.polys.len(), pool.polys.len())?;
    let mut signs = Vec::with_capacity(pool.polys.len());
    for p in &pool.polys {
        let s = if p.len() == 1 {
            m.value_at(&p[0], q)?.sign_i8()
        } else {
            0
        };
        signs.push(s);
    }
    for dag in param_dags {
        if eval_pred_dag_on_signs(dag, &signs, m)? != State::True {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn param_admitted_algebraic(
    param_dags: &[&CompiledPredDag],
    pool: &PolyPool,
    field: &AlgField,
    m: &mut Meter<'_>,
) -> Result<bool> {
    if param_dags.is_empty() {
        return Ok(true);
    }
    m.pay(pool.polys.len(), pool.polys.len())?;
    let mut signs = Vec::with_capacity(pool.polys.len());
    for p in &pool.polys {
        let s = if p.len() == 1 {
            field.sign(&p[0], m)?
        } else {
            0
        };
        signs.push(s);
    }
    for dag in param_dags {
        if eval_pred_dag_on_signs(dag, &signs, m)? != State::True {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn aggregate_quantifier(q: Quantifier, f: &FiberSummary) -> State {
    if f.admitted_cells == 0 {
        return match q {
            Quantifier::Cells => State::Absent,
            Quantifier::Exists | Quantifier::ExistsUnique => State::False,
            Quantifier::Forall => State::True,
        };
    }
    let total_true = f.true_points + f.true_intervals;
    match q {
        Quantifier::Cells => {
            if total_true > 0 && f.false_cells == 0 && f.undefined_cells == 0 {
                State::True
            } else if total_true == 0 && f.undefined_cells == 0 {
                State::False
            } else if total_true == 0 && f.false_cells == 0 {
                State::Undefined
            } else {
                State::Defined
            }
        }
        Quantifier::Exists => {
            if total_true > 0 {
                State::True
            } else if f.false_cells == 0 && f.undefined_cells > 0 {
                State::Undefined
            } else {
                State::False
            }
        }
        Quantifier::Forall => {
            if f.false_cells > 0 {
                State::False
            } else if f.undefined_cells > 0 {
                State::Undefined
            } else {
                State::True
            }
        }
        Quantifier::ExistsUnique => {
            if f.true_intervals == 0 && f.true_points == 1 {
                State::True
            } else if total_true == 0 && f.false_cells == 0 && f.undefined_cells > 0 {
                State::Undefined
            } else {
                State::False
            }
        }
    }
}

pub(super) fn decide_global(q: Quantifier, cells: &[ParamCell]) -> (Decision, Option<usize>) {
    let mut any_admitted = false;
    let mut all_true = true;
    let mut all_false = true;
    let mut all_undefined = true;
    let mut first_non_true = None;
    for (idx, cell) in cells.iter().enumerate() {
        if !cell.admitted {
            continue;
        }
        any_admitted = true;
        if cell.quantified != State::True {
            all_true = false;
            if first_non_true.is_none() {
                first_non_true = Some(idx);
            }
        }
        if cell.quantified != State::False {
            all_false = false;
        }
        if cell.quantified != State::Undefined {
            all_undefined = false;
        }
    }
    if !any_admitted {
        return (Decision::InconsistentAssumptions, None);
    }
    if q == Quantifier::Cells {
        return (Decision::Decomposed, None);
    }
    if all_true {
        (Decision::AlwaysTrue, None)
    } else if all_false {
        (Decision::AlwaysFalse, first_non_true)
    } else if all_undefined {
        (Decision::AlwaysUndefined, first_non_true)
    } else {
        (Decision::Conditional, first_non_true)
    }
}
