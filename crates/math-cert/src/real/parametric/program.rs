//! Exact bivariate `Program` compilation into a flat predicate DAG and
//! deduplicated polynomial pool. Preserves DAG sharing so repeated subterms
//! never cause exponential blowup in memory or evaluation work.
#![forbid(unsafe_code)]

use super::bipoly::{BiP, bi_add, bi_const_a, bi_mul, bi_neg, bi_one, bi_pow};
use crate::real::{
    Meter, Op, Program, Result, Term,
    arithmetic::{constant, decimal},
};
use crate::{CertError, ExactRat as Q};
use std::collections::{BTreeMap, BTreeSet};

/// One node in a flat compiled bivariate predicate DAG.
#[derive(Clone, Debug)]
pub(super) enum CompiledNode {
    Atom {
        op: Op,
        diff: Option<usize>,
        den_left: Option<usize>,
        den_right: Option<usize>,
        holes: Vec<Option<usize>>,
    },
    RealMember {
        den: Option<usize>,
        holes: Vec<Option<usize>>,
    },
    Not(usize),
    Bin(Op, usize, usize),
    All(Vec<usize>),
    Require(usize, Vec<Option<usize>>),
}

/// Flat bottom-up predicate DAG referencing polynomials in `PolyPool::polys`.
#[derive(Clone, Debug)]
pub(super) struct CompiledPredDag {
    pub(super) nodes: Vec<CompiledNode>,
    pub(super) root: usize,
}

/// Deduplicated pool of all nonzero bivariate polynomials extracted from a `Request`.
#[derive(Default)]
pub(super) struct PolyPool {
    pub(super) polys: Vec<BiP>,
    index: BTreeMap<BiP, usize>,
    pub(super) denom_indices: BTreeSet<usize>,
}

impl PolyPool {
    fn intern(&mut self, p: BiP, is_denom: bool, m: &mut Meter<'_>) -> Result<Option<usize>> {
        if p.is_empty() {
            return Ok(None);
        }
        let terms: usize = p.iter().map(Vec::len).sum();
        let lookup_steps = terms.saturating_add(1).saturating_mul(
            usize::BITS as usize - self.polys.len().saturating_add(1).leading_zeros() as usize,
        );
        m.pay(lookup_steps, 0)?;
        let idx = if let Some(&pos) = self.index.get(&p) {
            pos
        } else {
            let pos = self.polys.len();
            m.pay(
                terms.saturating_add(1),
                terms
                    .saturating_mul(2 * size_of::<Q>())
                    .saturating_add(size_of::<BiP>()),
            )?;
            self.index.insert(p.clone(), pos);
            self.polys.push(p);
            pos
        };
        if is_denom {
            self.denom_indices.insert(idx);
        }
        Ok(Some(idx))
    }
}

#[derive(Clone)]
struct BiRat {
    num: BiP,
    den: BiP,
    holes: BTreeSet<Option<usize>>,
}

#[derive(Clone)]
enum CompileVal {
    Scalar(BiRat),
    Pred(usize),
    Reals,
}

pub(super) fn compile_program(
    prog: &Program,
    param: &str,
    var: &str,
    pool: &mut PolyPool,
    m: &mut Meter<'_>,
) -> Result<CompiledPredDag> {
    let mut nodes = Vec::new();
    let val = prog.evaluate(m, |term, args, m| {
        eval_compile_term(term, args, param, var, pool, &mut nodes, m)
    })?;
    match val {
        CompileVal::Pred(root) => Ok(CompiledPredDag { nodes, root }),
        _ => Err(CertError::ProblemConclusionMismatch),
    }
}

fn push_node(
    nodes: &mut Vec<CompiledNode>,
    node: CompiledNode,
    m: &mut Meter<'_>,
) -> Result<usize> {
    m.pay(1, size_of::<CompiledNode>())?;
    let idx = nodes.len();
    nodes.push(node);
    Ok(idx)
}

fn eval_compile_term(
    term: &Term,
    args: &[&CompileVal],
    param: &str,
    var: &str,
    pool: &mut PolyPool,
    nodes: &mut Vec<CompiledNode>,
    m: &mut Meter<'_>,
) -> Result<CompileVal> {
    match term {
        Term::Number { decimal: text } => Ok(CompileVal::Scalar(BiRat {
            num: bi_const_a(constant(decimal(text, m)?)),
            den: bi_one(),
            holes: BTreeSet::new(),
        })),
        Term::Variable { name } if name == param => Ok(CompileVal::Scalar(BiRat {
            num: bi_const_a(vec![Q::zero(), Q::one()]),
            den: bi_one(),
            holes: BTreeSet::new(),
        })),
        Term::Variable { name } if name == var => Ok(CompileVal::Scalar(BiRat {
            num: vec![vec![], vec![Q::one()]],
            den: bi_one(),
            holes: BTreeSet::new(),
        })),
        Term::Variable { name } => Err(CertError::UnboundVariable(name.clone())),
        Term::Reals => Ok(CompileVal::Reals),
        Term::Apply { op, .. } => eval_compile_op(*op, args, pool, nodes, m),
    }
}

fn eval_compile_op(
    op: Op,
    args: &[&CompileVal],
    pool: &mut PolyPool,
    nodes: &mut Vec<CompiledNode>,
    m: &mut Meter<'_>,
) -> Result<CompileVal> {
    match op {
        Op::Add | Op::Subtract | Op::Negate | Op::Multiply | Op::Divide | Op::Power => {
            eval_scalar_op(op, args, pool, m)
        }
        Op::Equal | Op::NotEqual | Op::Less | Op::LessEqual | Op::Greater | Op::GreaterEqual => {
            eval_relation_op(op, args, pool, nodes, m)
        }
        Op::Element => eval_element_op(args, pool, nodes, m),
        Op::Not => match args {
            [CompileVal::Pred(p)] => Ok(CompileVal::Pred(push_node(
                nodes,
                CompiledNode::Not(*p),
                m,
            )?)),
            _ => Err(CertError::MalformedEnvelope("not_arity")),
        },
        Op::And | Op::Or | Op::Implies | Op::Equivalent => match args {
            [CompileVal::Pred(l), CompileVal::Pred(r)] => Ok(CompileVal::Pred(push_node(
                nodes,
                CompiledNode::Bin(op, *l, *r),
                m,
            )?)),
            _ => Err(CertError::MalformedEnvelope("logic_arity")),
        },
        Op::System => eval_system_op(args, nodes, m),
        Op::Require => eval_require_op(args, pool, nodes, m),
        _ => Err(CertError::UnsupportedOperator),
    }
}

fn merge_holes(
    a: &BTreeSet<Option<usize>>,
    b: &BTreeSet<Option<usize>>,
    m: &mut Meter<'_>,
) -> Result<BTreeSet<Option<usize>>> {
    let total = a.len().saturating_add(b.len());
    m.pay(
        total.saturating_add(1),
        total.saturating_mul(size_of::<Option<usize>>()),
    )?;
    let mut out = a.clone();
    out.extend(b.iter().copied());
    Ok(out)
}

fn eval_relation_op(
    op: Op,
    args: &[&CompileVal],
    pool: &mut PolyPool,
    nodes: &mut Vec<CompiledNode>,
    m: &mut Meter<'_>,
) -> Result<CompileVal> {
    let [CompileVal::Scalar(l), CompileVal::Scalar(r)] = args else {
        return Err(CertError::MalformedEnvelope("relation_arity"));
    };
    let lhs = bi_mul(&l.num, &r.den, m)?;
    let rhs = bi_mul(&r.num, &l.den, m)?;
    let diff_p = bi_add(&lhs, &rhs, true, m)?;
    let holes_set = merge_holes(&l.holes, &r.holes, m)?;
    let holes: Vec<Option<usize>> = holes_set.into_iter().collect();
    let node = CompiledNode::Atom {
        op,
        diff: pool.intern(diff_p, false, m)?,
        den_left: pool.intern(l.den.clone(), true, m)?,
        den_right: pool.intern(r.den.clone(), true, m)?,
        holes,
    };
    Ok(CompileVal::Pred(push_node(nodes, node, m)?))
}

fn eval_element_op(
    args: &[&CompileVal],
    pool: &mut PolyPool,
    nodes: &mut Vec<CompiledNode>,
    m: &mut Meter<'_>,
) -> Result<CompileVal> {
    let [CompileVal::Scalar(s), CompileVal::Reals] = args else {
        return Err(CertError::UnsupportedOperator);
    };
    m.pay(
        s.holes.len().saturating_add(1),
        s.holes.len().saturating_mul(size_of::<Option<usize>>()),
    )?;
    let holes = s.holes.iter().copied().collect();
    let den = pool.intern(s.den.clone(), true, m)?;
    Ok(CompileVal::Pred(push_node(
        nodes,
        CompiledNode::RealMember { den, holes },
        m,
    )?))
}

fn eval_system_op(
    args: &[&CompileVal],
    nodes: &mut Vec<CompiledNode>,
    m: &mut Meter<'_>,
) -> Result<CompileVal> {
    if args.is_empty() {
        return Err(CertError::MalformedEnvelope("system_arity"));
    }
    m.pay(args.len(), args.len().saturating_mul(size_of::<usize>()))?;
    let ps = args
        .iter()
        .map(|a| match a {
            CompileVal::Pred(p) => Ok(*p),
            _ => Err(CertError::UnsupportedOperator),
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(CompileVal::Pred(push_node(
        nodes,
        CompiledNode::All(ps),
        m,
    )?))
}

fn eval_require_op(
    args: &[&CompileVal],
    pool: &mut PolyPool,
    nodes: &mut Vec<CompiledNode>,
    m: &mut Meter<'_>,
) -> Result<CompileVal> {
    let Some((first, deps)) = args.split_first() else {
        return Err(CertError::MalformedEnvelope("require_arity"));
    };
    if deps.is_empty() {
        return Err(CertError::MalformedEnvelope("require_arity"));
    }
    let mut dep_holes = BTreeSet::new();
    for dep in deps {
        let CompileVal::Scalar(s) = dep else {
            return Err(CertError::UnsupportedOperator);
        };
        m.pay(s.holes.len().saturating_add(1), 0)?;
        dep_holes.extend(s.holes.iter().copied());
        dep_holes.insert(pool.intern(s.den.clone(), true, m)?);
    }
    match first {
        CompileVal::Scalar(s) => Ok(CompileVal::Scalar(BiRat {
            num: s.num.clone(),
            den: s.den.clone(),
            holes: merge_holes(&s.holes, &dep_holes, m)?,
        })),
        CompileVal::Pred(body) => {
            m.pay(
                dep_holes.len(),
                dep_holes.len().saturating_mul(size_of::<Option<usize>>()),
            )?;
            let guards = dep_holes.into_iter().collect();
            Ok(CompileVal::Pred(push_node(
                nodes,
                CompiledNode::Require(*body, guards),
                m,
            )?))
        }
        CompileVal::Reals => Err(CertError::UnsupportedOperator),
    }
}

fn eval_scalar_op(
    op: Op,
    args: &[&CompileVal],
    pool: &mut PolyPool,
    m: &mut Meter<'_>,
) -> Result<CompileVal> {
    if op == Op::Negate {
        let [CompileVal::Scalar(s)] = args else {
            return Err(CertError::MalformedEnvelope("negate_arity"));
        };
        m.pay(
            s.holes.len().saturating_add(1),
            s.holes.len().saturating_mul(size_of::<Option<usize>>()),
        )?;
        return Ok(CompileVal::Scalar(BiRat {
            num: bi_neg(&s.num, m)?,
            den: s.den.clone(),
            holes: s.holes.clone(),
        }));
    }
    if op == Op::Power {
        return eval_power_op(args, pool, m);
    }
    let [CompileVal::Scalar(l), CompileVal::Scalar(r)] = args else {
        return Err(CertError::MalformedEnvelope("binary_arity"));
    };
    let mut holes = merge_holes(&l.holes, &r.holes, m)?;
    let (num, den) = match op {
        Op::Add | Op::Subtract => {
            let a = bi_mul(&l.num, &r.den, m)?;
            let c = bi_mul(&r.num, &l.den, m)?;
            (
                bi_add(&a, &c, op == Op::Subtract, m)?,
                bi_mul(&l.den, &r.den, m)?,
            )
        }
        Op::Multiply => (bi_mul(&l.num, &r.num, m)?, bi_mul(&l.den, &r.den, m)?),
        Op::Divide => {
            holes.insert(pool.intern(r.num.clone(), true, m)?);
            holes.insert(pool.intern(r.den.clone(), true, m)?);
            (bi_mul(&l.num, &r.den, m)?, bi_mul(&l.den, &r.num, m)?)
        }
        _ => return Err(CertError::UnsupportedOperator),
    };
    Ok(CompileVal::Scalar(BiRat { num, den, holes }))
}

fn eval_power_op(
    args: &[&CompileVal],
    pool: &mut PolyPool,
    m: &mut Meter<'_>,
) -> Result<CompileVal> {
    let [CompileVal::Scalar(base), CompileVal::Scalar(exp_v)] = args else {
        return Err(CertError::MalformedEnvelope("power_arity"));
    };
    if !exp_v.holes.is_empty() || exp_v.num.len() > 1 || exp_v.den.len() > 1 {
        return Err(CertError::UnsupportedOperator);
    }
    let exp_q = match (exp_v.num.first(), exp_v.den.first()) {
        (None, Some(dp)) if dp.len() == 1 => Q::zero(),
        (Some(np), Some(dp)) if np.len() == 1 && dp.len() == 1 => {
            np[0].checked_div(&dp[0], m.bits())?
        }
        _ => return Err(CertError::UnsupportedOperator),
    };
    let text = exp_q.canonical();
    if text.contains('/') {
        return Err(CertError::UnsupportedOperator);
    }
    let exp = text
        .parse::<i64>()
        .map_err(|_| CertError::BudgetExceeded("exponent"))?;
    let mag =
        u32::try_from(exp.unsigned_abs()).map_err(|_| CertError::BudgetExceeded("exponent"))?;
    m.pay(
        base.holes.len().saturating_add(1),
        base.holes.len().saturating_mul(size_of::<Option<usize>>()),
    )?;
    let mut holes = base.holes.clone();
    if exp <= 0 {
        holes.insert(pool.intern(base.num.clone(), true, m)?);
        holes.insert(pool.intern(base.den.clone(), true, m)?);
    }
    let (num, den) = if exp == 0 {
        (bi_one(), bi_one())
    } else if exp > 0 {
        (bi_pow(&base.num, mag, m)?, bi_pow(&base.den, mag, m)?)
    } else {
        (bi_pow(&base.den, mag, m)?, bi_pow(&base.num, mag, m)?)
    };
    Ok(CompileVal::Scalar(BiRat { num, den, holes }))
}
