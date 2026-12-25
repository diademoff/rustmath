//! Independent Micro-TCB checker for symbolic-exponent polynomial identities over positive reals.
//!
//! Normalizes both sides of `lhs = rhs` into canonical sparse sums of
//! `coeff * prod_i base_i^{c_i + sum_j a_{i,j} v_j}` and compares both against
//! the producer's canonical term-list witness without calling any solver.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::rat::{CertRat, ExactRat};
use crate::{Budget, CertError};

/// Affine exponent `const_part + sum_j coeff_j * var_j` over `Q`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct LinearExp {
    const_part: ExactRat,
    vars: BTreeMap<String, ExactRat>,
}

impl LinearExp {
    fn constant(c: ExactRat) -> Self {
        Self {
            const_part: c,
            vars: BTreeMap::new(),
        }
    }

    fn is_zero(&self) -> bool {
        self.const_part.is_zero() && self.vars.is_empty()
    }

    fn checked_add(&self, other: &Self, bits: u64) -> Result<Self, CertError> {
        let const_part = self.const_part.checked_add(&other.const_part, bits)?;
        let mut vars = self.vars.clone();
        for (k, v) in &other.vars {
            let next = match vars.get(k) {
                Some(prev) => prev.checked_add(v, bits)?,
                None => v.clone(),
            };
            if next.is_zero() {
                vars.remove(k);
            } else {
                vars.insert(k.clone(), next);
            }
        }
        Ok(Self { const_part, vars })
    }
}

/// Canonical monomial mapping base variable name to nonzero `LinearExp`.
type SymMono = BTreeMap<String, LinearExp>;
type SymPoly = BTreeMap<SymMono, ExactRat>;

/// Serialized factor `base^{const_exp + sum (var, coeff)}` in a canonical witness term.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertSymExpFactor {
    /// Positive base variable name.
    pub base: String,
    /// Linear variable terms `(var, coeff)` in strictly increasing variable order.
    pub exp_vars: Vec<(String, CertRat)>,
    /// Rational constant offset in the exponent.
    pub exp_const: CertRat,
}

/// Serialized canonical term `coeff * prod factors` in a `SymExpIdentityQ` witness.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertSymExpTerm {
    /// Nonzero reduced rational coefficient.
    pub coeff: CertRat,
    /// Factors in strictly increasing `base` order.
    pub factors: Vec<CertSymExpFactor>,
}

/// Structured symbolic-exponent expression for `SymExpIdentityQ` certificates.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum CertSymExpExpr {
    /// Rational constant.
    Rat { value: CertRat },
    /// Variable `v^1`.
    Var { name: String },
    /// Addition `left + right`.
    Add { left: Box<Self>, right: Box<Self> },
    /// Subtraction `left - right`.
    Sub { left: Box<Self>, right: Box<Self> },
    /// Multiplication `left * right`.
    Mul { left: Box<Self>, right: Box<Self> },
    /// Small nonnegative integer power `base^exp`.
    PowInt { base: Box<Self>, exp: u32 },
    /// Symbolic-exponent power `base^{exp_const + sum exp_vars}`.
    PowLinear {
        base: String,
        exp_vars: Vec<(String, CertRat)>,
        exp_const: CertRat,
    },
}

/// Verifies `lhs == rhs` in the symbolic-exponent ring against canonical `witness_terms`.
pub fn check_sym_exp_identity_q(
    lhs: &CertSymExpExpr,
    rhs: &CertSymExpExpr,
    witness_terms: &[CertSymExpTerm],
    budget: &Budget,
) -> Result<(), CertError> {
    let witness = decode_witness(witness_terms, budget)?;
    let mut nodes = 0usize;
    let left = eval_expr(lhs, budget, 0, &mut nodes)?;
    let right = eval_expr(rhs, budget, 0, &mut nodes)?;
    if left != witness || right != witness {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn decode_witness(terms: &[CertSymExpTerm], budget: &Budget) -> Result<SymPoly, CertError> {
    if terms.len() > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    let mut out = SymPoly::new();
    for term in terms {
        let coeff = term.coeff.to_exact(budget.max_int_bits)?;
        if coeff.is_zero() {
            return Err(CertError::NonCanonicalWitness);
        }
        let mut mono = SymMono::new();
        let mut prev_base: Option<&str> = None;
        for f in &term.factors {
            if f.base.is_empty() || prev_base.is_some_and(|p| f.base.as_str() <= p) {
                return Err(CertError::NonCanonicalWitness);
            }
            prev_base = Some(&f.base);
            let exp = decode_linear_exp(&f.exp_vars, &f.exp_const, budget)?;
            if exp.is_zero() {
                return Err(CertError::NonCanonicalWitness);
            }
            mono.insert(f.base.clone(), exp);
        }
        if out.insert(mono, coeff).is_some() {
            return Err(CertError::NonCanonicalWitness);
        }
    }
    Ok(out)
}

fn decode_linear_exp(
    exp_vars: &[(String, CertRat)],
    exp_const: &CertRat,
    budget: &Budget,
) -> Result<LinearExp, CertError> {
    let const_part = exp_const.to_exact(budget.max_int_bits)?;
    let mut vars = BTreeMap::new();
    let mut prev: Option<&str> = None;
    for (v, c) in exp_vars {
        if v.is_empty() || prev.is_some_and(|p| v.as_str() <= p) {
            return Err(CertError::NonCanonicalWitness);
        }
        prev = Some(v);
        let exact = c.to_exact(budget.max_int_bits)?;
        if exact.is_zero() {
            return Err(CertError::NonCanonicalWitness);
        }
        vars.insert(v.clone(), exact);
    }
    Ok(LinearExp { const_part, vars })
}

fn eval_expr(
    expr: &CertSymExpExpr,
    budget: &Budget,
    depth: usize,
    nodes: &mut usize,
) -> Result<SymPoly, CertError> {
    if depth > budget.max_depth {
        return Err(CertError::BudgetExceeded("depth"));
    }
    *nodes += 1;
    if *nodes > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    match expr {
        CertSymExpExpr::Rat { value } => eval_rat(value, budget.max_int_bits),
        CertSymExpExpr::Var { name } => eval_var(name),
        CertSymExpExpr::Add { left, right } => {
            let l = eval_expr(left, budget, depth + 1, nodes)?;
            let r = eval_expr(right, budget, depth + 1, nodes)?;
            poly_add(&l, &r, budget)
        }
        CertSymExpExpr::Sub { left, right } => {
            let l = eval_expr(left, budget, depth + 1, nodes)?;
            let r = eval_expr(right, budget, depth + 1, nodes)?;
            let neg_r = r.into_iter().map(|(k, v)| (k, v.neg())).collect();
            poly_add(&l, &neg_r, budget)
        }
        CertSymExpExpr::Mul { left, right } => {
            let l = eval_expr(left, budget, depth + 1, nodes)?;
            let r = eval_expr(right, budget, depth + 1, nodes)?;
            poly_mul(&l, &r, budget)
        }
        CertSymExpExpr::PowInt { base, exp } => {
            if *exp > budget.max_exponent {
                return Err(CertError::BudgetExceeded("exponent"));
            }
            let b = eval_expr(base, budget, depth + 1, nodes)?;
            poly_pow(&b, *exp, budget)
        }
        CertSymExpExpr::PowLinear {
            base,
            exp_vars,
            exp_const,
        } => eval_pow_linear(base, exp_vars, exp_const, budget),
    }
}

fn eval_rat(value: &CertRat, bits: u64) -> Result<SymPoly, CertError> {
    let v = value.to_exact(bits)?;
    let mut m = SymPoly::new();
    if !v.is_zero() {
        m.insert(SymMono::new(), v);
    }
    Ok(m)
}

fn eval_var(name: &str) -> Result<SymPoly, CertError> {
    if name.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    let mut mono = SymMono::new();
    mono.insert(name.to_owned(), LinearExp::constant(ExactRat::one()));
    Ok(SymPoly::from([(mono, ExactRat::one())]))
}

fn eval_pow_linear(
    base: &str,
    exp_vars: &[(String, CertRat)],
    exp_const: &CertRat,
    budget: &Budget,
) -> Result<SymPoly, CertError> {
    if base.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    let exp = decode_linear_exp(exp_vars, exp_const, budget)?;
    let mut mono = SymMono::new();
    if !exp.is_zero() {
        mono.insert(base.to_owned(), exp);
    }
    Ok(SymPoly::from([(mono, ExactRat::one())]))
}

fn poly_add(a: &SymPoly, b: &SymPoly, budget: &Budget) -> Result<SymPoly, CertError> {
    let mut out = a.clone();
    for (m, c) in b {
        let next = match out.get(m) {
            Some(prev) => prev.checked_add(c, budget.max_int_bits)?,
            None => c.clone(),
        };
        if next.is_zero() {
            out.remove(m);
        } else {
            out.insert(m.clone(), next);
        }
        if out.len() > budget.max_nodes {
            return Err(CertError::BudgetExceeded("nodes"));
        }
    }
    Ok(out)
}

fn poly_mul(a: &SymPoly, b: &SymPoly, budget: &Budget) -> Result<SymPoly, CertError> {
    let mut out = SymPoly::new();
    for (m1, c1) in a {
        for (m2, c2) in b {
            let mut mono = m1.clone();
            for (k, e) in m2 {
                let next = match mono.get(k) {
                    Some(prev) => prev.checked_add(e, budget.max_int_bits)?,
                    None => e.clone(),
                };
                if next.is_zero() {
                    mono.remove(k);
                } else {
                    mono.insert(k.clone(), next);
                }
            }
            let prod = c1.checked_mul(c2, budget.max_int_bits)?;
            let next_c = match out.get(&mono) {
                Some(prev) => prev.checked_add(&prod, budget.max_int_bits)?,
                None => prod,
            };
            if next_c.is_zero() {
                out.remove(&mono);
            } else {
                out.insert(mono, next_c);
            }
            if out.len() > budget.max_nodes {
                return Err(CertError::BudgetExceeded("nodes"));
            }
        }
    }
    Ok(out)
}

fn poly_pow(base: &SymPoly, mut exp: u32, budget: &Budget) -> Result<SymPoly, CertError> {
    let mut acc = SymPoly::from([(SymMono::new(), ExactRat::one())]);
    let mut cur = base.clone();
    while exp > 0 {
        if exp & 1 == 1 {
            acc = poly_mul(&acc, &cur, budget)?;
        }
        exp >>= 1;
        if exp > 0 {
            cur = poly_mul(&cur, &cur, budget)?;
        }
    }
    Ok(acc)
}
