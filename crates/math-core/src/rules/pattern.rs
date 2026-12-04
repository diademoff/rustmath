//! Parser and instantiator for the rule pattern mini-language (`docs/PLAN.md` §3.2).

use std::collections::BTreeMap;
use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, MathConst, RelOp};
use crate::num::Int;

use super::RuleError;

/// One parsed pattern or rewrite template.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Pattern {
    /// Metavariable such as `$lhs`, including the leading `$`.
    Var(String),
    /// Integer literal.
    Int(Int),
    /// Mathematical constant such as `e`.
    Const(MathConst),
    /// Sum of terms.
    Add(Vec<Self>),
    /// Product of factors.
    Mul(Vec<Self>),
    /// Power `base ^ exponent`.
    Pow(Box<Self>, Box<Self>),
    /// Typed function call.
    Func(FuncKind, Vec<Self>),
    /// Relation such as `$lhs = $rhs`.
    Rel(RelOp, Box<Self>, Box<Self>),
}

impl Pattern {
    /// Parses one pattern; returns [`RuleError::InvalidPattern`] on malformed syntax.
    pub fn parse(input: &str) -> Result<Self, RuleError> {
        let mut parser = Parser {
            input: input.as_bytes(),
            pos: 0,
        };
        let pattern = parser.parse_relation()?;
        parser.skip_ws();
        if parser.pos == parser.input.len() {
            Ok(pattern)
        } else {
            Err(parser.error("trailing input"))
        }
    }

    /// Collects every metavariable name used by this pattern.
    #[must_use]
    pub fn metavars(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        self.collect_metavars(&mut out);
        out
    }

    /// Builds an [`Expr`] by substituting every metavariable from `env`.
    ///
    /// # Errors
    ///
    /// Returns [`RuleError::UnboundMetavar`] when a name has no binding.
    pub fn instantiate(&self, env: &BTreeMap<String, Expr>) -> Result<Expr, RuleError> {
        match self {
            Self::Var(name) => env
                .get(name)
                .cloned()
                .ok_or_else(|| RuleError::UnboundMetavar {
                    rule: String::new(),
                    name: name.clone(),
                }),
            Self::Int(value) => Ok(Expr::Int(value.clone())),
            Self::Const(value) => Ok(Expr::constant(*value)),
            Self::Add(items) => instantiate_seq(items, env, Expr::add),
            Self::Mul(factors) => instantiate_seq(factors, env, Expr::mul),
            Self::Pow(base, exponent) => Ok(Expr::pow(
                base.instantiate(env)?,
                exponent.instantiate(env)?,
            )),
            Self::Func(kind, args) => Ok(Expr::func(*kind, instantiate_vec(args, env)?)),
            Self::Rel(op, left, right) => Ok(Expr::rel(
                *op,
                left.instantiate(env)?,
                right.instantiate(env)?,
            )),
        }
    }

    fn collect_metavars(&self, out: &mut BTreeSet<String>) {
        match self {
            Self::Var(name) => {
                out.insert(name.clone());
            }
            Self::Add(items) | Self::Mul(items) => {
                for item in items {
                    item.collect_metavars(out);
                }
            }
            Self::Pow(base, exponent) => {
                base.collect_metavars(out);
                exponent.collect_metavars(out);
            }
            Self::Func(_, args) => {
                for arg in args {
                    arg.collect_metavars(out);
                }
            }
            Self::Rel(_, left, right) => {
                left.collect_metavars(out);
                right.collect_metavars(out);
            }
            Self::Int(_) | Self::Const(_) => {}
        }
    }
}

fn instantiate_vec(
    items: &[Pattern],
    env: &BTreeMap<String, Expr>,
) -> Result<Vec<Expr>, RuleError> {
    items.iter().map(|item| item.instantiate(env)).collect()
}

fn instantiate_seq(
    items: &[Pattern],
    env: &BTreeMap<String, Expr>,
    build: fn(Vec<Expr>) -> Expr,
) -> Result<Expr, RuleError> {
    Ok(build(instantiate_vec(items, env)?))
}

struct Parser<'a> {
    input: &'a [u8],
    pos: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.input.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.pos += 1;
        }
    }

    fn error(&self, reason: &str) -> RuleError {
        RuleError::InvalidPattern(format!("byte {}: {reason}", self.pos))
    }

    fn parse_relation(&mut self) -> Result<Pattern, RuleError> {
        let left = self.parse_expr()?;
        self.skip_ws();
        let Some(op) = self.parse_rel_op() else {
            return Ok(left);
        };
        let right = self.parse_expr()?;
        Ok(Pattern::Rel(op, Box::new(left), Box::new(right)))
    }

    fn parse_rel_op(&mut self) -> Option<RelOp> {
        for (text, op) in [
            ("!=", RelOp::Neq),
            ("<=", RelOp::Le),
            (">=", RelOp::Ge),
            ("=", RelOp::Eq),
            ("<", RelOp::Lt),
            (">", RelOp::Gt),
        ] {
            let bytes = text.as_bytes();
            if self.input.get(self.pos..self.pos + bytes.len()) == Some(bytes) {
                self.pos += bytes.len();
                return Some(op);
            }
        }
        None
    }

    fn parse_expr(&mut self) -> Result<Pattern, RuleError> {
        let first = self.parse_term()?;
        let mut rest = Vec::new();
        loop {
            self.skip_ws();
            match self.peek() {
                Some(b'+') => {
                    self.pos += 1;
                    rest.push(self.parse_term()?);
                }
                Some(b'-') => {
                    self.pos += 1;
                    let term = self.parse_term()?;
                    rest.push(negative(term));
                }
                _ => break,
            }
        }
        if rest.is_empty() {
            Ok(first)
        } else {
            let mut terms = vec![first];
            terms.extend(rest);
            Ok(Pattern::Add(terms))
        }
    }

    fn parse_term(&mut self) -> Result<Pattern, RuleError> {
        let first = self.parse_factor()?;
        let mut factors = vec![first];
        loop {
            self.skip_ws();
            match self.peek() {
                Some(b'*') => {
                    self.pos += 1;
                    factors.push(self.parse_factor()?);
                }
                Some(b'/') => {
                    self.pos += 1;
                    let divisor = self.parse_factor()?;
                    factors.push(Pattern::Pow(
                        Box::new(divisor),
                        Box::new(Pattern::Int(Int::from_i64(-1))),
                    ));
                }
                _ => break,
            }
        }
        if factors.len() == 1 {
            factors.pop().ok_or_else(|| self.error("empty term"))
        } else {
            Ok(Pattern::Mul(factors))
        }
    }

    fn parse_factor(&mut self) -> Result<Pattern, RuleError> {
        self.skip_ws();
        if self.peek() == Some(b'-') {
            self.pos += 1;
            return Ok(negative(self.parse_factor()?));
        }
        if self.peek() == Some(b'+') {
            self.pos += 1;
            return self.parse_factor();
        }
        let atom = self.parse_atom()?;
        self.skip_ws();
        if self.peek() == Some(b'^') {
            self.pos += 1;
            let exponent = self.parse_factor()?;
            return Ok(Pattern::Pow(Box::new(atom), Box::new(exponent)));
        }
        Ok(atom)
    }

    fn parse_atom(&mut self) -> Result<Pattern, RuleError> {
        self.skip_ws();
        match self.peek() {
            Some(b'(') => {
                self.pos += 1;
                let inner = self.parse_expr()?;
                self.skip_ws();
                if self.peek() == Some(b')') {
                    self.pos += 1;
                    Ok(inner)
                } else {
                    Err(self.error("expected ')'"))
                }
            }
            Some(b'$') => self.parse_metavar(),
            Some(b'0'..=b'9') => self.parse_int(),
            Some(b'a'..=b'z') => self.parse_func(),
            _ => Err(self.error("expected metavariable, integer, function or '('")),
        }
    }

    fn parse_metavar(&mut self) -> Result<Pattern, RuleError> {
        self.pos += 1;
        let start = self.pos;
        match self.peek() {
            Some(b'a'..=b'z') => self.pos += 1,
            _ => return Err(self.error("metavariable must start with a lowercase letter")),
        }
        while matches!(self.peek(), Some(b'a'..=b'z' | b'0'..=b'9' | b'_')) {
            self.pos += 1;
        }
        let text = std::str::from_utf8(&self.input[start..self.pos])
            .map_err(|_| self.error("invalid metavariable encoding"))?;
        Ok(Pattern::Var(format!("${text}")))
    }

    fn parse_int(&mut self) -> Result<Pattern, RuleError> {
        let start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        let text = std::str::from_utf8(&self.input[start..self.pos])
            .map_err(|_| self.error("invalid integer encoding"))?;
        Int::parse_decimal(text)
            .map(Pattern::Int)
            .map_err(|_| self.error("invalid integer literal"))
    }

    fn parse_func(&mut self) -> Result<Pattern, RuleError> {
        let start = self.pos;
        while matches!(
            self.peek(),
            Some(b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_')
        ) {
            self.pos += 1;
        }
        let name = std::str::from_utf8(&self.input[start..self.pos])
            .map_err(|_| self.error("invalid function name"))?;
        if name == "e" && self.peek() != Some(b'(') {
            return Ok(Pattern::Const(MathConst::E));
        }
        let (kind, arity) = match name {
            "sqrt" => (FuncKind::Sqrt, 1),
            "abs" => (FuncKind::Abs, 1),
            "ln" => (FuncKind::Ln, 1),
            "log10" => (FuncKind::Log10, 1),
            "log" => (FuncKind::Log, 2),
            "root" => (FuncKind::Root, 2),
            _ => return Err(self.error("unknown function")),
        };
        self.skip_ws();
        if self.peek() != Some(b'(') {
            return Err(self.error("expected '(' after function name"));
        }
        self.pos += 1;
        let mut args = vec![self.parse_expr()?];
        self.skip_ws();
        while self.peek() == Some(b',') {
            self.pos += 1;
            args.push(self.parse_expr()?);
            self.skip_ws();
        }
        if self.peek() != Some(b')') {
            return Err(self.error("expected ')' after arguments"));
        }
        if args.len() != arity {
            return Err(self.error("wrong function arity"));
        }
        self.pos += 1;
        Ok(Pattern::Func(kind, args))
    }
}

fn negative(inner: Pattern) -> Pattern {
    Pattern::Mul(vec![Pattern::Int(Int::from_i64(-1)), inner])
}
