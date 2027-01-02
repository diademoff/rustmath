//! Sparse extraction of exact affine systems in a declared variable order.
//! Values are moved at the last use of a graph edge. Only the final array of
//! coefficients is dense. The independent checker uses its own arithmetic.

use crate::{Budget, Error, LinearSolution, Q, Result, columns::charge, solve_linear};
use math_kernel::{Expr, Id, Namespace, Term, op};
use std::collections::{BTreeMap, HashMap};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinearSystem {
    pub matrix: Vec<Vec<Q>>,
    pub rhs: Vec<Q>,
}

const SHAPE: Error = Error::Unsupported("expected affine equalities or a closed augmented matrix");
const PRODUCT: Error =
    Error::Unsupported("expected total affine arithmetic over rational constants");

struct Form {
    offset: Q,
    entries: BTreeMap<usize, Q>,
}

impl Form {
    fn number(x: Q) -> Self {
        Self {
            offset: x,
            entries: BTreeMap::new(),
        }
    }

    fn copy(&self, b: &mut Budget) -> Result<Self> {
        b.work(self.entries.len() as u64)?;
        b.reserve(self.entries.len().saturating_mul(160))?;
        for q in self.entries.values().chain([&self.offset]) {
            b.reserve(q.bits().div_ceil(4))?;
        }
        Ok(Self {
            offset: self.offset.clone(),
            entries: self.entries.clone(),
        })
    }

    fn scale(mut self, q: &Q, b: &mut Budget) -> Result<Self> {
        if q.is_zero() {
            return Ok(Self::number(Q::zero()));
        }
        if q.is_one() {
            return Ok(self);
        }
        self.offset = self.offset.mul(q, b)?;
        for v in self.entries.values_mut() {
            *v = v.mul(q, b)?;
        }
        Ok(self)
    }

    fn add(mut self, mut other: Self, b: &mut Budget) -> Result<Self> {
        if self.entries.len() < other.entries.len() {
            std::mem::swap(&mut self, &mut other);
        }
        self.offset = self.offset.add(&other.offset, b)?;
        for (i, c) in other.entries {
            b.work(1)?;
            let sum = if let Some(prev) = self.entries.remove(&i) {
                prev.add(&c, b)?
            } else {
                c
            };
            if !sum.is_zero() {
                self.entries.insert(i, sum);
            }
        }
        Ok(self)
    }

    fn sub(self, other: Self, b: &mut Budget) -> Result<Self> {
        self.add(other.scale(&Q::from(-1), b)?, b)
    }

    fn combine(self, symbol: &str, other: Self, b: &mut Budget) -> Result<Self> {
        match symbol {
            op::ADD => self.add(other, b),
            op::SUB => self.sub(other, b),
            op::MUL if self.entries.is_empty() => other.scale(&self.offset, b),
            op::MUL if other.entries.is_empty() => self.scale(&other.offset, b),
            op::DIV if other.entries.is_empty() => self.scale(&Q::one().div(&other.offset, b)?, b),
            _ => Err(PRODUCT),
        }
    }
}

struct Scalars {
    forms: HashMap<Id, Form>,
    uses: HashMap<Id, usize>,
}

impl Scalars {
    fn take(&mut self, key: Id, b: &mut Budget) -> Result<Form> {
        let left = self.uses.get_mut(&key).ok_or(SHAPE)?;
        *left = left.checked_sub(1).ok_or(SHAPE)?;
        if *left == 0 {
            self.forms.remove(&key).ok_or(SHAPE)
        } else {
            self.forms.get(&key).ok_or(SHAPE)?.copy(b)
        }
    }

    fn apply(&mut self, name: &str, args: &[Id], b: &mut Budget) -> Result<Form> {
        match (name, args) {
            (op::REQUIRE, [value, rest @ ..]) if !rest.is_empty() => {
                for &guard in rest {
                    self.take(guard, b)?;
                }
                self.take(*value, b)
            }
            (op::NEG, [x]) => self.take(*x, b)?.scale(&Q::from(-1), b),
            (_, [x, y]) => self.take(*x, b)?.combine(name, self.take(*y, b)?, b),
            _ => Err(PRODUCT),
        }
    }

    fn read(
        expr: &Expr,
        variables: &HashMap<&str, usize>,
        augmented: bool,
        b: &mut Budget,
    ) -> Result<Self> {
        let order = expr.postorder(b)?;
        b.reserve(order.len().saturating_mul(224))?;
        let mut table = Self {
            forms: HashMap::new(),
            uses: HashMap::new(),
        };
        for &id in &order {
            if let Term::Apply { args, .. } = expr.term(id)? {
                // Rows may repeat in the source. Their scalar operands remain
                // live until all output rows have been gathered.
                b.work(args.len() as u64)?;
                for &key in args.iter() {
                    *table.uses.entry(key).or_default() += 1;
                }
            }
        }
        for id in order {
            b.work(1)?;
            let form = match expr.term(id)? {
                Term::Number(text) => Form::number(Q::decimal(text, b)?),
                Term::Symbol(Namespace::System, _) => continue,
                Term::Symbol(Namespace::User, name) if !augmented => {
                    let index = *variables.get(name.as_ref()).ok_or(Error::Unsupported(
                        "an undeclared parameter occurs in the system",
                    ))?;
                    b.reserve(160)?;
                    Form {
                        offset: Q::zero(),
                        entries: BTreeMap::from([(index, Q::one())]),
                    }
                }
                Term::Symbol(Namespace::User, _) => return Err(SHAPE),
                Term::Apply { head, args } => {
                    let name = expr.term(*head)?.as_system().ok_or(PRODUCT)?;
                    if matches!(name, op::EQ | op::LIST | op::MATRIX | "System") {
                        continue;
                    }
                    table.apply(name, args, b)?
                }
            };
            table.forms.insert(id, form);
        }
        Ok(table)
    }
}

impl LinearSystem {
    /// A single equality, a system of equalities or an explicit augmented
    /// matrix. An equation independent of all variables is still a constraint.
    pub fn read(expr: &Expr, names: &[&str], b: &mut Budget) -> Result<Self> {
        let n = names.len();
        if n == 0 {
            return Err(SHAPE);
        }
        b.reserve(n.saturating_mul(64))?;
        let mut vars = HashMap::new();
        for (i, &key) in names.iter().enumerate() {
            b.work(key.len() as u64)?;
            if key.is_empty() || vars.insert(key, i).is_some() {
                return Err(SHAPE);
            }
        }
        let root = expr.root();
        let (augmented, rows) = match expr.system_call(root) {
            Some((op::EQ, _)) => (false, std::slice::from_ref(&root)),
            Some(("System", rows)) if !rows.is_empty() => (false, rows),
            Some((op::MATRIX, rows)) if !rows.is_empty() => (true, rows),
            _ => return Err(SHAPE),
        };
        let table = Scalars::read(expr, &vars, augmented, b)?;
        charge(rows.len().saturating_mul(n + 2), b)?;
        let mut matrix = Vec::with_capacity(rows.len());
        let mut rhs = Vec::with_capacity(rows.len());
        for &id in rows {
            b.check()?;
            let (row, value) = match expr.system_call(id) {
                Some((op::LIST, cells)) if augmented && cells.len() == n + 1 => {
                    let mut row = Vec::with_capacity(n + 1);
                    for i in cells {
                        let v = table.forms.get(i).ok_or(SHAPE)?;
                        b.reserve(v.offset.bits().div_ceil(4))?;
                        row.push(v.offset.clone());
                    }
                    let right = row.pop().ok_or(SHAPE)?;
                    (row, right)
                }
                Some((op::EQ, [lhs, right])) if !augmented => {
                    let left = table.forms.get(lhs).ok_or(SHAPE)?.copy(b)?;
                    let right = table.forms.get(right).ok_or(SHAPE)?.copy(b)?;
                    let difference = left.sub(right, b)?;
                    let mut row = vec![Q::zero(); n];
                    for (i, v) in difference.entries {
                        row[i] = v;
                    }
                    (row, difference.offset.neg())
                }
                _ => return Err(SHAPE),
            };
            matrix.push(row);
            rhs.push(value);
        }
        Ok(Self { matrix, rhs })
    }

    pub fn solve(&self, b: &mut Budget) -> Result<LinearSolution> {
        solve_linear(&self.matrix, &self.rhs, b)
    }
}

/// Extract a nonempty rectangular matrix of closed rational constants.
pub fn read_matrix(expr: &Expr, b: &mut Budget) -> Result<Vec<Vec<Q>>> {
    let Some((op::MATRIX, rows)) = expr.system_call(expr.root()) else {
        return Err(Error::Unsupported("expected a closed rational matrix"));
    };
    if rows.is_empty() {
        return Err(Error::Unsupported("expected a nonempty matrix"));
    }
    let vars = HashMap::new();
    let table = Scalars::read(expr, &vars, true, b)?;
    let mut out = Vec::with_capacity(rows.len());
    let mut cols: Option<usize> = None;
    for &id in rows {
        b.check()?;
        let Some((op::LIST, cells)) = expr.system_call(id) else {
            return Err(Error::Unsupported("expected matrix rows"));
        };
        if cells.is_empty() || cols.is_some_and(|w| w != cells.len()) {
            return Err(Error::Unsupported("expected a nonempty rectangular matrix"));
        }
        cols = Some(cells.len());
        charge(cells.len(), b)?;
        let mut row = Vec::with_capacity(cells.len());
        for cell in cells {
            let v = table
                .forms
                .get(cell)
                .ok_or(Error::Unsupported("expected closed rational entries"))?;
            b.reserve(v.offset.bits().div_ceil(4))?;
            row.push(v.offset.clone());
        }
        out.push(row);
    }
    Ok(out)
}
