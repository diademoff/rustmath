//! Checked exact rational matrix operations with independently replayed
//! residuals, singularity witnesses, and complete nullspace bases.

use crate::{
    Budget, Error, Expr, Mode, Rational, Result, Session, Status, bind, compose, latex, present,
    proof,
};
use math_algebra::{MatrixInverse, inverse, matmul, nullspace, read_matrix};
use math_cert::linear::{
    self,
    matrix::{self, Certificate, Operation, Report, Request, Witness},
};
use math_kernel::op;
use serde::Serialize;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MatrixTask {
    Product,
    Inverse,
    Nullspace,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct MatrixStatement {
    #[serde(rename = "interpretation")]
    pub mode: Mode,
    pub task: MatrixTask,
    pub left: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub right: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum MatrixResult {
    Product {
        matrix: Vec<Vec<String>>,
        latex: String,
    },
    Inverse {
        matrix: Vec<Vec<String>>,
        latex: String,
    },
    Singular,
    Nullspace {
        rank: usize,
        free_indices: Vec<usize>,
        basis: Vec<Vec<String>>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct MatrixConclusion {
    pub status: Status,
    pub complete: bool,
    pub result: MatrixResult,
}

pub type CheckedMatrix = proof::Replayed<MatrixStatement, MatrixConclusion, Certificate>;

impl CheckedMatrix {
    /// Exact rational entries for a certified product or inverse matrix.
    pub fn matrix_values(&self, b: &mut Budget) -> Result<Option<Vec<Vec<Rational>>>> {
        b.check()?;
        let rows = match &self.certificate().report {
            Report::Product { matrix } | Report::Inverse { matrix } => matrix,
            Report::Singular | Report::Nullspace { .. } => return Ok(None),
        };
        parse_rows(rows, b).map(Some)
    }

    /// Exact rational basis vectors for a certified nullspace.
    pub fn nullspace_basis(&self, b: &mut Budget) -> Result<Option<Vec<Vec<Rational>>>> {
        b.check()?;
        let Report::Nullspace { basis, .. } = &self.certificate().report else {
            return Ok(None);
        };
        parse_rows(basis, b).map(Some)
    }
}

fn parse_rows(rows: &[Vec<String>], b: &mut Budget) -> Result<Vec<Vec<Rational>>> {
    b.reserve(rows.len().saturating_mul(size_of::<Vec<Rational>>()))?;
    rows.iter()
        .map(|row| {
            row.iter()
                .map(|c| present::coefficient(c, b))
                .collect::<Result<Vec<_>>>()
        })
        .collect()
}

fn encode_rows(rows: &[Vec<Rational>], b: &mut Budget) -> Result<Vec<Vec<String>>> {
    b.reserve(rows.len().saturating_mul(size_of::<Vec<String>>()))?;
    rows.iter().map(|r| bind::coefficients(r, b)).collect()
}

fn tex_rows(rows: &[Vec<String>], b: &mut Budget) -> Result<Vec<Vec<String>>> {
    b.reserve(rows.len().saturating_mul(size_of::<Vec<String>>()))?;
    rows.iter()
        .map(|row| {
            row.iter()
                .map(|x| {
                    b.work(1)?;
                    let t = present::rational(x);
                    b.output(t.len())?;
                    Ok(t)
                })
                .collect::<Result<Vec<_>>>()
        })
        .collect()
}

fn format_matrix_latex(rows: &[Vec<String>], b: &mut Budget) -> Result<String> {
    let mut row_exprs = Vec::with_capacity(rows.len());
    for row in rows {
        let mut cells = Vec::with_capacity(row.len());
        for entry in row {
            cells.push(present::coefficient(entry, b)?.to_expr(b)?);
        }
        let refs = cells.iter().collect::<Vec<_>>();
        row_exprs.push(compose::call(op::LIST, &refs, b)?);
    }
    let refs = row_exprs.iter().collect::<Vec<_>>();
    Ok(latex(&compose::call(op::MATRIX, &refs, b)?, b)?)
}

impl Session {
    fn check_matrix_context(&self) -> Result<()> {
        if self.variable().is_some() || !self.context.assumptions().is_empty() {
            return Err(Error::Unsupported(
                "matrix operations require no target variable or premises",
            ));
        }
        Ok(())
    }

    /// Compute and independently certify the exact product `left * right`.
    pub fn matrix_product(&self, left: &str, right: &str, b: &mut Budget) -> Result<CheckedMatrix> {
        self.check_matrix_context()?;
        let lhs = self.interpret(left, b)?;
        let rhs = self.interpret(right, b)?;
        let a = read_matrix(&lhs, b)?;
        let d = read_matrix(&rhs, b)?;
        let prod = matmul(&a, &d, b)?;
        let request = Request {
            mode: bind::mode(self),
            operation: Operation::Product {
                left: bind::program(&lhs, b)?,
                right: bind::program(&rhs, b)?,
            },
        };
        let evidence = Certificate {
            version: linear::VERSION,
            request,
            report: Report::Product {
                matrix: encode_rows(&prod, b)?,
            },
            witness: Witness::Residual,
        };
        replay(&evidence.request, &evidence, b)?;
        finish(&lhs, Some(&rhs), evidence, b)
    }

    /// Compute and independently certify `A^{-1}` or a nonzero kernel witness
    /// proving singularity of square rational matrix `source`.
    pub fn matrix_inverse(&self, source: &str, b: &mut Budget) -> Result<CheckedMatrix> {
        self.check_matrix_context()?;
        let expr = self.interpret(source, b)?;
        let a = read_matrix(&expr, b)?;
        let (report, witness) = match inverse(&a, b)? {
            MatrixInverse::Invertible { inverse } => (
                Report::Inverse {
                    matrix: encode_rows(&inverse, b)?,
                },
                Witness::Residual,
            ),
            MatrixInverse::Singular { kernel } => (
                Report::Singular,
                Witness::Kernel {
                    vector: bind::coefficients(&kernel, b)?,
                },
            ),
        };
        let request = Request {
            mode: bind::mode(self),
            operation: Operation::Inverse {
                matrix: bind::program(&expr, b)?,
            },
        };
        let evidence = Certificate {
            version: linear::VERSION,
            request,
            report,
            witness,
        };
        replay(&evidence.request, &evidence, b)?;
        finish(&expr, None, evidence, b)
    }

    /// Compute and independently certify the exact rank and complete nullspace
    /// basis of rectangular rational matrix `source`.
    pub fn matrix_nullspace(&self, source: &str, b: &mut Budget) -> Result<CheckedMatrix> {
        self.check_matrix_context()?;
        let expr = self.interpret(source, b)?;
        let a = read_matrix(&expr, b)?;
        let ns = nullspace(&a, b)?;
        let request = Request {
            mode: bind::mode(self),
            operation: Operation::Nullspace {
                matrix: bind::program(&expr, b)?,
            },
        };
        let evidence = Certificate {
            version: linear::VERSION,
            request,
            report: Report::Nullspace {
                rank: ns.rank,
                basis: encode_rows(&ns.basis, b)?,
            },
            witness: Witness::PivotMinor {
                rows: ns.minor.rows,
                columns: ns.minor.columns,
                lu: encode_rows(&ns.minor.lu, b)?,
            },
        };
        replay(&evidence.request, &evidence, b)?;
        finish(&expr, None, evidence, b)
    }

    /// Independently replay a matrix certificate against separately supplied
    /// expanded LaTeX matrices without invoking session definitions or pivots.
    pub fn verify_matrix_certificate(
        &self,
        task: MatrixTask,
        left: &str,
        right: Option<&str>,
        json: &str,
        b: &mut Budget,
    ) -> Result<CheckedMatrix> {
        self.check_matrix_context()?;
        b.input(json.len())?;
        b.reserve(json.len().saturating_mul(16))?;
        let evidence = matrix::decode(json)?;
        let lhs = self.parse(left, b)?;
        let rhs = right.map(|r| self.parse(r, b)).transpose()?;
        let operation = match (task, &rhs) {
            (MatrixTask::Product, Some(r)) => Operation::Product {
                left: bind::program(&lhs, b)?,
                right: bind::program(r, b)?,
            },
            (MatrixTask::Inverse, None) => Operation::Inverse {
                matrix: bind::program(&lhs, b)?,
            },
            (MatrixTask::Nullspace, None) => Operation::Nullspace {
                matrix: bind::program(&lhs, b)?,
            },
            _ => return Err(Error::Invalid("matrix operand arity does not match task")),
        };
        let expected = Request {
            mode: bind::mode(self),
            operation,
        };
        replay(&expected, &evidence, b)?;
        finish(&lhs, rhs.as_ref(), evidence, b)
    }
}

fn replay(expected: &Request, c: &Certificate, b: &mut Budget) -> Result<()> {
    let host = b.limits();
    proof::metered(b, |mut limits, charge| {
        limits.operations = host.operations;
        limits.bytes = host.bytes;
        matrix::verify_with(expected, c, limits, charge)
    })
}

fn finish(
    lhs: &Expr,
    rhs: Option<&Expr>,
    evidence: Certificate,
    b: &mut Budget,
) -> Result<CheckedMatrix> {
    let task = match &evidence.request.operation {
        Operation::Product { .. } => MatrixTask::Product,
        Operation::Inverse { .. } => MatrixTask::Inverse,
        Operation::Nullspace { .. } => MatrixTask::Nullspace,
    };
    let result = match (&evidence.report, &evidence.witness) {
        (Report::Product { matrix }, Witness::Residual) => MatrixResult::Product {
            matrix: tex_rows(matrix, b)?,
            latex: format_matrix_latex(matrix, b)?,
        },
        (Report::Inverse { matrix }, Witness::Residual) => MatrixResult::Inverse {
            matrix: tex_rows(matrix, b)?,
            latex: format_matrix_latex(matrix, b)?,
        },
        (Report::Singular, Witness::Kernel { .. }) => MatrixResult::Singular,
        (Report::Nullspace { rank, basis }, Witness::PivotMinor { columns, .. }) => {
            let cols = basis.first().map_or(*rank, Vec::len);
            let free_indices = (0..cols)
                .filter(|i| columns.binary_search(i).is_err())
                .collect();
            MatrixResult::Nullspace {
                rank: *rank,
                free_indices,
                basis: tex_rows(basis, b)?,
            }
        }
        _ => return Err(Error::Invariant("unexpected checked matrix report")),
    };
    let statement = MatrixStatement {
        mode: evidence.request.mode,
        task,
        left: latex(lhs, b)?,
        right: rhs.map(|e| latex(e, b)).transpose()?,
    };
    let conclusion = MatrixConclusion {
        status: Status::Certified,
        complete: true,
        result,
    };
    b.check()?;
    Ok(CheckedMatrix::from_replay(statement, conclusion, evidence))
}
