//! Process bridge to the isolated Python oracle.

use std::env;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::Value;

use crate::OracleError;

/// Returns the configured Python interpreter.
///
/// `MATH_ORACLE_PYTHON` overrides the default local `uv` virtual environment.
#[must_use]
pub fn python_path() -> PathBuf {
    env::var_os("MATH_ORACLE_PYTHON").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join("python/.venv/bin/python"),
        PathBuf::from,
    )
}

fn script_path(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("python")
        .join(name)
}

pub(crate) fn run(request: &Value) -> Result<Value, OracleError> {
    run_script("oracle.py", request)
}

pub(crate) fn run_script(script_name: &str, request: &Value) -> Result<Value, OracleError> {
    let python = python_path();
    if !python.is_file() {
        return Err(OracleError::PythonMissing(python));
    }
    let payload = serde_json::to_vec(request)
        .map_err(|error| OracleError::Decode(format!("request: {error}")))?;
    let output = invoke(&python, &script_path(script_name), &payload)?;
    serde_json::from_slice(&output).map_err(|error| OracleError::Decode(error.to_string()))
}

fn invoke(python: &Path, script: &Path, payload: &[u8]) -> Result<Vec<u8>, OracleError> {
    let mut child = Command::new(python)
        .arg(script)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| OracleError::Python {
            status: "spawn".to_owned(),
            stderr: error.to_string(),
        })?;
    let mut stdin = child.stdin.take().ok_or_else(|| OracleError::Python {
        status: "stdin".to_owned(),
        stderr: "stdin pipe unavailable".to_owned(),
    })?;
    stdin
        .write_all(payload)
        .map_err(|error| OracleError::Python {
            status: "write".to_owned(),
            stderr: error.to_string(),
        })?;
    drop(stdin);
    let output = child
        .wait_with_output()
        .map_err(|error| OracleError::Python {
            status: "wait".to_owned(),
            stderr: error.to_string(),
        })?;
    if !output.status.success() {
        return Err(OracleError::Python {
            status: output.status.to_string(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        });
    }
    Ok(output.stdout)
}
