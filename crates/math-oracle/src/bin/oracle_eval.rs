//! Offline differential corpus runner for `math-oracle`.

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::process::ExitCode;

use math_oracle::{Corpus, run_cases};

fn main() -> ExitCode {
    let Some(path) = env::args().nth(1) else {
        eprintln!("usage: oracle_eval <corpus.json>");
        return ExitCode::from(2);
    };
    let text = match fs::read_to_string(&path) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("error: cannot read {path}: {error}");
            return ExitCode::from(2);
        }
    };
    let corpus: Corpus = match serde_json::from_str(&text) {
        Ok(corpus) => corpus,
        Err(error) => {
            eprintln!("error: invalid corpus {path}: {error}");
            return ExitCode::from(2);
        }
    };
    match run_cases(&corpus.cases) {
        Ok(summary) => {
            println!(
                "oracle: {}/{} cases agree with SymPy {}",
                summary.agreed, summary.total, summary.sympy_version
            );
            for disagreement in &summary.disagreements {
                eprintln!("disagreement {}: {}", disagreement.id, disagreement.detail);
            }
            if summary.all_agreed() {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(error) => {
            eprintln!("oracle error: {error}");
            ExitCode::from(1)
        }
    }
}
