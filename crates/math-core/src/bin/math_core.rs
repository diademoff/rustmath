//! Headless `math-core` command-line interface.
//!
//! The binary owns argument parsing, text rendering and exit codes. The
//! `math-core` library exposes only the solving and verification API.

mod json_out;

use std::env;
use std::process::ExitCode;

use math_core::ast::{Answer, MethodId, Opts, ParseError, Report, Solution, SymbolId, Unsupported};
use math_core::{parse_protocol, solve, to_expr, verify};

use json_out::{EXIT_OK, EXIT_USAGE, EXIT_VERIFICATION};

const USAGE: &str = "usage:
  math-core solve '<proto>' [--steps] [--json] [--var <name>] [--method <method_id>]
  math-core verify '<proto>'
methods: arithmetic_standard, linear_standard, quadratic_formula, quadratic_factoring";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Command {
    Solve,
    Verify,
}

#[derive(Debug)]
struct Cli {
    command: Command,
    input: String,
    show_steps: bool,
    json: bool,
    var: Option<String>,
    method: Option<MethodId>,
}

enum Failure {
    Parse(ParseError),
    Solve(Unsupported),
}

fn main() -> ExitCode {
    let raw = env::args_os()
        .skip(1)
        .map(|arg| arg.to_string_lossy().into_owned())
        .collect::<Vec<_>>();
    if raw.iter().any(|arg| arg == "-h" || arg == "--help") {
        println!("{USAGE}");
        return ExitCode::from(EXIT_OK);
    }
    let wants_json = raw.iter().any(|arg| arg == "--json");
    let cli = match parse_args(&raw) {
        Ok(cli) => cli,
        Err(message) => {
            report_usage(&message, wants_json);
            return ExitCode::from(EXIT_USAGE);
        }
    };
    ExitCode::from(run(&cli))
}

fn parse_args(args: &[String]) -> Result<Cli, String> {
    let Some(first) = args.first() else {
        return Err("missing subcommand".to_owned());
    };
    let command = match first.as_str() {
        "solve" => Command::Solve,
        "verify" => Command::Verify,
        other => return Err(format!("unknown subcommand {other:?}")),
    };
    let mut cli = Cli {
        command,
        input: String::new(),
        show_steps: false,
        json: false,
        var: None,
        method: None,
    };
    let mut has_input = false;
    let mut index = 1;
    while index < args.len() {
        match args[index].as_str() {
            "--steps" => cli.show_steps = true,
            "--json" => cli.json = true,
            "--var" => {
                index += 1;
                cli.var = Some(value_at(args, index, "--var")?);
            }
            "--method" => {
                index += 1;
                let name = value_at(args, index, "--method")?;
                cli.method = Some(parse_method(&name)?);
            }
            flag if flag.starts_with("--") => return Err(format!("unknown option {flag:?}")),
            positional => {
                if has_input {
                    return Err("unexpected extra input".to_owned());
                }
                cli.input = positional.to_owned();
                has_input = true;
            }
        }
        index += 1;
    }
    if !has_input {
        return Err("missing protocol input".to_owned());
    }
    Ok(cli)
}

fn value_at(args: &[String], index: usize, flag: &str) -> Result<String, String> {
    args.get(index)
        .cloned()
        .ok_or_else(|| format!("{flag} requires a value"))
}

fn parse_method(name: &str) -> Result<MethodId, String> {
    match name {
        "arithmetic_standard" => Ok(MethodId::ArithmeticStandard),
        "linear_standard" => Ok(MethodId::LinearStandard),
        "quadratic_formula" => Ok(MethodId::QuadraticFormula),
        "quadratic_factoring" => Ok(MethodId::QuadraticFactoring),
        other => Err(format!("unknown method {other:?}")),
    }
}

fn report_usage(message: &str, json: bool) {
    if json {
        let payload = json_out::usage_error_json(message);
        println!("{}", json_out::render(&payload));
    } else {
        eprintln!("error: {message}");
        eprintln!("{USAGE}");
    }
}

fn run(cli: &Cli) -> u8 {
    match cli.command {
        Command::Solve => run_solve(cli),
        Command::Verify => run_verify(cli),
    }
}

fn prepare(cli: &Cli) -> Result<Solution, Failure> {
    let node = parse_protocol(&cli.input).map_err(Failure::Parse)?;
    let expr = to_expr(&node).map_err(Failure::Parse)?;
    let mut opts = Opts::new();
    if let Some(name) = &cli.var {
        opts = opts.with_target_var(SymbolId::new(name.clone()));
    }
    if let Some(method) = cli.method {
        opts = opts.with_method(method);
    }
    solve(&expr, &opts).map_err(Failure::Solve)
}

fn run_solve(cli: &Cli) -> u8 {
    let solution = match prepare(cli) {
        Ok(solution) => solution,
        Err(failure) => return emit_failure(cli, &failure, cli.json),
    };
    let report = verify(&solution);
    if cli.json {
        let payload = json_out::solution_json(&solution, &report, &cli.input);
        println!("{}", json_out::render(&payload));
    } else {
        print_text(&solution, &report, cli.show_steps);
    }
    if report.passed() {
        EXIT_OK
    } else {
        EXIT_VERIFICATION
    }
}

fn run_verify(cli: &Cli) -> u8 {
    let solution = match prepare(cli) {
        Ok(solution) => solution,
        Err(failure) => return emit_failure(cli, &failure, true),
    };
    let report = verify(&solution);
    println!(
        "{}",
        json_out::render(&json_out::report_json(&report, &cli.input))
    );
    if report.passed() {
        EXIT_OK
    } else {
        EXIT_VERIFICATION
    }
}

fn emit_failure(cli: &Cli, failure: &Failure, json: bool) -> u8 {
    match failure {
        Failure::Parse(error) => {
            if json {
                let payload = json_out::parse_error_json(&cli.input, error);
                println!("{}", json_out::render(&payload));
            } else {
                eprintln!("parse error: {error}");
            }
            EXIT_USAGE
        }
        Failure::Solve(error) => {
            let (payload, code) = json_out::unsupported_json(&cli.input, error);
            if json {
                println!("{}", json_out::render(&payload));
            } else {
                eprintln!("error: {}", unsupported_text(error));
            }
            code
        }
    }
}

fn print_text(solution: &Solution, report: &Report, show_steps: bool) {
    let status = if report.passed() {
        "solved"
    } else {
        "verification_failed"
    };
    let plan = solution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect::<Vec<_>>()
        .join(", ");
    println!("status: {status}");
    println!("problem: {}", solution.problem);
    println!("method: {}", json_out::method_name(solution.method));
    println!("plan: {plan}");
    if show_steps {
        print_step_trace(&solution.steps);
    }
    println!("answer: {}", answer_text(&solution.answer));
    println!("verified: {}", report.passed());
}

fn print_step_trace(steps: &[math_core::ast::Step]) {
    for (index, step) in steps.iter().enumerate() {
        println!("step {}: {}", index + 1, step.rule.as_str());
        println!("  before: {}", step.before);
        println!("  after: {}", step.after);
        println!(
            "  obligation: {}",
            json_out::obligation_name(&step.obligation)
        );
        println!(
            "  confidence: {}",
            json_out::confidence_name(step.confidence)
        );
    }
}

fn answer_text(answer: &Answer) -> String {
    match answer {
        Answer::Expr(expr) => expr.to_string(),
        Answer::RootSet {
            roots,
            completeness,
        } => {
            let items = roots
                .iter()
                .map(|root| {
                    if root.multiplicity > 1 {
                        format!("{} (multiplicity {})", root.expr, root.multiplicity)
                    } else {
                        root.expr.to_string()
                    }
                })
                .collect::<Vec<_>>();
            format!(
                "{{{}}} (completeness: {})",
                items.join(", "),
                json_out::completeness_name(*completeness)
            )
        }
        Answer::NoSolution { base_set } => {
            format!("no solution in {}", json_out::base_set_name(*base_set))
        }
        Answer::Identity(_) => "identity on the active domain".to_owned(),
        _ => "unknown".to_owned(),
    }
}

fn unsupported_text(error: &Unsupported) -> String {
    match error {
        Unsupported::OutOfScope(reason) => format!("out of scope: {reason}"),
        Unsupported::NeedsAssumption { reason, symbols } => {
            let names = symbols
                .iter()
                .map(SymbolId::as_str)
                .collect::<Vec<_>>()
                .join(", ");
            format!("needs assumption: {reason} ({names})")
        }
        Unsupported::StepLimitExceeded { method, limit } => format!(
            "step limit exceeded: {} (limit {limit})",
            json_out::method_name(*method)
        ),
        Unsupported::VerificationFailed { rule, failure } => {
            format!("verification failed at {}: {failure:?}", rule.as_str())
        }
        Unsupported::ParseFailure(parse) => format!("parse error: {parse}"),
        _ => "unsupported problem".to_owned(),
    }
}
