//! Headless `math-core` command-line interface.
//!
//! The binary owns argument parsing, text rendering and exit codes. The
//! `math-core` library exposes only the solving and verification API.

mod batch;
mod json_out;
mod json_out_m2;
mod json_out_m3;
mod json_out_m4;
mod json_out_m4_names;
use std::env;
use std::process::ExitCode;

use math_core::ast::{
    AnalysisMode, Confidence, MethodId, Opts, ParseError, Report, Solution, SymbolId, Unsupported,
};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

use json_out::{EXIT_OK, EXIT_USAGE, EXIT_VERIFICATION};

const USAGE: &str = "usage:
  math-core solve '<proto>' [--steps] [--json] [--var <name>] [--vars x,y] [--method <method_id>] [--area] [--deriv-order <N>] [--complex] [--polar] [--conic] [--analyze]
  math-core verify '<proto>'
methods: arithmetic_standard, linear_standard, quadratic_formula, quadratic_factoring,
         poly_standard, system_gaussian, deriv_standard, limit_lhopital, integral_by_parts,
         integral_definite, area_split_zeros, complex_arith, matrix_det, series_convergence,
         conic_classify, function_analyze, ode_first_order, ... (all 69 built-in method ids)";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Command {
    Solve,
    Verify,
    Batch,
}

#[derive(Debug)]
struct Cli {
    command: Command,
    input: String,
    show_steps: bool,
    json: bool,
    area: bool,
    deriv_order: Option<u8>,
    allow_complex: bool,
    polar: bool,
    conic: bool,
    analyze: bool,
    var: Option<String>,
    vars: Option<Vec<String>>,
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
        "batch" => Command::Batch,
        other => return Err(format!("unknown subcommand {other:?}")),
    };
    let mut cli = Cli {
        command,
        input: String::new(),
        show_steps: false,
        json: false,
        area: false,
        deriv_order: None,
        allow_complex: false,
        polar: false,
        conic: false,
        analyze: false,
        var: None,
        vars: None,
        method: None,
    };
    let mut has_input = false;
    let mut index = 1;
    while index < args.len() {
        index = parse_one(&mut cli, args, index, &mut has_input)?;
    }
    if !has_input && command != Command::Batch {
        return Err("missing protocol input".to_owned());
    }
    check_analysis_flags(&cli)?;
    Ok(cli)
}

fn parse_one(
    cli: &mut Cli,
    args: &[String],
    index: usize,
    has_input: &mut bool,
) -> Result<usize, String> {
    match args[index].as_str() {
        "--steps" => cli.show_steps = true,
        "--json" => cli.json = true,
        "--area" => cli.area = true,
        "--complex" => cli.allow_complex = true,
        "--polar" => cli.polar = true,
        "--conic" => cli.conic = true,
        "--analyze" => cli.analyze = true,
        "--deriv-order" | "--var" | "--vars" | "--method" => {
            return parse_valued(cli, args, index);
        }
        flag if flag.starts_with("--") => return Err(format!("unknown option {flag:?}")),
        positional => {
            if *has_input {
                return Err("unexpected extra input".to_owned());
            }
            cli.input = positional.to_owned();
            *has_input = true;
        }
    }
    Ok(index + 1)
}

fn parse_valued(cli: &mut Cli, args: &[String], index: usize) -> Result<usize, String> {
    let next = index + 1;
    match args[index].as_str() {
        "--deriv-order" => {
            let raw = value_at(args, next, "--deriv-order")?;
            cli.deriv_order = Some(json_out_m3::parse_deriv_order(&raw)?);
        }
        "--var" => cli.var = Some(value_at(args, next, "--var")?),
        "--vars" => cli.vars = Some(parse_vars(&value_at(args, next, "--vars")?)?),
        "--method" => cli.method = Some(parse_method(&value_at(args, next, "--method")?)?),
        _ => return Err("unknown option".to_owned()),
    }
    Ok(next + 1)
}

fn check_analysis_flags(cli: &Cli) -> Result<(), String> {
    let analyses = u8::from(cli.polar) + u8::from(cli.conic) + u8::from(cli.analyze);
    if analyses > 1 {
        return Err(
            "conflicting analysis flags: use only one of --polar, --conic, --analyze".to_owned(),
        );
    }
    Ok(())
}

#[rustfmt::skip]
fn parse_vars(value: &str) -> Result<Vec<String>, String> {
    let names = value.split(',').map(str::trim).filter(|name| !name.is_empty()).map(str::to_owned).collect::<Vec<_>>();
    if names.is_empty() { return Err("--vars requires at least one variable".to_owned()); }
    Ok(names)
}

fn value_at(args: &[String], index: usize, flag: &str) -> Result<String, String> {
    args.get(index)
        .cloned()
        .ok_or_else(|| format!("{flag} requires a value"))
}

fn parse_method(name: &str) -> Result<MethodId, String> {
    json_out_m2::parse_method(name)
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
        Command::Batch => batch::run_batch(),
    }
}

fn prepare(cli: &Cli) -> Result<Solution, Failure> {
    let node = parse_protocol(&cli.input).map_err(Failure::Parse)?;
    let expr = to_expr_for_solve(&node).map_err(Failure::Parse)?;
    let mut opts = Opts::new();
    if let Some(name) = &cli.var {
        opts = opts.with_target_var(SymbolId::new(name.clone()));
    }
    if let Some(names) = &cli.vars {
        let vars = names
            .iter()
            .map(|name| SymbolId::new(name.clone()))
            .collect();
        opts = opts.with_system_vars(vars);
    }
    if let Some(method) = cli.method {
        opts = opts.with_method(method);
    }
    if cli.area {
        opts = opts.with_area_mode(true);
    }
    if let Some(order) = cli.deriv_order {
        opts = opts.with_deriv_order(order);
    }
    if cli.allow_complex {
        opts = opts.with_allow_complex(true);
    }
    if cli.polar {
        opts = opts.with_analysis_mode(AnalysisMode::ComplexPolar);
    } else if cli.conic {
        opts = opts.with_analysis_mode(AnalysisMode::ConicSection);
    } else if cli.analyze {
        opts = opts.with_analysis_mode(AnalysisMode::FunctionProperties);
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
                eprintln!("error: {}", json_out_m3::unsupported_text(error));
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
    for guard in &solution.domain.constraints {
        use math_core::ast::Constraint;
        let (expr, operator) = match guard {
            Constraint::NonZero(e) => (e, "!="),
            Constraint::NonNegative(e) => (e, ">="),
            Constraint::Positive(e) => (e, ">"),
            Constraint::Negative(e) => (e, "<"),
            Constraint::Zero(e) => (e, "="),
            _ => continue,
        };
        println!("condition: {expr} {operator} 0");
    }
    println!("answer: {}", json_out_m3::answer_text(&solution.answer));
    if report.overall_confidence() == Some(Confidence::Numeric) {
        println!("confidence: numeric (numerically checked)");
    }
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
