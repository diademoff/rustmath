//! Decode tool options and route them to the same Rust entry points used
//! by native callers. An invocation gets a fresh, cancellable budget.

use crate::{
    catalog::{self, Spec},
    output::{self, View},
    sessions::{MAX_CALLS, MAX_HANDLES, MAX_WORK, Sessions},
};
use rustmath::{
    Budget, Cancellation, Chain, Error, Goal, Interpretation, Limits, Quantifier, Query, Result,
    SectionQuery, Session, latex, parse,
};
use serde::de::DeserializeOwned;
use serde_json::{Value, json};
use std::time::Duration;

pub(crate) fn field<'a>(args: &'a Value, key: &str) -> Result<&'a str> {
    args[key]
        .as_str()
        .ok_or(Error::Invalid("expected a string argument"))
}

pub(crate) fn read<T: DeserializeOwned>(args: &Value, key: &str) -> Result<Option<T>> {
    args.get(key)
        .map(|value| {
            serde_json::from_value(value.clone())
                .map_err(|_| Error::Invalid("argument does not match the tool schema"))
        })
        .transpose()
}

fn info() -> Value {
    let l = Limits::INTERACTIVE;
    json!({
        "status":"ok","input":"latex","default_interpretation":"school","interpretations":["school","programmable"],
        "tools":catalog::list().iter().map(|t|t["name"].clone()).collect::<Vec<_>>(),
        "domain":"one real variable, rational affine systems, finite polynomial intersections in the plane, or unions of rational graphs from assignments, joint elimination or complete linear factorization",
        "supported":["solve, compare and bound functions on affine lines, points and rational graphs from assignments, joint elimination or complete linear factorization","separating coordinates for finite plane intersections","disjoint charts for rational exceptional fibers with one parameter per chart","sharp global bounds and attaining sets of rational functions","rational variation and sign tables","rational evaluation at exact algebraic points","exact rectangular linear systems with checked free coordinates","integer powers","real comparisons with rational powers, indexed roots, absolute values, arithmetic with square roots, checked exponential, quadratic-surd base, and variable-base power expressions, checked rational, surd-base, and homogeneous quadratic logarithms, finite transcendental linear combinations, and absolute values or square roots over checked logarithms and exponentials",
            "standalone ordered-field Lean 4 proof candidates","one-parameter real algebraic decomposition, degenerate-case classification and quantifier coverage (cells, exists, forall, exists_unique)","single-pass first-order structural replacement","scoped definitions and lexical closures","strict lists, map and composition","bounded recursion",
            "comparisons and three-valued logic","exact real solutions","scoped proof graphs","whole-derivation replay including rejected steps","verified step and chain repairs","rational simplification","rational derivatives with domain checks"],
        "limits":{"frame_bytes":crate::wire::MAX_LINE,"response_bytes":crate::wire::MAX_OUTPUT,
            "json_tokens":crate::wire::MAX_TOKENS,"id_bytes":crate::wire::MAX_ID,
            "input_bytes":l.input_bytes,"output_bytes":l.output_bytes,"operations":l.operations,"timeout_ms":l.timeout.as_millis(),
            "handles":MAX_HANDLES,"calls_per_family":MAX_CALLS,"operations_per_family":MAX_WORK},
        "examples":[
            {"name":"solve","arguments":{"expression":r"\begin{cases}2x+y=5\\x-y=1\end{cases}","variables":["x","y"],"detail":"proof"}},
            {"name":"verify_step","arguments":{"left":"x^2=x","right":"x=1","goal":"solutions","reason":{"rule":"divide","divisor":"x"}}},
            {"name":"verify_chain","arguments":{"include":["derivation"],"start":r"\sqrt{x+2}=x","steps":[
                {"kind":"step","from":0,"to":"x+2=x^2","goal":"implies","reason":{"rule":"square"}},
                {"kind":"filter","from":1,"to":"x=2"}]}},
            {"name":"evaluate","arguments":{"interpretation":"programmable","expression":r"\operatorname{map}(x\mapsto x^2,\operatorname{list}(1,2,3))"}},
            {"name":"evaluate","arguments":{"expression":"1/(x-3)","at":r"\sqrt{2}","detail":"proof"}},
            {"name":"analyze","arguments":{"expression":"x+1/x","assumptions":["x>0",r"x\ne 1"],"goal":"bounds"}},
            {"name":"analyze","arguments":{"expression":"x+1/x","assumptions":["x>0"],"goal":"analysis"}},
            {"name":"analyze","arguments":{"expression":"xy","goal":"bounds","variables":["x","y"],"section":"x+y=1","assumptions":[r"x\ge0",r"y\ge0"]}},
            {"name":"solve","arguments":{"expression":"z=x","variables":["x","y","z"],"section":r"\begin{cases}y=1/x\\z=1/y\end{cases}"}},
            {"name":"parametric","arguments":{"expression":"a x^2 - (a+1)x + 1 = 0","parameter":"a","variable":"x","quantifier":"exists_unique"}},
            {"name":"simplify","arguments":{"expression":r"\frac{x^2-1}{x-1}"}}
        ],
        "limitations":["One-parameter rational CAD only; no multi-parameter or transcendental parameter proofs","An unresolved obligation prevents acceptance",
            "Program expansion is outside the proof boundary. Replay the displayed expanded claims.",
            "Use solution_points and exact for point inputs. Set notation is for display."]
    })
}

pub(crate) fn call(
    spec: &Spec,
    args: &Value,
    sessions: &mut Sessions,
    cancel: Cancellation,
) -> Value {
    output::wrap(execute(spec, args, sessions, cancel))
}

fn execute(
    spec: &Spec,
    args: &Value,
    sessions: &mut Sessions,
    cancel: Cancellation,
) -> Result<Value> {
    spec.validate(args)?;
    let view = View::from(args)?;
    let mut limits = Limits::INTERACTIVE;
    if let Some(ms) = read(args, "timeout_ms")? {
        limits.timeout = limits.timeout.min(Duration::from_millis(ms));
    }
    if let Some(n) = read(args, "operations")? {
        limits.operations = limits.operations.min(n);
    }
    let closing = spec.name == "session" && args["action"] == "close";
    let family = sessions.limit(args, &mut limits, closing)?;
    let mut budget = Budget::with_cancellation(limits, cancel);
    let result = run(spec, args, &view, sessions, &mut budget);
    sessions.charge(family.as_deref(), &budget)?;
    let mut out = result?;
    budget.check()?;
    view.usage(&mut out, &budget);
    Ok(out)
}

fn run(
    spec: &Spec,
    args: &Value,
    view: &View,
    sessions: &mut Sessions,
    b: &mut Budget,
) -> Result<Value> {
    if spec.name == "capabilities" {
        return Ok(info());
    }
    if spec.name == "session" {
        return sessions.action(args, b);
    }
    let replay = args.get("certificate").is_some();
    let is_parametric = spec.name == "parametric"
        || (spec.name == "verify_certificate" && args["goal"] == "parametric");
    let s = sessions.scope(args, replay, !is_parametric, b)?;
    let expr = || field(args, "expression");
    let mut response = match spec.name {
        "verify_certificate" if args["goal"] == "derivation" => {
            replay_derivation(&s, args, view, b)?
        }
        "parametric" => parametric_call(&s, spec.name, args, view, b)?,
        "verify_certificate" if args["goal"] == "parametric" => {
            parametric_call(&s, spec.name, args, view, b)?
        }
        name if args.get("section").is_some() => section(&s, name, args, view, b)?,
        "parse" => parse_info(&s, expr()?, b)?,
        "evaluate" | "verify_certificate" if args.get("at").is_some() => {
            point(&s, spec.name, args, view, b)?
        }
        "evaluate" => view.evaluate(&s.evaluate(expr()?, b)?, b)?,
        "check_equivalence" | "find_counterexample" => view.checked(&s.run(relation(args)?, b)?),
        "verify_step" => {
            let mode = read(args, "review")?.unwrap_or_default();
            let result = s.review_step(relation(args)?, read(args, "reason")?.as_ref(), mode, b)?;
            view.review_step(&result, mode, b)?
        }
        "verify_chain" => {
            let mode = read(args, "review")?.unwrap_or_default();
            view.review_chain(&s.review_chain(&chain(args)?, mode, b)?, mode, b)?
        }
        "solve" | "verify_certificate" if args.get("variables").is_some() => {
            system(&s, spec.name, args, view, b)?
        }
        "solve" => view.solved(&s.solve(expr()?, b)?, b)?,
        "simplify" => view.rewrite(&s.simplify(expr()?, b)?, b)?,
        "transform" | "differentiate" => view.rewrite(&transform(&s, spec.name, args, b)?, b)?,
        "analyze" => analyze(
            &s,
            expr()?,
            args.get("goal").and_then(Value::as_str),
            view,
            b,
        )?,
        "verify_certificate" | "export_lean" => evidence(&s, spec.name, args, view, b)?,
        _ => return Err(Error::Invariant("no handler for this tool")),
    };
    if s.context().mode() == Interpretation::Programmable
        && !replay
        && spec.name != "parse"
        && (spec.name != "evaluate" || args.get("at").is_some())
    {
        response["expansion"] = json!({"certified":false,"proof_scope":"expanded_claims_only"});
    }
    Ok(response)
}

fn relation(args: &Value) -> Result<Query<'_>> {
    let goal = read(args, "goal")?.unwrap_or(Goal::Strict);
    if matches!(goal, Goal::Solve | Goal::Sign | Goal::Derivative) {
        return Err(Error::Invalid("expected a binary comparison goal"));
    }
    Ok(Query::compare(
        goal,
        field(args, "left")?,
        field(args, "right")?,
    ))
}

fn chain(args: &Value) -> Result<Chain> {
    Ok(Chain {
        start: field(args, "start")?.to_owned(),
        answer: read(args, "answer")?,
        goal: read(args, "goal")?,
        steps: read(args, "steps")?.ok_or(Error::Invalid("missing steps"))?,
    })
}

fn analyze(
    s: &Session,
    expr: &str,
    goal: Option<&str>,
    view: &View,
    b: &mut Budget,
) -> Result<Value> {
    match goal {
        Some("sign") => {}
        Some("bounds") => return view.bound(&s.bounds(expr, b)?, b),
        None | Some("analysis") => match s.analyze(expr, b) {
            Ok(analysis) => return view.analysis(&analysis, b),
            Err(Error::Unsupported(_)) if goal.is_none() => {}
            Err(e) => return Err(e),
        },
        _ => return Err(Error::Invalid("expected analysis, bounds or sign")),
    }
    Ok(view.checked(&s.run(Query::sign(expr), b)?))
}

fn point(s: &Session, name: &str, args: &Value, view: &View, b: &mut Budget) -> Result<Value> {
    let at = field(args, "at")?;
    let checked = if name == "evaluate" {
        s.evaluate_at(field(args, "expression")?, at, b)?
    } else {
        if args["goal"] != "value" || args.get("right").is_some() || args.get("variables").is_some()
        {
            return Err(Error::Invalid("expected a single value claim with at"));
        }
        s.verify_value_certificate(
            field(args, "left")?,
            at,
            &args["certificate"].to_string(),
            b,
        )?
    };
    view.bound(&checked, b)
}

fn system(s: &Session, name: &str, args: &Value, view: &View, b: &mut Budget) -> Result<Value> {
    let variables: Vec<String> =
        read(args, "variables")?.ok_or(Error::Invalid("missing variables"))?;
    let names = variables.iter().map(String::as_str).collect::<Vec<_>>();
    let checked = if name == "solve" {
        s.solve_linear(field(args, "expression")?, &names, b)?
    } else {
        if args["goal"] != "solve" || args.get("right").is_some() {
            return Err(Error::Invalid(
                "expected a single solve claim with variables",
            ));
        }
        s.verify_linear_certificate(
            field(args, "left")?,
            &names,
            &args["certificate"].to_string(),
            b,
        )?
    };
    view.bound(&checked, b)
}

fn section(s: &Session, name: &str, args: &Value, view: &View, b: &mut Budget) -> Result<Value> {
    let vars: Vec<String> = read(args, "variables")?.ok_or(Error::Invalid("missing variables"))?;
    let names = vars.iter().map(String::as_str).collect::<Vec<_>>();
    let system = field(args, "section")?;
    if matches!(name, "verify_step" | "verify_chain" | "transform") {
        let scope = s.restrict(system, &names, b)?;
        let mode = read(args, "review")?.unwrap_or_default();
        return match name {
            "verify_step" => {
                let check =
                    scope.review_step(relation(args)?, read(args, "reason")?.as_ref(), mode, b)?;
                view.review_step(&check, mode, b)
            }
            "verify_chain" => {
                view.review_chain(&scope.review_chain(&chain(args)?, mode, b)?, mode, b)
            }
            _ => {
                let conditions: Vec<String> = read(args, "guards")?.unwrap_or_default();
                let guards = conditions.iter().map(String::as_str).collect::<Vec<_>>();
                let checked =
                    scope.check_rewrite(field(args, "left")?, field(args, "right")?, &guards, b)?;
                view.rewrite(&checked, b)
            }
        };
    }
    let query = match name {
        "solve" => SectionQuery::Real(Query::solve(field(args, "expression")?)),
        "check_equivalence" | "find_counterexample" => SectionQuery::Real(relation(args)?),
        "analyze" => match args.get("goal").and_then(Value::as_str) {
            None | Some("sign") => SectionQuery::Real(Query::sign(field(args, "expression")?)),
            Some("bounds") => SectionQuery::Bounds(field(args, "expression")?),
            _ => return Err(Error::Invalid("use sign or bounds on a section")),
        },
        "verify_certificate" => {
            let left = field(args, "left")?;
            match field(args, "goal")? {
                "bounds" if args.get("right").is_none() => SectionQuery::Bounds(left),
                "solve" | "sign" => SectionQuery::Real(Query {
                    goal: read(args, "goal")?.ok_or(Error::Invalid("missing goal"))?,
                    left,
                    right: args["right"].as_str(),
                }),
                _ => SectionQuery::Real(relation(args)?),
            }
        }
        _ => return Err(Error::Invalid("unsupported section question")),
    };
    let answer = if name == "verify_certificate" {
        s.verify_section_certificate(query, system, &names, &args["certificate"].to_string(), b)?
    } else {
        s.on_section(query, system, &names, b)?
    };
    view.section(&answer, b)
}

fn replay_derivation(s: &Session, args: &Value, view: &View, b: &mut Budget) -> Result<Value> {
    let input = read(args, "submission")?.ok_or(Error::Invalid("missing submission"))?;
    if json!(input) != args["submission"] {
        return Err(Error::Invalid("expected the exact submission fields"));
    }
    let proof = args["certificate"].to_string();
    let mut out = if let Some(system) = args.get("section").and_then(Value::as_str) {
        let vars: Vec<String> =
            read(args, "variables")?.ok_or(Error::Invalid("missing coordinates"))?;
        let names = vars.iter().map(String::as_str).collect::<Vec<_>>();
        let scope = s.restrict_claim(system, &names, b)?;
        view.derivation(&scope.verify_derivation_certificate(&input, &proof, b)?, b)?
    } else {
        view.derivation(&s.verify_derivation_certificate(&input, &proof, b)?, b)?
    };
    out["certificate_valid"] = json!(true);
    Ok(out)
}

fn evidence(s: &Session, name: &str, args: &Value, view: &View, b: &mut Budget) -> Result<Value> {
    if name == "verify_certificate" && (args["goal"] == "analysis" || args["goal"] == "bounds") {
        if args.get("right").is_some() {
            return Err(Error::Invalid("expected a single scalar analysis claim"));
        }
        let source = field(args, "left")?;
        let wire = args["certificate"].to_string();
        return if args["goal"] == "bounds" {
            view.bound(&s.verify_bounds_certificate(source, &wire, b)?, b)
        } else {
            view.analysis(&s.verify_analysis_certificate(source, &wire, b)?, b)
        };
    }
    let q = Query {
        goal: read(args, "goal")?.ok_or(Error::Invalid("missing goal"))?,
        left: field(args, "left")?,
        right: args["right"].as_str(),
    };
    let checked = if let Some(cert) = args.get("certificate") {
        s.verify_certificate(q, &cert.to_string(), b)?
    } else {
        s.run(q, b)?
    };
    if name == "verify_certificate" {
        return if q.goal == Goal::Solve {
            view.solved(&checked, b)
        } else {
            Ok(view.checked(&checked))
        };
    }
    let export = checked.export_lean(b)?;
    Ok(json!({
        "status":"generated","lean_checked":false,
        "verification":view.checked(&checked),"artifact":export
    }))
}

fn parametric_call(
    s: &Session,
    name: &str,
    args: &Value,
    view: &View,
    b: &mut Budget,
) -> Result<Value> {
    let param = field(args, "parameter")?;
    let fallback_var = s.variable_latex(b)?;
    let var = args
        .get("variable")
        .and_then(Value::as_str)
        .or(fallback_var.as_deref())
        .ok_or(Error::Invalid("missing variable"))?;
    let quantifier: Quantifier = read(args, "quantifier")?.unwrap_or(Quantifier::Cells);
    let checked = if name == "parametric" {
        s.decompose_parameter(field(args, "expression")?, param, var, quantifier, b)?
    } else {
        s.verify_parametric_certificate(
            field(args, "left")?,
            param,
            var,
            quantifier,
            &args["certificate"].to_string(),
            b,
        )?
    };
    view.parametric(&checked, b)
}

fn transform(
    s: &Session,
    name: &str,
    args: &Value,
    b: &mut Budget,
) -> Result<rustmath::RewriteCheck> {
    let conditions: Vec<String> = read(args, "guards")?.unwrap_or_default();
    let guards = conditions.iter().map(String::as_str).collect::<Vec<_>>();
    if name == "transform" {
        return s.check_rewrite(field(args, "left")?, field(args, "right")?, &guards, b);
    }
    let source = field(args, "expression")?;
    if args.get("candidate").is_some() {
        s.check_derivative(source, field(args, "candidate")?, &guards, b)
    } else if args.get("guards").is_none() {
        s.differentiate(source, b)
    } else {
        Err(Error::Invalid("guards require an explicit candidate"))
    }
}

fn parse_info(s: &Session, expression: &str, b: &mut Budget) -> Result<Value> {
    let mode = s.context().mode();
    let parsed = parse(expression, mode, b)?;
    let graph = parsed.expr();
    let text = latex(graph, b)?;
    let symbols = graph
        .names(b)?
        .into_iter()
        .map(|s| s.to_string())
        .collect::<Vec<_>>();
    let interpretation = match mode {
        Interpretation::School => "school",
        Interpretation::Programmable => "programmable",
    };
    Ok(
        json!({"status":"ok","latex":text,"interpretation":interpretation,"symbols":symbols,
        "nodes":graph.node_count(),"occurrences":parsed.occurrences().len(),"depth":graph.depth()}),
    )
}
