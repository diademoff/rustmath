//! The declared top-level properties also govern argument validation.
use rustmath::Error;
use serde_json::{Value, json};

pub(crate) struct Spec {
    pub name: &'static str,
    description: &'static str,
    required: &'static [&'static str],
    optional: &'static [&'static str],
}

const SCOPE: &[&str] = &[
    "session",
    "if_revision",
    "interpretation",
    "variable",
    "assumptions",
];
const DISPLAY: &[&str] = &["detail", "include", "timeout_ms", "operations"];

macro_rules! tools {
    ($( $name:literal : $description:literal, [$($req:literal),*], [$($opt:literal),*] );* $(;)?)=>{
        const CATALOG:&[Spec]=&[
            $(Spec {name:$name,description:$description,required:&[$($req),*],optional:&[$($opt),*]}),*
        ];
    }
}

tools! {
    "capabilities": "List supported mathematics, input notation, limits and examples. All formulas are LaTeX.", [], [];
    "parse": "Inspect canonical LaTeX and syntactic names before relying on an interpretation.", ["expression"], [];
    "evaluate": "Evaluate a LaTeX program. Optionally supply at for a checked rational function value at a real point. Copy one of solution_points from solve. Proofs cover only the expanded claims.", ["expression"], ["at"];
    "check_equivalence": "Compare two LaTeX values or predicates. Strict includes domains. Solutions compares true sets. Implies checks left to right. Supply section and variables to compare on affine lines, finite plane intersections or rational graphs.", ["left","right"], ["goal","section","variables"];
    "verify_step": "Check a LaTeX transition and its optional typed justification separately. Inspect accepted and any pending reverse check. Use review=diagnose or repair to inspect a failure. With section and variables verify every obligation on that system. Include derivation for whole-step replay.", ["left","right"], ["goal","reason","review","section","variables"];
    "verify_chain": "Check a derivation. Node 0 is start. Each step references an earlier node. Give when guards for all siblings and filter after generating candidates. With section and variables check all branches in the original coordinates. Include derivation for whole-graph replay.", ["start","steps"], ["answer","goal","review","section","variables"];
    "find_counterexample": "Refute a claim with an exact real witness or provide the checked result over the requested domain. Default goal is strict. Use section and variables for points, lines, rational graphs or finite plane intersections.", ["left","right"], ["goal","section","variables"];
    "solve": "Find all real solutions of a LaTeX predicate. Include solution_points for reusable finite roots. For a rational affine system give variables in order and an equality, cases or augmented matrix [A | b]. Use section and variables for predicates on lines, points, rational graphs or finite polynomial intersections in the plane.", ["expression"], ["variables","section"];
    "simplify": "Normalize a rational expression and retain all nonzero conditions. Check domain and equality independently. Include derivation for replay.", ["expression"], [];
    "transform": "Check a proposed guarded rewrite. Supply the original left, candidate right and optional guards in LaTeX. With section and variables compare both domains before assuming the guards. Include derivation for replay of the domain and value checks.", ["left","right"], ["guards","section","variables"];
    "differentiate": "Differentiate a rational function on its original real domain or verify a candidate with its guards. See both the domain and value obligations. Include derivation for replay.", ["expression"], ["candidate","guards"];
    "analyze": "Check the domain, derivative signs, variation intervals, poles, holes and strict local extrema of a rational function. Use goal=bounds for sharp global bounds and all optimizers. Set goal=sign for a scalar sign table. With no goal, fall back to signs for outer radicals. With section and variables use bounds or sign (default).", ["expression"], ["goal","section","variables"];
    "parametric": "Decompose a one-parameter rational predicate into explicit parameter cells, degenerate points, and quantifier truth regions (cells, exists, forall, exists_unique). Supply expression, parameter, variable and optional quantifier.", ["expression","parameter","variable"], ["quantifier"];
    "export_lean": "Generate a standalone Lean 4 proof candidate from a checked ordered-field claim or replayed certificate. Generation does not run Lean. Specify goal and left, plus right for comparisons.", ["goal","left"], ["right","certificate"];
    "verify_certificate": "Replay a certificate against a separately supplied LaTeX claim, intent and assumptions. Pass the returned claim fields and certificate. Use at for a value claim. Keep section and variables for a projected claim. Use parameter and quantifier for goal=parametric. For goal=derivation supply replay.claim fields and replay.certificate, then inspect accepted separately from certificate_valid. Other goals require left.", ["goal","certificate"], ["left","right","variables","at","section","submission","parameter","quantifier"];
    "session": "Manage explicit local contexts. Open a session, define a function such as f(x) with a LaTeX body in programmable mode, assume premises, snapshot, fork, restore, inspect or close. Stateless calls inherit nothing.", ["action"], ["snapshot","signature","body","timing"];
}

pub(crate) fn get(name: &str) -> Option<&'static Spec> {
    CATALOG.iter().find(|spec| spec.name == name)
}
pub(crate) fn list() -> Vec<Value> {
    CATALOG.iter().map(Spec::definition).collect()
}

impl Spec {
    fn keys(&self) -> impl Iterator<Item = &'static str> {
        let scope = if self.name == "capabilities" {
            &[][..]
        } else {
            SCOPE
        };
        self.required
            .iter()
            .chain(self.optional)
            .chain(scope)
            .chain(DISPLAY)
            .copied()
    }
    pub fn validate(&self, args: &Value) -> Result<(), Error> {
        let map = args
            .as_object()
            .ok_or(Error::Invalid("expected an object"))?;
        if self.required.iter().any(|key| !map.contains_key(*key)) {
            return Err(Error::Invalid("missing required tool argument"));
        }
        for (key, value) in map {
            if !self.keys().any(|name| name == key) {
                return Err(Error::Invalid("unknown tool argument"));
            }
            let valid = match key.as_str() {
                "steps" | "assumptions" | "guards" | "include" | "variables" => value.is_array(),
                "certificate" | "reason" | "submission" => value.is_object(),
                "if_revision" => value.as_u64().is_some(),
                "operations" | "timeout_ms" => value.as_u64().is_some_and(|n| n > 0),
                _ => value.as_str().is_some_and(|s| !s.trim().is_empty()),
            };
            if !valid {
                return Err(Error::Invalid("invalid or empty tool argument"));
            }
        }
        if self.name == "verify_certificate" {
            validate_verify_certificate(args, map)?;
        }
        if !can_export_derivation(self.name)
            && args["include"]
                .as_array()
                .is_some_and(|v| v.iter().any(|x| x == "derivation"))
        {
            return Err(Error::Invalid(
                "derivation output requires a step, chain or rewrite",
            ));
        }
        let section = map.contains_key("section");
        let vars = map.contains_key("variables");
        if section && (!vars || map.contains_key("at") || map.contains_key("variable")) {
            return Err(Error::Invalid(
                "section requires variables and excludes at and variable",
            ));
        }
        if vars && !section && !matches!(self.name, "solve" | "verify_certificate") {
            return Err(Error::Invalid("variables require a section for this query"));
        }
        Ok(())
    }

    fn definition(&self) -> Value {
        let properties = self
            .keys()
            .map(|key| (key.into(), property(key, self.name)))
            .collect::<serde_json::Map<_, _>>();
        let read = self.name != "session";
        json!({
            "name":self.name,"description":self.description,
            "inputSchema":{"type":"object","properties":properties,"required":self.required,"additionalProperties":false},
            "annotations":{"readOnlyHint":read,"destructiveHint":false,"idempotentHint":read,"openWorldHint":false}
        })
    }
}

fn validate_verify_certificate(
    args: &Value,
    map: &serde_json::Map<String, Value>,
) -> Result<(), Error> {
    let graph = args["goal"] == "derivation";
    let param = args["goal"] == "parametric";
    if graph != map.contains_key("submission")
        || graph == map.contains_key("left")
        || graph
            && (map.contains_key("right")
                || map.contains_key("at")
                || map.contains_key("variables") && !map.contains_key("section"))
    {
        return Err(Error::Invalid(
            "supply submission only for derivations, left for other claims",
        ));
    }
    if param != map.contains_key("parameter")
        || !param && map.contains_key("quantifier")
        || param
            && (map.contains_key("right")
                || map.contains_key("at")
                || map.contains_key("section")
                || map.contains_key("variables"))
    {
        return Err(Error::Invalid(
            "supply parameter and optional quantifier only for parametric claims",
        ));
    }
    Ok(())
}

fn strings(names: &[&str]) -> Value {
    json!({"type":"string","enum":names})
}
fn text(info: &str) -> Value {
    json!({"type":"string","minLength":1,"description":info})
}
fn array(items: Value) -> Value {
    json!({"type":"array","items":items})
}
fn object(keys: Value, required: &[&str]) -> Value {
    json!({"type":"object","properties":keys,"required":required,"additionalProperties":false})
}

fn relation() -> Value {
    strings(&["strict", "common", "solutions", "implies"])
}

fn reason() -> Value {
    let rules = strings(&[
        "sign_table",
        "identity",
        "simplify",
        "swap",
        "add",
        "multiply",
        "divide",
        "square",
        "remove_sqrt",
        "remove_abs",
    ]);
    object(
        json!({
            "rule":rules,
            "term":text("LaTeX addend for add"),
            "factor":text("LaTeX factor for multiply"),
            "divisor":text("LaTeX divisor for divide")
        }),
        &["rule"],
    )
}

fn link() -> Value {
    object(
        json!({
            "kind":strings(&["step","exclude","filter"]),
            "from":{"type":"integer","minimum":0},
            "to":text("Required for step and filter. LaTeX destination"),
            "when":text("Case guard in LaTeX. Required for exclude and all sibling branches"),
            "goal":strings(&["strict","solutions","implies"]),
            "reason":reason()
        }),
        &["kind", "from"],
    )
}

fn can_export_derivation(tool: &str) -> bool {
    matches!(
        tool,
        "verify_step" | "verify_chain" | "simplify" | "transform" | "differentiate"
    )
}

fn submission() -> Value {
    let step = object(
        json!({
            "kind":strings(&["step"]),"goal":relation(),
            "left":text("Expanded source"),"right":text("Expanded target"),"reason":reason()
        }),
        &["kind", "left", "right", "goal"],
    );
    let chain = object(
        json!({
            "kind":strings(&["chain"]),"goal":goals_for("verify_chain"),
            "start":text("Expanded source"),"answer":text("Expanded answer"),
            "steps":{"type":"array","minItems":1,"items":link()}
        }),
        &["kind", "start", "steps"],
    );
    let rewrite = object(
        json!({
            "kind":strings(&["rewrite"]),"goal":strings(&["strict","derivative"]),
            "left":text("Expanded source"),"right":text("Expanded candidate"),
            "guards":array(text("LaTeX predicate")),
        }),
        &["kind", "left", "right", "goal", "guards"],
    );
    json!({"type":"object","oneOf":[step,chain,rewrite],"description":"Exact expanded input from replay.claim.submission, including every rule and dependency"})
}

fn goals_for(tool: &str) -> Value {
    match tool {
        "analyze" => strings(&["sign", "analysis", "bounds"]),
        "verify_chain" => strings(&["strict", "solutions"]),
        "export_lean" => strings(&["sign", "solve", "strict", "common", "solutions", "implies"]),
        "verify_certificate" => strings(&[
            "derivation",
            "parametric",
            "sign",
            "solve",
            "derivative",
            "value",
            "analysis",
            "bounds",
            "strict",
            "common",
            "solutions",
            "implies",
        ]),
        _ => relation(),
    }
}

fn property(key: &str, tool: &str) -> Value {
    match key {
        "review" => strings(&["validate", "diagnose", "repair"]),
        "goal" => goals_for(tool),
        "candidate" => text("A proposed derivative in LaTeX"),
        "steps" => json!({"type":"array","minItems":1,"items":link()}),
        "reason" => reason(),
        "submission" => submission(),
        "assumptions" | "guards" => array(text("LaTeX predicate")),
        "interpretation" => strings(&["school", "programmable"]),
        "detail" => strings(&["minimal", "standard", "detailed", "proof"]),
        "include" => {
            let mut parts = vec![
                "cells",
                "solution_points",
                "certificate",
                "usage",
                "steps",
                "obligations",
            ];
            if can_export_derivation(tool) {
                parts.push("derivation");
            }
            array(strings(&parts))
        }
        "action" => strings(&[
            "open", "assume", "define", "inspect", "snapshot", "fork", "restore", "close",
        ]),
        "signature" => text("A LaTeX user symbol or function signature such as f(t)"),
        "body" => text("LaTeX expression defining the binding"),
        "timing" => strings(&["captured", "delayed"]),
        "if_revision" => {
            json!({"type":"integer","minimum":0,"description":"Require an exact handle revision"})
        }
        "session" => text("Explicit session handle issued by this process"),
        "snapshot" => text("Snapshot handle for fork, restore or close"),
        "section" => text(
            "LaTeX equality, cases or an affine augmented matrix. Two-variable polynomial systems with finite complex intersections can use a separating coordinate. Other routes use assignments, jointly linear rows or polynomial splits into rational graphs. At a rational exceptional point the next variable becomes free. Each chart has its own coordinate and domain. Global decisions and bounds use every chart.",
        ),
        "variables" => json!({"type":"array","minItems":1,"uniqueItems":true,
            "items":text("One free name in LaTeX"),
            "description":"Ordered names of real coordinates. Omit variable. With section, assumptions can restrict the projected question."}),
        "at" => {
            text(r"An exact LaTeX point such as -1, \sqrt{2} or \operatorname{Root}(t^3-2,(1,2))")
        }
        "variable" => text("One free symbol in LaTeX, inferred if omitted"),
        "parameter" => text("One free parameter symbol in LaTeX"),
        "quantifier" => strings(&["cells", "exists", "forall", "exists_unique"]),
        "timeout_ms" | "operations" => {
            json!({"type":"integer","minimum":1,"description":"Optional lower request limit"})
        }
        "certificate" => {
            json!({"type":"object","description":"An unmodified certificate object from a proof response"})
        }
        _ => text("LaTeX math body"),
    }
}
